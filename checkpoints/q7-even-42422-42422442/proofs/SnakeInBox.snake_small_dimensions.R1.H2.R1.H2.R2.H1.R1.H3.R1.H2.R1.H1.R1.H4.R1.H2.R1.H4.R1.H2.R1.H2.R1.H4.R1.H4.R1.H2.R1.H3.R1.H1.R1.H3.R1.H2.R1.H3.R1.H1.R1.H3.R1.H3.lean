import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s31603 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408207) (lf 90119) (lf 90119)) (node (lf 10994736873683535806474) (lf 7527028273677414498334) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306155323533) (lf 1144052858045317244) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 8707800029585975410702) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 107214464483344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124835161333628944) (lf 9371783751342576058408) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 132505178579089) (lf 1004396186398179364) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946257) (lf 846770199440212004) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114909770817679) (lf 131954483036272) (lf 114909770817679) (lf 114909770817679)) (node (lf 139100905971885) (lf 9298239971626505338924) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056415) (lf 122609506680912) (lf 2056415) (lf 2056415)) (node (lf 17114816747) (lf 1099008059235991600) (lf 17114816747) (lf 17114816747))) (node (node (lf 1466531) (lf 1080987068958376032) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 7600959383852160712768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 9127264264) (lf 7315726437) (lf 7315726437)) (lf 3473693))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1080962877219536926) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465414) (lf 1071979315988381704) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016382146554406048989228) (lf 882798996190953514) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835717) (lf 878304192522305566) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460773) (lf 8855355982071061905448) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771141) (lf 122606687027238) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507124990184) (lf 936852087592583204) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1237139) (lf 1135014320964337722) (lf 1237139) (lf 1237139)) (node (lf 12953575583) (lf 1008911881727639616) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 13154017348) (lf 15101305037) (lf 15101305037)) (node (lf 139104664527037) (lf 1062977068025610344) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412526037914533249156) (lf 7084306408210998558736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 9371873836529263165504) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 765699906978791436) (lf 15906676901) (lf 15906676901)) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 1062944631225090188) (lf 9371810767442782191646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523155985) (lf 1099000914021089292) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127393965) (lf 103366039699506) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731956875) (lf 864783498371137576) (lf 9731956875) (lf 9731956875)) (node (lf 171528109367336) (lf 116560313548844) (lf 171528109367336) (lf 171528109367336)) (node (lf 1777875) (lf 14161362986) (lf 1777875) (lf 1777875)) (node (lf 16443662549) (lf 801734195516145706) (lf 16443662549) (lf 16443662549))) (node (node (lf 837756402512576650) (lf 918844288233209928) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1441187619047669808) (lf 1135020367875637326) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348696) (lf 76974940848136) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204511707358)) (node (node (lf 26940786663461) (lf 864790094165835792) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 8855365006862502707272) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454227529) (lf 846770197829599244) (lf 62129454227529) (lf 62129454227529)) (lf 3195187))) (node (node (node (lf 900799099506311300) (lf 3473789) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130854635782286) (lf 954857690277183528) (lf 130854635782286) (lf 130854635782286)) (node (lf 62128917192721) (lf 122606956314666) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090831) (lf 1062963872007028816) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44531361898509) (lf 1135014320024813612) (lf 44531361898509) (lf 44531361898509)) (node (lf 138001260109995) (lf 954868685662060588) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777877) (lf 1826864) (lf 1777877) (lf 1777877)) (node (lf 8523800691) (lf 11945787440) (lf 8523800691) (lf 8523800691))) (node (node (lf 123705863954577) (lf 123159530176547) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663171) (lf 8855301948771138011194) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 8560027915313891016712) (lf 1925349) (lf 1925349)) (lf 3227913)) (node (node (lf 57728186064937) (lf 9298023783451228373008) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162629) (lf 8855446073854818779212) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 114358605185036) (lf 132506789388489) (lf 132506789388489)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 810742501530239006) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629901) (lf 122606285029384) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 103365100175396) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167489035) (lf 900827137522073616) (lf 5167489035) (lf 5167489035)) (node (lf 12550840499) (lf 954868685393625128) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353681) (lf 122606552809508) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 801730896981262372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817673) (lf 139650057658494) (lf 114909770817673) (lf 114909770817673)) (node (lf 1135011022429913260) (lf 900822192135667770) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2056395) (lf 130856045215854) (lf 2056395) (lf 2056395)) (node (lf 9372081034555501134010) (lf 114361826410552) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10773348923201055662114) (lf 1135039060579942512) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5302198343) (lf 9298059838636526469184) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 1044938476770623496) (lf 7852630117) (lf 7852630117)) (lf 3408159))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 7379535385880762466334) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967695) (lf 87970326142988) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639757) (lf 1098971778305130538) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891648401546) (lf 918841536971112478) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134152566751396) (lf 9371873823335123632168) (lf 134152566751396) (lf 134152566751396)) (node (lf 1098999269854716114) (lf 1044957720237375526) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 132506990739664) (lf 8560145024297365651492) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 466953) (lf 918841539252813888) (lf 466953) (lf 466953)) (node (lf 140200686117023) (lf 116561655791688) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980353229) (lf 13959323728) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703804) (lf 16376103028) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1324114368224616482) (lf 8264898028930557345808) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 99135164195684672269221896) (lf 1144030866470584384) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 1044923083876270092) (lf 1892455) (lf 1892455)) (lf 3424553))) (node (node (node (lf 2751602697) (lf 3178869) (lf 2751602697) (lf 2751602697)) (node (lf 11476983951) (lf 954875281792401438) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192783) (lf 122606285078542) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 1310776) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671497359) (lf 116561320149032) (lf 10671497359) (lf 10671497359)) (node (lf 11585104751532957843482) (lf 1144013272942362668) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728711) (lf 14161510448) (lf 1728711) (lf 1728711)) (node (lf 134706483601589) (lf 1062942977795948586) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960965571011592206) (lf 1080973874818842696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926222979120) (lf 138552693653628) (lf 175926222979120) (lf 175926222979120)) (node (lf 1013431976714764496) (lf 738678308946083848) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162371)) (node (node (lf 31339370061863) (lf 1008905282241953808) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262138234951729288) (lf 1135023667752697928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040680) (lf 76969572433932) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3211577))) (node (node (node (lf 900812294115631236) (lf 3383707) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 62125695672361) (lf 918833291304992808) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858316945) (lf 12617777235) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194343) (lf 15570567272) (lf 16175194343) (lf 16175194343))) (node (node (lf 26939175837705) (lf 105565197197376) (lf 26939175837705) (lf 26939175837705)) (node (lf 9224227824150619963546) (lf 9371810775139363586092) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761931) (lf 14161510456) (lf 761931) (lf 761931)) (node (lf 1999064) (lf 107764756545584) (lf 1999064) (lf 1999064))) (node (node (lf 123156108132496) (lf 131955623329827) (lf 123156108132496) (lf 123156108132496)) (node (lf 1459221259681833026) (lf 954875283671449658) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1925351) (lf 8560036922513145774088) (lf 1925351) (lf 1925351)) (lf 3195149)) (node (node (lf 89464347790445215167578120) (lf 954875280852877328) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 100344827939109294114947140) (lf 1008922878588747854) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145161) (lf 87970460073998) (lf 16175145161) (lf 16175145161)) (lf 3260741)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 8633913990596238000266) (lf 9297933719155262193694) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132620) (lf 122604673695752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 11007164452) (lf 1941613) (lf 1941613))) (node (node (lf 5167751181) (lf 1080953530431176720) (lf 5167751181) (lf 5167751181)) (node (lf 133603213615283) (lf 9371810772940340330536) (lf 133603213615283) (lf 133603213615283)) (node (lf 8855446076609906966672) (lf 1004407181514620964) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992464) (lf 936838887815643172) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 936836693155233928) (lf 900827140340645946) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 69823350956091) (lf 1008908583192756282) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 1827004) (lf 1810525) (lf 1810525)) (node (lf 1711436586065756268) (lf 15838576696) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 99517145063557) (lf 6862900443329807499280) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503794375) (lf 8265060184905422045248) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 104462731952136) (lf 7852564517) (lf 7852564517)) (lf 3522847))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 130304812884139) (lf 9297996769550045495326) (lf 130304812884139) (lf 130304812884139)) (node (lf 8191291231262545068174) (lf 122604942131212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 12617777200) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43431850270731) (lf 116561320067102) (lf 43431850270731) (lf 43431850270731)) (node (lf 12013854871) (lf 1144030864859971624) (lf 12013854871) (lf 12013854871)) (node (lf 974937) (lf 122606955397162) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 114360215797796) (lf 16443662515) (lf 16443662515))) (node (node (lf 253979) (lf 116561117995072) (lf 253979) (lf 253979)) (node (lf 12819325087) (lf 116561924227148) (lf 12819325087) (lf 12819325087)) (node (lf 778271) (lf 15839518828) (lf 778271) (lf 778271)) (node (lf 1139544861982818492) (lf 130855037943876) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 11342766215) (lf 810742500590714896) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035271) (lf 9372026958916594040896) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 738667307924226060) (lf 16040927463) (lf 16040927463)) (lf 3309867))) (node (node (node (lf 9740205152083120300038) (lf 3342709) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040419471) (lf 1008922875367522334) (lf 16040419471) (lf 16040419471)) (node (lf 62127843418185) (lf 122605076414478) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856929871) (lf 127555966599272) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13892706443) (lf 878307491996762156) (lf 13892706443) (lf 13892706443)) (node (lf 103916399648923) (lf 954865387127128108) (lf 103916399648923) (lf 103916399648923)) (node (lf 1630359) (lf 116011630624816) (lf 1630359) (lf 1630359)) (node (lf 16443547861) (lf 11408965674) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572064459407374) (lf 116561923375139) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304800) (lf 1144037462735044704) (lf 106115624304800) (lf 106115624304800)) (node (lf 1013431976446263456) (lf 103364831543304) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3252619)) (node (node (lf 57727112241161) (lf 7084387473004291375120) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 9372026963314640552008) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960214593576) (lf 9395634188) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3522875))) (node (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 35737416572945) (lf 1080962877890625576) (lf 35737416572945) (lf 35737416572945)) (node (lf 132506252353743) (lf 114359947386960) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718443) (lf 747687701318516772) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605750796) (lf 113262785364046) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106115557187757) (lf 9371864818334892130348) (lf 106115557187757) (lf 106115557187757)) (node (lf 614427) (lf 130856849883192) (lf 614427) (lf 614427)) (node (lf 8523849851) (lf 130854501072944) (lf 8523849851) (lf 8523849851))) (node (node (lf 123158188531856) (lf 138552693514364) (lf 123158188531856) (lf 123158188531856)) (node (lf 112713432342661) (lf 1008922877246570554) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 846770197561163784) (lf 1990891) (lf 1990891)) (lf 3293455)) (node (node (lf 128104447385737) (lf 1135023663994601488) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323595) (lf 8855446074954330406990) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855486620552901755048) (lf 846770197963816974) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408201)))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 59926672416811) (lf 918833290633904158) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806795) (lf 122608164077576) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930637) (lf 93469226172458) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835723) (lf 878296495940796446) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929061900174174208146) (lf 8265042157312772997160) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1745107) (lf 1071979317867429924) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 855774093315080228) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 116560715341882) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 900825490670551104) (lf 12953575611) (lf 12953575611)) (node (lf 8389369933) (lf 1004417079266902084) (lf 8389369933) (lf 8389369933)) (node (lf 1711436585663037532) (lf 13154877508) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 125906229436549) (lf 8855148803294062952464) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486430125394151096454) (lf 954876383585747008) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 846754804666581004) (lf 15638241477) (lf 15638241477)) (lf 3260709))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 954868684722536478) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 116011094343692) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 129753110380592) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 43432789794827) (lf 1135014319085289502) (lf 43432789794827) (lf 43432789794827)) (node (lf 11946737814) (lf 837768498280611884) (lf 11946737814) (lf 11946737814)) (node (lf 778263) (lf 1004417077522071594) (lf 778263) (lf 778263)) (node (lf 204517015437412) (lf 11140464678) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 10671579275) (lf 1080969474624847936) (lf 10671579275) (lf 10671579275)) (node (lf 17114325151) (lf 1144026467618766924) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 6051162634893771505672) (lf 1826975) (lf 1826975)) (lf 14093884496544902398014)) (node (node (lf 1368199) (lf 8855211853688846254096) (lf 1368199) (lf 1368199)) (node (lf 114912455598217) (lf 8265060189303468556360) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 8707601870102859120652) (lf 16040911015) (lf 16040911015)) (lf 3244337))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040583311) (lf 8855446048566051340318) (lf 16040583311) (lf 16040583311)) (node (lf 62127843418129) (lf 1062972117136277518) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438291535) (lf 1540256) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7600770206283894702214) (lf 116559776604204) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015911276715) (lf 9371783753541599313964) (lf 105015911276715) (lf 105015911276715)) (node (lf 794713) (lf 129757338239024) (lf 794713) (lf 794713)) (node (lf 139104664461493) (lf 8707718980185845383210) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191210140627843104910) (lf 1080976073842098252) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1597507) (lf 7379562422871689527354) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 6125057697579801018376) (lf 876647) (lf 876647)) (lf 3350935)) (node (node (lf 31338833158153) (lf 7527136352371890192400) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893197963) (lf 1008922878454530124) (lf 13893197963) (lf 13893197963)) (node (lf 15638257865) (lf 1062952875548573708) (lf 15638257865) (lf 15638257865)) (lf 3440961))) (node (node (node (lf 13624254603) (lf 878288798419763216) (lf 13624254603) (lf 13624254603)) (node (lf 11215908654132547092496) (lf 7600896320263237877800) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 132505178579145) (lf 130856850292846) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718415) (lf 91270471270436) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520417992845) (lf 14228676788) (lf 88520417992845) (lf 88520417992845)) (node (lf 139100906021037) (lf 1080980470345105452) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810635) (lf 122608298721342) (lf 1810635) (lf 1810635)) (node (lf 16980599027) (lf 1044949469739221040) (lf 16980599027) (lf 16980599027))) (node (node (lf 417827) (lf 139652205142142) (lf 417827) (lf 417827)) (node (lf 117111747289221) (lf 8855446063959214129210) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 882780298319101960) (lf 1990819) (lf 1990819)) (lf 3375385)) (node (node (lf 127554691580040) (lf 9372080975723843518480) (lf 127554691580040) (lf 127554691580040)) (node (lf 130305886871693) (lf 1135030265627770976) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 1044938477173276686) (lf 7315742763) (lf 7315742763)) (lf 3391821))))) (node (node (node (node (node (lf 1161964990027087878) (lf 3440975) (lf 1161964990027087878) (lf 1161964990027087878)) (node (lf 10994736881380117200906) (lf 7600815249972386922526) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306960629957) (lf 9298240000213807661152) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 114358739402766) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 878304191582781456) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645356941328) (lf 7379562412976084877352) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 132506252353737) (lf 90165523906596) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946225) (lf 7010528450110397169700) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520417976457) (lf 138550546030716) (lf 88520417976457) (lf 88520417976457)) (node (lf 864795044787683500) (lf 9372026947921477763116) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1826971) (lf 127558315638888) (lf 1826971) (lf 1826971)) (node (lf 17114816699) (lf 15838576688) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351717) (lf 1135030262339436640) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 954873085050814528) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 855787292420718600) (lf 7852597349) (lf 7852597349)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 1135006072748081182) (lf 59926672416805) (lf 59926672416805)) (node (lf 100948774286038799349235726) (lf 14161084424) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091627) (lf 936842191719497770) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774698310208405636) (lf 864780749256523806) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103366241173668) (lf 9371864816135868874792) (lf 103366241173668) (lf 103366241173668)) (node (lf 134705007206597) (lf 122608164323366) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587536) (lf 1044938478649671716) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671546503) (lf 1144021520219095098) (lf 10671546503) (lf 10671546503)) (node (lf 17114341567) (lf 1080969475765698624) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 1044957723055947856) (lf 16980386013) (lf 16980386013)) (node (lf 139104664395965) (lf 15570796648) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8412526040113556504708) (lf 7527028265980833103888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 1008922877649223744) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 87970325856268) (lf 16443547845) (lf 16443547845)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674252) (lf 954873082769113118) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412361) (lf 9395920908) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167116) (lf 12617777208) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113809185431691) (lf 878307491728326696) (lf 113809185431691) (lf 113809185431691)) (node (lf 1531963) (lf 1008905284121002028) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 14966669354) (lf 1827033) (lf 1827033)) (node (lf 16443662517) (lf 93462246850602) (lf 16443662517) (lf 16443662517))) (node (node (lf 156136825372684) (lf 927851487487967304) (lf 156136825372684) (lf 156136825372684)) (node (lf 175926223028280) (lf 1144027567130394702) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 720654014831771656) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 140204511576254)) (node (node (lf 31338833174565) (lf 918833289694380048) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 9371873840927309676616) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731139051561) (lf 7010528436916257636364) (lf 57731139051561) (lf 57731139051561)) (lf 3227955))) (node (node (node (lf 7379454313395251101828) (lf 3506557) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130854635749518) (lf 837768498012176424) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912858317001) (lf 14966587440) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194347) (lf 1071971071261786192) (lf 16175194347) (lf 16175194347))) (node (node (lf 26939175854089) (lf 1144021519279570988) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010609527555859234970) (lf 8265006130714777223212) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272265) (lf 122607492333618) (lf 15101272265) (lf 15101272265)) (node (lf 8523800679) (lf 104457765847088) (lf 8523800679) (lf 8523800679))) (node (node (lf 123708011454623) (lf 123159530725472) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 9298023806540972556346) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 8707601867903835865096) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 57727649128457) (lf 9371810759746200797200) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 9298167931624653324364) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 129751768203276) (lf 15638241481) (lf 15638241481)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 129204227498123) (lf 6862963501421172195358) (lf 129204227498123) (lf 129204227498123)) (node (lf 8707854109071898132676) (lf 1004392885984198664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 936838893184614436) (lf 16846250155) (lf 16846250155))) (node (node (lf 3020038157) (lf 918841536031588368) (lf 3020038157) (lf 3020038157)) (node (lf 12148170899) (lf 8265006128515753967656) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966728) (lf 116011094540324) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129722695729) (lf 90163711967268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 720655664502898824) (lf 139650057355331) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1135012671898681516) (lf 918836590645182522) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1663131) (lf 130856850522222) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 1540152) (lf 2072701) (lf 2072701))) (node (node (lf 1315106069726666786) (lf 1144052856904466556) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 6912811079) (lf 9371846814931498893376) (lf 6912811079) (lf 6912811079)) (node (lf 7315693637) (lf 1062952875280138248) (lf 7315693637) (lf 7315693637)) (lf 3440927))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 7600896314765679738910) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 122606285062156) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127639725) (lf 11409817642) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891447050372) (lf 116558836031518) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134153036538020) (lf 1008922876038610984) (lf 134153036538020) (lf 134153036538020)) (node (lf 1098997070630109380) (lf 1062972118746890278) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7852679219) (lf 8707718976887310499876) (lf 7852679219) (lf 7852679219))) (node (node (lf 729145) (lf 927847087293972544) (lf 729145) (lf 729145)) (node (lf 1564859) (lf 1080973873812209736) (lf 1564859) (lf 1564859)) (node (lf 794719) (lf 1062977070374420584) (lf 794719) (lf 794719)) (node (lf 1139548161054572732) (lf 107764890763326) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10847144904496058220550) (lf 8855193839290336739344) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485877768) (lf 8855446067257749012544) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 1062937482385784844) (lf 7449944167) (lf 7449944167)) (lf 3162411))) (node (node (node (lf 4899086345) (lf 3195253) (lf 4899086345) (lf 4899086345)) (node (lf 16040419495) (lf 8855355976573503766558) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412305) (lf 1004392886386851854) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298226494919463764140) (lf 104466222415934) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113810124972175) (lf 1008913530189774888) (lf 113810124972175) (lf 113810124972175)) (node (lf 11585104749883086422042) (lf 7379535393577343860780) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728663) (lf 14966816816) (lf 1728663) (lf 1728663)) (node (lf 16980549861) (lf 1098971775351783466) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777399830) (lf 1135017070347386952) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691421857) (lf 139652205281406) (lf 106115691421857) (lf 106115691421857)) (node (lf 8302034753247350751392) (lf 765699906710355976) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3187075)) (node (node (lf 26940786663433) (lf 1080962876280012816) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 1144030867007455304) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 103363488645132) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359035))) (node (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 35737416605713) (lf 927840490559750184) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573321) (lf 14161510560) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 1071986464424575084) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44533509398541) (lf 107215270084672) (lf 44533509398541) (lf 44533509398541)) (node (lf 9224218816401005428890) (lf 954873083708637228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007709) (lf 14966816824) (lf 1007709) (lf 1007709)) (node (lf 16376463576) (lf 114361826410544) (lf 16376463576) (lf 16376463576))) (node (node (lf 123158188531870) (lf 131955623329859) (lf 123158188531870) (lf 123158188531870)) (node (lf 1459221259950268482) (lf 9371864826031473524794) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1990887) (lf 91268592222216) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 92919941079177) (lf 954876380364521488) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344237589254090412032012) (lf 1080980472626806862) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145129) (lf 103364831592462) (lf 16175145129) (lf 16175145129)) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 837768497341087774) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 116007603994632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930667) (lf 765703206855852070) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887797121270329483274) (lf 1080971122617221136) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12550824083) (lf 7527172394363048755240) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906933904) (lf 1004410480049553444) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510795824) (lf 11006246948) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 936836693155217544) (lf 918841538850160698) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 69823350956063) (lf 1080966177230815290) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 1062972120357503038) (lf 6510321741) (lf 6510321741)) (node (lf 1711436586065756252) (lf 12752224318) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 125906229469349) (lf 7084261372214724771856) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512007) (lf 8855355995265201438784) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 114358336749576) (lf 6778560549) (lf 6778560549)) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125901) (lf 7379562407478526738462) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297806) (lf 1004400582834143244) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823917) (lf 107762877497392) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 17043571204103) (lf 1008913529518686238) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819161239) (lf 8855446054063609479208) (lf 12819161239) (lf 12819161239)) (node (lf 729111) (lf 122606955462698) (lf 729111) (lf 729111)) (node (lf 16846315699) (lf 129753378816036) (lf 16846315699) (lf 16846315699))) (node (node (lf 483355) (lf 116561320345664) (lf 483355) (lf 483355)) (node (lf 17114325179) (lf 1008918478797406284) (lf 17114325179) (lf 17114325179)) (node (lf 1843423) (lf 1099009165928333422) (lf 1843423) (lf 1843423)) (node (lf 2089087) (lf 8781713142954398154832) (lf 2089087) (lf 2089087))) (node (node (lf 15503532199) (lf 6862963493724590800912) (lf 15503532199) (lf 15503532199)) (node (lf 114912455614601) (lf 9372081002112122585152) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 738667308461096972) (lf 15638257863) (lf 15638257863)) (lf 3326251))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819161231) (lf 1080980469405581342) (lf 12819161231) (lf 12819161231)) (node (lf 44535388905489) (lf 122608164126734) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856897103) (lf 129754989854828) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10671480967) (lf 900827139401121836) (lf 10671480967) (lf 10671480967)) (node (lf 138001394393267) (lf 8264979109117012951084) (lf 138001394393267) (lf 138001394393267)) (node (lf 999917878626533526) (lf 122608700391472) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 16443547829) (lf 936852087995236394) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357615247) (lf 116561924087884) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115624304800) (lf 1135039059573309552) (lf 106115624304800) (lf 106115624304800)) (node (lf 843877) (lf 936836692550746120) (lf 843877) (lf 843877)) (lf 3285391)) (node (node (lf 31339370061861) (lf 954865385248079888) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893214411) (lf 954876384391053388) (lf 13893214411) (lf 13893214411)) (node (lf 16175145191) (lf 882808890453426188) (lf 16175145191) (lf 16175145191)) (lf 3350935))) (node (node (node (lf 9597722763) (lf 107212987195422) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446953) (lf 1135006073419169832) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709085573265) (lf 122609506451536) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040943823) (lf 7010510435711887654948) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389090457605750792) (lf 14228553763) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 139101174472891) (lf 954876382243569708) (lf 139101174472891) (lf 139101174472891)) (node (lf 1007643) (lf 134155384815672) (lf 1007643) (lf 1007643)) (node (lf 8389615675) (lf 1540144) (lf 8389615675) (lf 8389615675))) (node (node (lf 303139) (lf 138552693194819) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 1080980471284629562) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 801715503818473480) (lf 1925315) (lf 1925315)) (lf 3375377)) (node (node (lf 92919873962120) (lf 1144030863249358864) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912724082829) (lf 9298167932724164952142) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 103363622862862) (lf 1925227) (lf 1925227)) (lf 3424585)))) (node (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 927840489888661534) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806735) (lf 950363984107126792) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930605) (lf 801734202898137130) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95117487743109) (lf 98966986539038) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915996995749) (lf 8855337967672552390696) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728707) (lf 14161313828) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 1044925280483213348) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 253975) (lf 116561320296506) (lf 253975) (lf 253975)) (node (lf 106115691405471) (lf 918839889180065856) (lf 106115691405471) (lf 106115691405471)) (node (lf 761933) (lf 1044957722250641476) (lf 761933) (lf 761933)) (node (lf 139105067245805) (lf 1044949475376562256) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6641602578041397330052) (lf 9297870661063897497616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 8265069192104676802624) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 8707502790911056789516) (lf 15638241445) (lf 15638241445)) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3162479) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 8265006123018195828766) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523156041) (lf 122608164110348) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590605) (lf 130852622024752) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789794823) (lf 1144021518340046878) (lf 43432789794823) (lf 43432789794823)) (node (lf 12752044182) (lf 864790096044884012) (lf 12752044182) (lf 12752044182)) (node (lf 974919) (lf 1044957720505810986) (lf 974919) (lf 974919)) (node (lf 1675407238955417700) (lf 1044926379994841126) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12550660251) (lf 1080971125838446656) (lf 12550660251) (lf 12550660251)) (node (lf 17114325151) (lf 116562058444878) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 630578718380752904) (lf 1843297) (lf 1843297)) (lf 14093884496544365527102)) (node (node (lf 1892519) (lf 9297933711458680799248) (lf 1892519) (lf 1892519)) (node (lf 128107668906181) (lf 8855355999663247949896) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 90169349013516) (lf 15503777959) (lf 15503777959)) (lf 3260721))) (node (node (node (lf 110510650499205) (lf 3375485) (lf 110510650499205) (lf 110510650499205)) (node (lf 104465014505614) (lf 9298239963929923944478) (lf 104465014505614) (lf 104465014505614)) (node (lf 62128917192777) (lf 14966439950) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573222) (lf 12751994942) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1187857) (lf 116561320181804) (lf 1187857) (lf 1187857)) (node (lf 105015911211163) (lf 7379562415175108132908) (lf 105015911211163) (lf 105015911211163)) (node (lf 729161) (lf 130856849883184) (lf 729161) (lf 729161)) (node (lf 139104664330421) (lf 9003074050948594499626) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140627843072142) (lf 1135019269370642508) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 565315) (lf 7527136375461634375738) (lf 565315) (lf 565315)) (node (lf 942183) (lf 738665108900970504) (lf 942183) (lf 942183)) (lf 3514795)) (node (node (lf 57728185999397) (lf 954868683783012368) (lf 57728185999397) (lf 57728185999397)) (node (lf 8634004080183119200394) (lf 1080980472492589132) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257833) (lf 12617613324) (lf 15638257833) (lf 15638257833)) (lf 3473729))) (node (node (node (lf 11476787339) (lf 878294295977984016) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333661736) (lf 954865386858692648) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 114912724066449) (lf 1310803) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372026984762366017742) (lf 765702099828031524) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114908697059469) (lf 123157383241824) (lf 114908697059469) (lf 114908697059469)) (node (lf 106115557138605) (lf 1135023665873649708) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056413) (lf 122608701374532) (lf 2056413) (lf 2056413)) (node (lf 16980599019) (lf 1071971067906097200) (lf 16980599019) (lf 16980599019))) (node (node (lf 1351843) (lf 139652204838979) (lf 1351843) (lf 1351843)) (node (lf 125907840311429) (lf 9372026955618059157562) (lf 125907840311429) (lf 125907840311429)) (node (lf 1597603) (lf 1062924286098276360) (lf 1597603) (lf 1597603)) (lf 3424537)) (node (node (lf 127554691563656) (lf 810740302506950686) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306155323589) (lf 1144037464882528352) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 1062952875682791438) (lf 7449960491) (lf 7449960491)) (lf 3457357))))) (node (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 12550774955) (lf 954855490582806558) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 1004380791356112904) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 765702107344224292) (lf 16846282987) (lf 16846282987))) (node (node (lf 1140957195) (lf 864780748316999696) (lf 1140957195) (lf 1140957195)) (node (lf 1466419) (lf 7527136365566029725736) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 122606552743972) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913457) (lf 8707628904894762926116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114908697043081) (lf 138551552802940) (lf 114908697043081) (lf 114908697043081)) (node (lf 1135012671898730676) (lf 9372080991117006307372) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 2056403) (lf 129756533588076) (lf 2056403) (lf 2056403)) (node (lf 16846315707) (lf 12617924658) (lf 16846315707) (lf 16846315707))) (node (node (lf 1315075283132653602) (lf 1135030264486920288) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 8412670172895966150788) (lf 8265042170506912530496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 882808890184990728) (lf 7047258181) (lf 7047258181)) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3260771) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 1144013272002838558) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465358) (lf 14966390792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873101) (lf 1044928582776586282) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918813498284261508) (lf 878307491057238046) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098981675319574692) (lf 8265069178910537269288) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9003002018649834406084) (lf 1004410480183771174) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124990160) (lf 1062952877159186468) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1302679) (lf 900827140743299136) (lf 1302679) (lf 1302679)) (node (lf 12953575583) (lf 1135012671294242880) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 1062972121565462608) (lf 14832804045) (lf 14832804045)) (node (lf 139104127525053) (lf 15839232108) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368103) (lf 7600815242275805528080) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1080980471687282752) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 103364831576076) (lf 16443547813) (lf 16443547813)) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 8855337962174994251806) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843434569) (lf 9396019212) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167084) (lf 114359947362360) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956871) (lf 900827139132686376) (lf 9731956871) (lf 9731956871)) (node (lf 34638576115755) (lf 1080962878159061036) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 122607492284464) (lf 1777863) (lf 1777863)) (node (lf 139104664576213) (lf 103365501911082) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302559) (lf 116561655914568) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 123159530864736) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 846754804398145544) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148555359906676926)) (node (node (lf 22542605918217) (lf 927840488949137424) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 1008922878186094664) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 8707628891700623392780) (lf 62129453998121) (lf 62129453998121)) (lf 3277107))) (node (node (node (lf 900812293645844612) (lf 3539325) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416605737) (lf 864790095776448552) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085573325) (lf 14161281080) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 13959954512) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361898505) (lf 102266662314042) (lf 44531361898505) (lf 44531361898505)) (node (lf 9224227824150620029098) (lf 8855301941074556616748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843417) (lf 1004410480989077554) (lf 1843417) (lf 1843417)) (node (lf 16376463576) (lf 114354578456624) (lf 16376463576) (lf 16376463576))) (node (node (lf 123708011454609) (lf 123159530176579) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505183301) (lf 9371810782835944980538) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876163) (lf 90169080578056) (lf 1876163) (lf 1876163)) (lf 3326217)) (node (node (lf 57728185999369) (lf 954873081829589008) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162573) (lf 9372026965513663807564) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241449) (lf 130851279847436) (lf 15638241449) (lf 15638241449)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 7084324430306089467934) (lf 12550758539) (lf 12550758539)) (node (lf 8117504253868195217548) (lf 1004396184519131144) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 1044925284241702948) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167521805) (lf 116559172468752) (lf 5167521805) (lf 5167521805)) (node (lf 16308936883) (lf 8855301938875533361192) (lf 16308936883) (lf 16308936883)) (node (lf 8265082710607389065360) (lf 122608164306980) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129722499121) (lf 103365099257892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936828446616682632) (lf 139651064430718) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1564735) (lf 927843789899939898) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 1540179) (lf 2056347) (lf 2056347)) (node (lf 68727732084845) (lf 1062953972912341048) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 99517413531813) (lf 6198817656675055681552) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912860231) (lf 7600977398250670227520) (lf 6912860231) (lf 6912860231)) (node (lf 7315693605) (lf 12617580552) (lf 7315693605) (lf 7315693605)) (lf 3473695))) (node (node (node (lf 13221798021) (lf 3228009) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 954865386187603998) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532684431) (lf 1004393985764278284) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307900154029) (lf 97867272699952) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891648401540) (lf 116559172583454) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819259559) (lf 1080980470076669992) (lf 12819259559) (lf 12819259559)) (node (lf 1098999269653364932) (lf 1099000915765919782) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896947) (lf 104464611000356) (lf 7986896947) (lf 7986896947))) (node (node (lf 1261056277933637640) (lf 116561117970467) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12819325087) (lf 1135017069340753992) (lf 12819325087) (lf 12819325087)) (node (lf 778319) (lf 1071986468652433516) (lf 778319) (lf 778319)) (node (lf 1139548160517701820) (lf 114361960628286) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10847144904496058220550) (lf 9297915697060171284496) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485861384) (lf 9371954901322555981888) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 10738565132) (lf 7047274535) (lf 7047274535)) (lf 3195179))) (node (node (node (lf 40134926016521) (lf 3228021) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819193999) (lf 9371864810638310735902) (lf 12819193999) (lf 12819193999)) (node (lf 62127843434513) (lf 1004393985898496014) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007367613317292) (lf 107764757299268) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13892722831) (lf 1144021519011135528) (lf 13892722831) (lf 13892722831)) (node (lf 105016045559979) (lf 7527109346167288709164) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827015) (lf 116011227922480) (lf 1827015) (lf 1827015)) (node (lf 16980549845) (lf 11408900138) (lf 16980549845) (lf 16980549845))) (node (node (lf 10551960982613777399822) (lf 1144024269602144328) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304800) (lf 1080987067951743072) (lf 106115624304800) (lf 106115624304800)) (node (lf 1013431976714764448) (lf 87970057420808) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195139)) (node (node (lf 57727649128487) (lf 1135006071808557072) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 8855446071655795523656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 855760899175481356) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391803))) (node (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446957) (lf 116560313516072) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595529) (lf 14966816928) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114734831) (lf 15839002732) (lf 17114734831) (lf 17114734831))) (node (node (lf 44533509398537) (lf 109964250480712) (lf 44533509398537) (lf 44533509398537)) (node (lf 9224227823600260169882) (lf 9371846803936382615596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761883) (lf 127558314950712) (lf 761883) (lf 761883)) (node (lf 1900760) (lf 127555966140464) (lf 1900760) (lf 1900760))) (node (node (lf 1008911880453079184) (lf 131955624009840) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747322053) (lf 954876383183093818) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 765686706665242632) (lf 1892547) (lf 1892547)) (lf 3293453)) (node (node (lf 128104447402149) (lf 1008922874427998224) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 1135023668155351118) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 936836692953399310) (lf 132506789159081) (lf 132506789159081)) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 864790095105359902) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 122604673761288) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478797) (lf 91270202916902) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95117487743115) (lf 1144021517400522768) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308986035) (lf 7600959370658021179432) (lf 16308986035) (lf 16308986035)) (node (lf 8855446076609772716176) (lf 1004417077119418404) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488242360368) (lf 8707664933691781955620) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013756563) (lf 116560715268131) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705567) (lf 1135009372759359546) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389402717) (lf 14161526846) (lf 8389402717) (lf 8389402717)) (node (lf 1711436586065690716) (lf 936856487249707076) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 99517413499013) (lf 954849992085061648) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503843527) (lf 9298077853035035983936) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 129751499767816) (lf 15906709733) (lf 15906709733)) (lf 3195173))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 103915460010125) (lf 7527136360068471586846) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125265038) (lf 116007872430092) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091597) (lf 114359947362352) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43431850270727) (lf 1080971123556745246) (lf 43431850270727) (lf 43431850270727)) (node (lf 12752142502) (lf 9371954888128416448552) (lf 12752142502) (lf 12752142502)) (node (lf 680007) (lf 122608164356138) (lf 680007) (lf 680007)) (node (lf 1126034063570387122) (lf 103365233475622) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 3959676955) (lf 1008911880586788928) (lf 3959676955) (lf 3959676955)) (node (lf 1564831) (lf 1080976072835465292) (lf 1564831) (lf 1564831)) (node (lf 1827023) (lf 15973736558) (lf 1827023) (lf 1827023)) (node (lf 69827243663423) (lf 129756331606096) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 11342766215) (lf 7084324422609508073488) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147913) (lf 7600977402648716738632) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 846766899294666764) (lf 15638257831) (lf 15638257831)) (lf 3178801))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040583335) (lf 1135023664934125598) (lf 16040583335) (lf 16040583335)) (node (lf 62128917192781) (lf 1004417075643023374) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574799) (lf 130854501482606) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892706439) (lf 918841537910636588) (lf 13892706439) (lf 13892706439)) (node (lf 103916399583387) (lf 8855274919476792344620) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 122609505796144) (lf 1777753) (lf 1777753)) (node (lf 16443416757) (lf 1062952877561839658) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191075032088930599054) (lf 116561923375171) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953567392) (lf 1144046258828066928) (lf 12953567392) (lf 12953567392)) (node (lf 876645) (lf 1062937482117349384) (lf 876645) (lf 876645)) (lf 3293443)) (node (node (lf 26940786647049) (lf 8855274904083629555728) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772262603) (lf 8265069198701746569292) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 936852085981970444) (lf 132506789404873) (lf 132506789404873)) (lf 3375425))) (node (node (node (lf 10403029131) (lf 107213658325027) (lf 10403029131) (lf 10403029131)) (node (lf 62125695639569) (lf 1144013272673927208) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178595473) (lf 127558315409512) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718439) (lf 7674593222366639472676) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389090457605734408) (lf 14228553891) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103916399665325) (lf 9298086849239174463532) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825608356753915930) (lf 1728568) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523833403) (lf 1062953972912341040) (lf 8523833403) (lf 8523833403))) (node (node (lf 319523) (lf 138552693776508) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 1135023666813173818) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 103363220209672) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 127554691580068) (lf 9298239956233342550032) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886871749) (lf 9372026966613175435342) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 882808890587643918) (lf 7449976939) (lf 7449976939)) (lf 3490121)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 116560313434142) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556239) (lf 1004417075240370184) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722466349) (lf 93469226237994) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787525) (lf 107214464598046) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702859460787) (lf 954875282463490088) (lf 134702859460787) (lf 134702859460787)) (node (lf 1990867) (lf 14966620196) (lf 1990867) (lf 1990867)) (node (lf 132507192074449) (lf 11006312484) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 188423) (lf 1008913531397734458) (lf 188423) (lf 188423)) (node (lf 140200686117051) (lf 927847088434823232) (lf 140200686117051) (lf 140200686117051)) (node (lf 1024093) (lf 1071979320014913604) (lf 1024093) (lf 1024093)) (node (lf 139105067245757) (lf 1062963873886077008) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8412526040113757855906) (lf 810740301567426576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 8855365002464456196160) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 78074720927756) (lf 16443613413) (lf 16443613413)) (lf 3326245))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 846771849111306380) (lf 8855301933377975222302) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412365) (lf 1044957718492545036) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 134151156957232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961376916589078724614) (lf 107214464679976) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 104465551376534) (lf 918833291573428268) (lf 104465551376534) (lf 104465551376534)) (node (lf 581655) (lf 1062972119015325738) (lf 581655) (lf 581655)) (node (lf 204517485224036) (lf 12617826342) (lf 204517485224036) (lf 204517485224036))) (node (node (lf 12550627475) (lf 1135014321366990912) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 1008919578309034062) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 846753704886501384) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884494345342271550)) (node (node (lf 15503515783) (lf 9371720687753653223440) (lf 15503515783) (lf 15503515783)) (node (lf 128106595131529) (lf 954876384122617928) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071984270166769830) (lf 765688905688498188) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3309873))) (node (node (node (lf 110512261177481) (lf 3391869) (lf 110512261177481) (lf 110512261177481)) (node (lf 130854635782310) (lf 9372026940224896368670) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750363153) (lf 122606553661476) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503521126143666995278) (lf 13154648132) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9346855575561) (lf 1080971124496269356) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001528610987) (lf 7527136367765052981292) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272277) (lf 134155384815664) (lf 15101272277) (lf 15101272277)) (node (lf 134705544077493) (lf 129753781469226) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8191210140077751713934) (lf 1144026468625399884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 7600923351756606799930) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 846766899026231304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 57727112224777) (lf 8265006115321614434320) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1135023668021133388) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 8707718963693170966540) (lf 128108608430249) (lf 128108608430249)) (lf 3506497))) (node (node (node (lf 11476885643) (lf 878296495001272336) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 8264979106917989695528) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353741) (lf 1826976) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 6567806592340562624548) (lf 1974385) (lf 1974385))) (node (node (lf 88520417992841) (lf 123158390014048) (lf 88520417992841) (lf 88520417992841)) (node (lf 139101174472885) (lf 1144030865128407084) (lf 139101174472885) (lf 139101174472885)) (node (lf 1810587) (lf 114361826435152) (lf 1810587) (lf 1810587)) (node (lf 16980598971) (lf 13959299120) (lf 16980598971) (lf 16980598971))) (node (node (lf 1368227) (lf 139652205404286) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 9372080998813587701818) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 9127198728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375389)) (node (node (lf 1400875) (lf 6862945487022662680606) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1135039061720793200) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 12617629710) (lf 16040960235) (lf 16040960235)) (lf 3490125))))) (node (node (node (node (node (lf 1138821) (lf 3490127) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 8264898036627138740254) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 116009215262728) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 90170691289124) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020005387) (lf 878307490117713936) (lf 3020005387) (lf 3020005387)) (node (lf 168232929878050) (lf 7600923341861002149928) (lf 168232929878050) (lf 168232929878050)) (node (lf 132505178546321) (lf 1004400584444756004) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856716849) (lf 93469494558756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114909770817677) (lf 139650057355299) (lf 114909770817677) (lf 114909770817677)) (node (lf 1135012671898730668) (lf 864793395116638266) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1728667) (lf 129757338894444) (lf 1728667) (lf 1728667)) (node (lf 16846250171) (lf 129754318340146) (lf 16846250171) (lf 16846250171))) (node (node (lf 10773348923201055662114) (lf 1144037463741677664) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1630279) (lf 8855337980866691924032) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 936852085713534984) (lf 7047258149) (lf 7047258149)) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 7084387480700872769566) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 1004380791624548364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 1062942981286101034) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7527046280383705464964) (lf 900827138461597726) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134153036538034) (lf 8855364989270316662824) (lf 134153036538034) (lf 134153036538034)) (node (lf 990910679573217476) (lf 1004417077253636134) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507124957392) (lf 12617809956) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1237127) (lf 918839888039215168) (lf 1237127) (lf 1237127)) (node (lf 17114341567) (lf 1144019870549000256) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 1071979320820219984) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703836) (lf 15973449838) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1324080283297005574) (lf 954855489643282448) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 99135754527527676485877828) (lf 1135023667215827008) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 936836692819181580) (lf 15369543845) (lf 15369543845)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 12819194023) (lf 9371846796239801221150) (lf 12819194023) (lf 12819194023)) (node (lf 44535523123217) (lf 14966423564) (lf 44535523123217) (lf 44535523123217)) (node (lf 8855504637150434525356) (lf 129753110380600) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113809185431687) (lf 918841537642201128) (lf 113809185431687) (lf 113809185431687)) (node (lf 11585104751532957909018) (lf 1135006073687605292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777815) (lf 14965735472) (lf 1777815) (lf 1777815)) (node (lf 139104664576181) (lf 855777391849898026) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 34636696870927) (lf 1008916280780783688) (lf 34636696870927) (lf 34636696870927)) (node (lf 1441187619047669808) (lf 131955623886960) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709622460577) (lf 78074452492296) (lf 123709622460577) (lf 123709622460577)) (lf 140203706269886)) (node (node (lf 57727112241189) (lf 116560313319440) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 1080980472224153672) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040712) (lf 93467883945996) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3326259))) (node (node (node (lf 900812294115631238) (lf 3359103) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 26941055115281) (lf 900818892795478056) (lf 26941055115281) (lf 26941055115281)) (node (lf 132505178595533) (lf 14966587448) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 1062977066146562152) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44533509398543) (lf 107214867431482) (lf 44533509398543) (lf 44533509398543)) (node (lf 9224227824150620029082) (lf 9298023798844391161900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777865) (lf 1062972119552196658) (lf 1777865) (lf 1777865)) (node (lf 1999080) (lf 458800) (lf 1999080) (lf 1999080))) (node (node (lf 105563922088080) (lf 123159530987616) (lf 105563922088080) (lf 105563922088080)) (node (lf 11953940561512800755778) (lf 954873084648161338) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1876131) (lf 747672308155727880) (lf 1876131) (lf 1876131)) (lf 3178765)) (node (node (lf 89464347826477860678582308) (lf 9371846788543219826704) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 59928551661581) (lf 9372081008709192351820) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 765699907113009166) (lf 128108474212521) (lf 128108474212521)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 15772115115) (lf 954857689606094878) (lf 15772115115) (lf 15772115115)) (node (lf 8707800064226900869260) (lf 116007603929096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 1062939682751217700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217707533) (lf 116561319952400) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816485367955) (lf 9298023796645367906344) (lf 102816485367955) (lf 102816485367955)) (node (lf 8855378520966094717072) (lf 950363985986175012) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129454063665) (lf 855774093315014692) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936836693155233932) (lf 878307492936286266) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35738356244511) (lf 116560716267578) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 1728700) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347548) (lf 13959299128) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 95119098552453) (lf 810734804009205776) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893181639) (lf 954875284074102848) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 8707718961494147710984) (lf 7852564549) (lf 7852564549)) (lf 3490079))) (node (node (node (lf 882795696314450053) (lf 3309929) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 103915460059277) (lf 8855274911780210950174) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125297862) (lf 1004396184787566604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091621) (lf 10737877040) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171471) (lf 116558836293662) (lf 1171471) (lf 1171471)) (node (lf 12819259543) (lf 1135023665605214248) (lf 12819259543) (lf 12819259543)) (node (lf 729159) (lf 93464058789930) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 8560226089090658467876) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269787) (lf 116561118781504) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 1144024268595511368) (lf 17114325179) (lf 17114325179)) (node (lf 1040479) (lf 1099008066416705644) (lf 1040479) (lf 1040479)) (node (lf 9335178535360133824700) (lf 129755123646526) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1384615) (lf 9371702673355143708688) (lf 1384615) (lf 1384615)) (node (lf 128106595147973) (lf 9298239982621621616704) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 6272631652368769122316) (lf 7449927719) (lf 7449927719)) (lf 3244331))) (node (node (node (lf 4899282953) (lf 3277173) (lf 4899282953) (lf 4899282953)) (node (lf 16040583339) (lf 954876381304045598) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395977) (lf 122605076348942) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 114361827065936) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 864785697394393132) (lf 10671480971) (lf 10671480971)) (node (lf 103916399648939) (lf 7600896322462261133356) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826967) (lf 122608297689136) (lf 1826967) (lf 1826967)) (node (lf 16980549813) (lf 8707664936990316838954) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960982613777367054) (lf 927853686511222860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953567420) (lf 1135030263480287328) (lf 12953567420) (lf 12953567420)) (node (lf 1013431976714698912) (lf 87970057486344) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227907)) (node (node (lf 31338833174537) (lf 1144013271063314448) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 9298239987019668127816) (lf 1663051) (lf 1663051)) (node (lf 13282160193960348811304) (lf 1062926485121531916) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3506491))) (node (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 62125695672337) (lf 1008905283852566568) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912858284177) (lf 122608701145156) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194319) (lf 15973220462) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389073414974177288) (lf 112163273736268) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106115557187765) (lf 954875282731925548) (lf 106115557187765) (lf 106115557187765)) (node (lf 1007691) (lf 129757338239032) (lf 1007691) (lf 1007691)) (node (lf 2056315) (lf 129754989428784) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880453079184) (lf 138552693194787) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840344261) (lf 9371873833230728282170) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 765686707202113544) (lf 1892515) (lf 1892515)) (lf 3162383)) (node (node (lf 128104447402121) (lf 1080980468466057232) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939107644646129676) (lf 1144030867410108494) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638012073) (lf 10738581518) (lf 15638012073) (lf 15638012073)) (lf 3375433)))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 900818892124389406) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 116011094310920) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 11141382182) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 112709673787531) (lf 878294296917508126) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308920467) (lf 954873083440201768) (lf 16308920467) (lf 16308920467)) (node (lf 942163) (lf 1044957720103157796) (lf 942163) (lf 942163)) (node (lf 13577312604388730732592) (lf 97867541135396) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 945853788618670227) (lf 116560716128314) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953575611) (lf 1144016572014116922) (lf 12953575611) (lf 12953575611)) (node (lf 794717) (lf 14966833214) (lf 794717) (lf 794717)) (node (lf 14020088513050675347548) (lf 1044942878306795588) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229502117) (lf 8264852992934283558928) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893165191) (lf 9371864829330008408128) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 720654015100207116) (lf 16443580645) (lf 16443580645)) (lf 3227941))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 7600923336363444011038) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092016033906830) (lf 122604942196748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 127554087092272) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43432789811215) (lf 1134996726899245086) (lf 43432789811215) (lf 43432789811215)) (node (lf 12752142486) (lf 9298239969427482083368) (lf 12752142486) (lf 12752142486)) (node (lf 974931) (lf 1004410480452206634) (lf 974931) (lf 974931)) (node (lf 2007157) (lf 936839987327270950) (lf 2007157) (lf 2007157))) (node (node (lf 10671579283) (lf 1008913531800387648) (lf 10671579283) (lf 10671579283)) (node (lf 2089151) (lf 1135019268364009548) (lf 2089151) (lf 2089151)) (node (lf 2089183) (lf 720652915320127496) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902529118) (lf 130855843250256) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15503532199) (lf 954857688666570768) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035269) (lf 954875284610973768) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 7010501415318493364236) (lf 16040911047) (lf 16040911047)) (lf 3211569))) (node (node (node (lf 110512261111943) (lf 3187075) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040386703) (lf 1144030864188882974) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395921) (lf 1044957718626762766) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324303) (lf 134153036365940) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13892837519) (lf 927848737165393964) (lf 13892837519) (lf 13892837519)) (node (lf 138001394393259) (lf 9297996777246626889772) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288969) (lf 127558314950704) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 12617859114) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140627843104918) (lf 116561924350028) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953551008) (lf 1144052855897833596) (lf 12953551008) (lf 12953551008)) (node (lf 942181) (lf 10738532360) (lf 942181) (lf 942181)) (lf 3326211)) (node (node (lf 57727649128485) (lf 7379562399781945344016) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980235) (lf 8855365009061525962828) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404841) (lf 1044938477039058956) (lf 132506789404841) (lf 132506789404841)) (lf 3408193))) (node (node (node (lf 11476770955) (lf 107214866432035) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446929) (lf 7084387486198430908456) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085556937) (lf 129757338665068) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911055) (lf 8560036937906308562980) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724190736521) (lf 14228553795) (lf 79724190736521) (lf 79724190736521)) (node (lf 139100906021045) (lf 1008922876307046444) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827037) (lf 1826872) (lf 1827037) (lf 1827037)) (node (lf 17114833147) (lf 12751192112) (lf 17114833147) (lf 17114833147))) (node (node (lf 352291) (lf 139652204838947) (lf 352291) (lf 352291)) (node (lf 125908377247941) (lf 1144030866067931194) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 855758700152225800) (lf 1990851) (lf 1990851)) (lf 3522833)) (node (node (lf 1044928033423917192) (lf 9372026932528314974224) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 1080987070099226720) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742795) (lf 936852086116188174) (lf 7315742795) (lf 7315742795)) (lf 3375437)))) (node (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 59926403964941) (lf 1008905283181477918) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197523471) (lf 1062972116733624328) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 103365502828586) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552868493) (lf 837759151492251678) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573477) (lf 8265060171711282511912) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728659) (lf 122606686961702) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 882808892064038948) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671546515) (lf 1080971125435793466) (lf 10671546515) (lf 10671546515)) (node (lf 1581247) (lf 116561118920768) (lf 1581247) (lf 1581247)) (node (lf 15101305045) (lf 1099000917779185732) (lf 15101305045) (lf 15101305045)) (node (lf 139105067180221) (lf 13960183888) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8412490009117514285188) (lf 6862945479326081286160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 9298086860234290741312) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 738678309214519308) (lf 15906676933) (lf 15906676933)) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 9298023791147809767454) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62127843434573) (lf 1071979316256817164) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307497500845) (lf 1310768) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961593089371192508422) (lf 878304193193394216) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4362543145) (lf 927840490828185644) (lf 4362543145) (lf 4362543145)) (node (lf 974871) (lf 1099000916034355242) (lf 974871) (lf 974871)) (node (lf 16980549875) (lf 8560226090190170095654) (lf 16980549875) (lf 16980549875))) (node (node (lf 12550627467) (lf 1144021520621748288) (lf 12550627467) (lf 12550627467)) (node (lf 35738356228145) (lf 1080977172347093070) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 8707493781512778776584) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 115457101795695841518534718)) (node (node (lf 1384489) (lf 837768496401563664) (lf 1384489) (lf 1384489)) (node (lf 128107668971721) (lf 8265069196502723313736) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 765688906225369100) (lf 1908841) (lf 1908841)) (lf 3162419))) (node (node (node (lf 756683911430455428) (lf 3416479) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130853293572238) (lf 810742502201327656) (lf 130853293572238) (lf 130853293572238)) (node (lf 62127843385361) (lf 122606687879206) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735787) (lf 1044949473497514064) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 26939175854093) (lf 1135001675037114412) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816351084699) (lf 7600923344060025405484) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368585) (lf 1728560) (lf 14564368585) (lf 14564368585)) (node (lf 9298262528114529304756) (lf 1062947375842476080) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 106113677910161) (lf 116562058567758) (lf 106113677910161) (lf 106113677910161)) (node (lf 1630403) (lf 954868686601584698) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 7010501413119470108680) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 31339370061833) (lf 8855301925681393827856) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551710733) (lf 1144030867275890764) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145189) (lf 8781587004781436207116) (lf 16175145189) (lf 16175145189)) (lf 3522881))) (node (node (node (lf 13624500363) (lf 98966986424336) (lf 13624500363) (lf 13624500363)) (node (lf 11216124835161333661712) (lf 9297996775047603634216) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123709085556881) (lf 1004393987374891044) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946281) (lf 765702100364902436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697059465) (lf 131953476264048) (lf 114908697059465) (lf 114908697059465)) (node (lf 139101174472877) (lf 9371954890327439704108) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827019) (lf 116012436914256) (lf 1827019) (lf 1827019)) (node (lf 17114816755) (lf 15570108464) (lf 17114816755) (lf 17114816755))) (node (node (lf 1400995) (lf 1080987066810892384) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 7527172407557188288576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1044909887320424456) (lf 1876069) (lf 1876069)) (lf 3391773)) (node (node (lf 10994736881380184383522) (lf 7084306415907579953182) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306960662733) (lf 1144046260975550576) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846266603) (lf 104463134605326) (lf 16846266603) (lf 16846266603)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p31603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x424e23a8434a123148423e8548a11f177c2be86230df61c9a846c59b0339422e26b845d0a7d12a629384a8a01b145c8065089850a0ada825c0c902e11e1e3ea87dd10d220743c3881b2096052a843c4e51f9b12647e65031a06240323c8c7e10f214216144908386560ada840c81310d21f2c163907f850a401283ec52108fe152a83dc4e50dd141e6286872aa0ef205c83ac8550ef53fe64348ff8a0e7217c42e8714a0e31f543ee8869103a1e1c40d814b09da15027f3cfe702953f8e7f18866909b214c426506f8a720cc47a1505b8a5e145c82d506d8a6e0ca40ab850d0e8540b68168786a0d71c0437f857c9f0f12647c35069819610c2833c4990a4a12a2832c499095112961b684a4a0c711a41e9840c8a87145429587d51026216c1a285430d1a1c52830c5950c89417e0418142a0bb12642524a61903a206a52fca5f14c21ba27e8c5fd0d323f4282dc4d9204a150282cc11b200101a629b833b0cda1d1a033c067000a01a282bc53706761d0a82ac5230e553fc62ef8ff0a0a71e1c43490518faa0d12428c5b10b2a2142827c64f0d29413619b8f12a09712cc2a050498b7e1bb2823c6c10da2411633886750af9410e19b8742a0831b0c369857ca07f19b43a050338a6e1afc36586f7206529862708a60a07b1bb42cb86dea0770a2417150399c860cfc71850378de61c4a81ac28905cd40ce3a0865f0cca15f2818c81310d21e1c817c11b0295409e2979026a05b21a44094ff98a5e3fe2815c539064240a60928156a04f150440988691ff31e1c4338ff89ffb14bc7fe4ffb8a3a3fea805c533201540961a19023903620743ee502189ce407e2f486ec86a30c641a8501d9026406e4348866a03317a43545017865a4056092901385120ada807c32d0a72403a808c20f0af9403e0928f429ff70c4c7fd4a5f94c21b5452f500d89b21502805c4e10a3e1532804c73910ce21a43ea83429ffb14547f08ffd10ba12c442f88150a81401e2998ff4a00b0cd415b500390be2172800c531061e04d40a54fff90be1fc27fec52f0de23f8439c885d10be21aa7fdc52f0de23f8442e885f0f1221ac7fcc14b097e1ce27fbc703065e1d0a18ec7030a6e0c743a14ff589ca3fa27f9c7130a823d867b0885c9fe314dc2e9857d0e02197c3a04fef89321b442e8857c9fdb1afc365857c8f1f20743c74feb90be1dfa7f4c5230a993f9e1a18fe58f0e3f8e43487d49fc31bc4389464d8a6619327efc6d51fbb13843744fdb8a4a0db425345bb8b76134a7ecc7030e853f5e2c686209fab08242be4fd380ee028a7e8c5950c8d3e760bf8077045e08423d6c60300ee08cc10840ad84f23e743ca407d80fa143a054c0a9000e02b23cfc4e709a506ae2fd8fce830f00dc0b9879f0356154c2ac81871f8a3f3a3cfc1730f3e1e8442b88590f261eb40c385551f9f01c41004fcd8a3e12a27e5c4e71f9317bc3754fc78a1e3cec1fb80aa9f8b3e0c3c947eb90221faa7e1cf9b0f253f061fc84090a1d0da61ad83689f7f165c2f848518d3217c23acc75910a13ef63dc882d90a620b27ddc13f027a00823b4c8590ed13ee6339857c9f6f14a439547498e92000a0d4c1750b5e06a27dac0df04f13ece0d781f89f6304f41734faf8f3e215c7d6c7b504f11d363a680029f5716843224fa99f220a021c2c35d080e0e127d3c35b0b1e0daa7d2c40307ea143a7d1c50908211cc63e188530f5d1ca639484fb0e613e861ae8384909f16c42f846bb86b60dac35d883d8fd21efe41e884e8e973e7441a42878d5605e43f1874b0f7e0a1a3a8c06f04021ebc3a887c3050d3e7e0bd8029046a066a3d5c5f902ee1eaa7cec8590f6d1eae03783e70f553dde0bd8f768f571884419874b0f56080241cc75910713e6e42b879e9f3305ec01685a703411e8e41986208b6f1e7c3a588290b9110b63a887a280830d7c020842d0b6e0e620ffc5f903fd3e5e32185ff0c02143a7cac33f04f53e4e13d8f918f3e215c3da4f8f824e0aea3e2c8590f591d4e3a987c49f1b3e0c3b34f8b86ba00b42d383809f130d7401685a707053e1e27084aa9f0b05d40d44f8390ae1eaa7c0c6030c8d1f0642c87c0882b05e4143440f882a13e4207476d90221db23f3c8530fcd3dfe35882989efb05ec01685a7033d1e5e42987969ef716340c54f798c1a01fc1084f778b4a1ac414c800903453dd63d588571065193628f84dd0a95192632485610c993dce0bb803703553dc643487869edf167c39343cd806a0f327b6c533093213742694f6b8a6613942a64f698a6611941e984309eb314d47ac43bb87760ebc2694cd199a633442694f678e0e1c142be4f658c7a0574302c13900410f362d681ac878f0f3426283c68ba3181c302850e8b9f17442a985ce9ec71dfc7b0c85f10293d7e1e883ea900f0f6421b475b8eb6201a25cc4bf09721ce27aec535071e0f4c23184309eb71bf410282f905d13d661c784349eaf0e3c299846b08613d5638187449ea714cc23b85210a913d4638186b305313d3e096878710d21de27a6c531026a1bd40a68f4b8e723d263c7881d10dd3d1e09982c69e8b183428742e585aa01f410842e385ca1434171463d823e04dc0ae463b8c5218ec2be462b8c5618f42be4f438276055a7a0c52b08c213642a24f3f8a2614ac22b8f3d89b214f279dc07500f2143a79cc1730311) (ReplayFast.packedGroup 6 0x12b2253c499094d12ae24c84aa87b70d841ed437f86ba0dfa1c0c35d070110c629a84308aa314cc2a8439986be0e62108c17f042110ce29a8432885f14d421744358a6a10d221bc535086d1d0629b87408e8b14dc3a2429983020a620adc53902b5055629c815482af14e40ab41598a7205623a3c5370e8d4236271908ca1770cb485d512d8646429a3d6c17f0f593de60bf8f789ea7138c7a9463d8a7218f288ad11515c944ae2df81dd078e3df47055129804e0192893c0270819449638086ff0cca3fc482086e682bb14e40ae51238c92186472351218722134a88fcae515ce364c23d8d9595ba192430c8d94a23b115488dc6191e6944660a484f10845445e1c7846f0795445622490e5019a2b7a889c6191cd9435e22490d721c941de56e8adf0c320f441f44f3d89b214ac09690771e7944461e98410a21f139c2f486e49feb2b8428f84e11fe943de29a838f09a543d636a86e8a1bf1f343c4509d865a424609282b69a772b940bc8d3b14bd4236299852108ee152a81fc53309ce120c2a8502f84ea1a5280fc52115ca14cc52f854908fe26d413a90dea01b218c3fec81d0ff93ffe29990909ebf0e247af83a91ffe1fe27f9c59b0be13fa6378851d0e253d3e2958ff29dff1adc3744d838a56403269dc9b504ea26d45728ae715ba19240548619011a373a2a0c52b0a81217642f885d0e25219e23f81668eff14c4817477b888643e23a8c17b21190d061398ef282f3410c8838eff14be05e427084e50efe2bda0bcca5f220e0afc8838a5f1dfe1d44889817906824442254c3b300cd0d0629786f5062243d429985230a9234ec139834120121f543ec84bf096221a442a88670ef61cec32a812d009e12a4575846b15e534ee2548af895ff4004576c4db009e3d3a56ad075025905e656a82bf0a5605e4581827315d92b562958ad504e60afc576c81b20192b4e2998fe895971bec37c857c937b13f4286872e8ea3441c77f8a5f0ea2130c27084e515ee1dfc37b903e8fe721543f9477f857e2b440bc8afc8ea3442c3bf462f8c5e1d423bfd01f220e3bfc52f82bf222a1dfc5658aed15fe013c29985230a92443c84e847d00ce02a44de8d3a9597441c18890f7221e297c77f909d00ce431c18189b100920cd46c1477fa20e297c77f82bf222a2b2c569804f0a66148c2a4910f213a1dfa88ad113222205e61888178a22712a45685111a18e2b220bcc6f502f212c480447858fc21e12862c335024a14e427e90c52051443e29190fea13b148c84e477f88fa019c4d980a9221a2b323a8c6230af91ab6434852f10ce1ce20bcc1330a2e14ac37a83110a82204c40a886910be1f2c433877f058e0b2439c873b028605e435685fb0ea11f0e42987c2a21b02346a0510b8dee442629b903ea20f441c2708ae0a20f431c55d51058a2e440e37a902782660c547a5d027096612c47a550e1a1c226d284ec53302c24272821c6f70a6e410a880c5370cd61d02834c539071e11bc83450cb8a72432a875c6f720ad435e0658adea1970cec0ab50b1813a008277fca5f0dfa3bfc0a290eb0a46435c27290dd21fe0afc88090cb21620c343a18ac8a163046c09890b0a1971bf413990cb1605440652f8313158a09cc1958ef6a1ff14cc2a6854921fb12240b350fb809a03d2858c5312161435e86b90eaa1f30e241d54ff5936a297c8558f5315ca2b7405482751fe943ae87590f4a1ef12a457b50f595ee43ce27084a8a1d73bfc87590cd21e243a456450f18626438a877c6cf0d9a2b02876c6ed0b6716cc26950eb957643a617b86cf21cf0a2415350e588aa116c2248add15b63d7456f4755800620443aa50e38a2e04c4818c531206126f64de808d15e13fde29b8ff6a1c32b74054808d08ae369a861c81510be1dfc0a14effa186148c77f90dd14113fd60468dd08eef1f843bb4eff8a46437429984e51fea058486b813b0dfa0cb485d81251362297c13885330a92033c06b8cdf0a1e134c1b090df1ea60ec41d983db1dfe35f42b0857503ba067474950df94be019c0248d7c8fff21a43ff50dd8dfa0bdc367872aa06b1bf417b9034937309cc13889b8a1b73cec86cc0230145435e29186fd21ae1cac17b8abaa1af1b3c55d50c3a1860bdc7a18a088953126425444a58932129286ac08d088203c27edc4991fb5210e4228842a1a7131c37450d18ba61b92867c5290e4d433637e90cb865e1d0e29b87429e870cb40928f42a187430c864c16b1cb1431e36786e889531b342544f43827614e47a190c5a0960572861c13b0dfa0cc417490bb024a092415d481b903620743ee83489fcf14c47f34fe5861e046c1a18fe52001430680187d6a17f0c547a5c52f1e9540262979008a17b0a9c364c6c90dba15f285dc539024a04ec0ae50b98a4e1cba85bc3d30a1d407629585150de240727ecc3170a663f6285ac783103a218a7a5cf4b0295429e29b90a6a16713ec27e82e6a163052c7f283469fc73f8c1a2502989fa13dc81447cd90be1f32857c023014d42b60398020a047408c1a350ab8a66120c27185488fbf1f843ef4805908a2012854c4f10285429e37b8742a14b012c09650a38d6e0a9a850c2770691427e32a8690a03b1ce480e8540a13b12242a750999ece426229ec4d708b614f284dc49d0a1d426619582e705d20a5480850978b6a17c284ac04b1b25)) (q (ReplayFast.packedGroup 6 0x112c56d836d15ca2b7c2f4838f07850ece3f88a5f007a26d4024910715ce1474570849909c2352469d83b315b6019c5748add0152023469b4ae989b6149423e846715c62b7c8978389102e1fcc57483a8876726d402484830bd211e45718add015244bc046881f1a6e36a46158777076603d470684d29a771fc452f803d136a01245708ae51a7609d46a68fdb00cd35263f88a5f007a26d40248ae10c9a354c57180671fb643823f8c03d15c213840b887f108723d923f8cae1007a05c428f8a5f136a01248838ae70a3a1a5c7fa8adb09b61fc423e847115ba2b7c0468f5f15d30d8c86b47f1807a3fd457084e1203e34ea34bcae107eb13847b2403da20e2b9c28e8ae109c2297c34b8adb009e136c01e843907ea11d42448adf15c60e2489788170fe641241d543f587ea441c52f8ae115ce147434b8adb009e00f426d8ae50b8a1fc41b189b90c92444c56e403d87ea1a5c56d8ae10c9a2b8c574844f15ba149486b83f515c21934571869715b62ba42218adf089e2b741e98a5f009e3df41bc8d4900ca00e401e84309a9335246a781d31a992ba61fa8ae114be1a5c56d804f093213846398d531e9a0194013909287eb1a5c56d84db14be013c8838ae70a3a2b841fa843915d211d42448adf15c605ac1c4912f102e1fcc1d48363218a435a574c3f502121a5c56d84db14be013c8838ae70a3a2b8457285c50fe20d8c6ca89b98a4a435a3f8c439075a1fc43f987f9102e14fc571847f08e641da1fac69715b62b84270910715ce399c1fa8f6515c605ac221844f15be2b74065852507a610cc218864f0cd60e5c57486f11b06204c80d89b906f2435a1face670d2e2b6c26d8a5f009e441c573851d15c2138484580fd1eca2b8c89788170fe60fd42df83ab075a0e1c1c4836315be435c27c843087eb2b6c26d804f0d521a9c2fe83f521ae1494325859d0dcd435e27084a687eb2b6c1b180270b3e0ea41c0838707120fd42188adea12712ac847c6d51575422e0278d929ccf297c34b8adb009e2b845728e6701fa040c845844508a2116c56f8add15c63da429283d3007a44a4206508b8d2e297c56d804f15ca171426d910715ce147457084e11eca2b8c89788170fe60eb478f8363061641c636a84aa9fdf009c2534f4d824e00f42694e6795b62b9457084e11b26114422d8add15c614942a4485986ee417234bd10715ce1474570849909c2297c7a688590872121c23d848515ca2b743248ae30c3244bc63b881910861a5c02383b3078238e42698e671c1b078408c8f3c8d2f297c6aa8e0d0b7e1a5c0ef8e469c1b355452f8e6703ca391a42ccf4d15c2138442c85e91fde011c3268ae309b2126452f8d83102e41d47ed8add20e210f456f838f07863df4847838f0a6a424c70681d32115424e0f0812d0232134a847ce371c0e076c845c12d023243da838cfef00b6297c72f8e3503ae382c0cf8f7d0b4a12aa7edc4e11fb53fbe3268ae314be0f1c88b836d15be2b7421e8d532256397a42ccae10c9a2b8c8838ae51fde3994572845521ca2b7407b88589fdf193457184e11cca11542248add15be0db41c783c49e9b441c573851d15c213847a68439090e11bc23d848515ca2b7c56e8ae307a2186489788150ff2400c1f483630e321adc2554f4d95c2138488388cf11a23d342f486a70d5217f47e7864b06da12941e186c1072215f27e7c59d0dc93d3657084e11eca05ac571910715ce2b947a690d70206216456e8f7b8c92446a7b2c51f0a913d36572910714be2b8c0b590d7223e3bf40ef8f0e9373233c468873b061a217a434c1210041217e092883e90b314941b684a5081e10342ce83d50c89215e1e3911706c60db483b48558ba6423a429c6c11fdd212e2969118908b14ac83847878a561e1a35dc58f0d7520fe29c8f648f57087c3d5483b862a3d3241ac265137120c629a9092903b14ac84541898b2606221e6c1751f9d07fe0e883cc82ef05dc0ff47e182e63dea0a6c5310299069e0ba81a68a8b14ac2a2420182ee0802101c17704050d9e1ad836686d70d6c1b5418b82e6062a211c52d08451ce6297873882a314c40a841498a6205220a7c531029d1cee297873a8e6f14bc39b473f8a5e1cfa213c52d084d10862968420884b14b4212418582e606123e8c7e10fa113d640e84f48f0720743c147f5903a1fd23a7c8530e9d1d864298760901b2164406474d90b21d32413c85910951f9642c87e48f2b21643ca482590b220d23fdc8450ff51dd642287748f5321543d4475790be1d5a3fcc85f0ff1202e434880a8f9721a43e547d38fa620fa408c7d310611fb63e987ec8ee320443b8476390221d8a410c85710411d2642b87489047215c41d476f90ae1dba2aec8250ab92086410855c901f209c2ae480d9046157227ac80f09e9202e40584f48eaf203427a40038eae000a3a7c74f000542fe37a8135217d44c62d681ad82ea06b229ec52b0a79052e298814aa25f136429fc52b0a7d129626f852509491cf6297873ca0fb14cc83e41ab82ee06aa7bfc1811efd3dde14f8f769eab14dc7aa48078a6a201a7a8c1811ea1068e0bd81a2834305ec0d0437d86ba0df21c1c35d07051ad624e86b485cb05fc1724117893e045a0cec17b0339067e0bd819e833705ec0cd454f8a66153a2a6c5330a99152e299854a8a9314cc2a444ad8932) (ReplayFast.packedGroup 6 0x47062fe857ca37f0c9c3a151bd862e0d3a8ddc12502ba095c15d51b98cfe1cda8b3c0b722ce10928dbc20f05d146d605b80eea36702dc0a451b1864646be8358742a2c304d48b051ad863e0d3a8d5c1d51dcd46a63f6879ca34f167c1c051a58fea218a8d1c131029546861cc84d295c702dc571519f8efa3dc43ff916da2da05227b4c39701aa3da286ad0d50d060fb28cec5a306f91f4616387d110c9466e5308540a33316640fd519780e6028a8cac38f085d464e2f786eca32313bc1f6518f90c62984897518d87a2202a8c5c50b082146262d18382a30f417c2095185816e05328c1c3891ec946061c1859f082145fe0ae917d819e034c010517b88ce0f4c89551798bd61bb23d1c8210f4520c63378830a2ef40b429f5175852a1ad28b9c5e50af945c62d38fa0a2df201440c516d897a108a8b5c43d1ec945a632a8427084a12f48b3c4f102912b8680d87ff0de2195439b84bb084d215e2fe8646871700ec0fa403d95c213841c5803d0bd6215a8b2c3630955458e3278736a2c30c543bf515f80560e028aec66f085d200e83a8802a2b701cc05351598bd61b9a8abc389016e200c3f983aaa2ab1fcc1d451538d9a41728a6c4bd0259441e26f86d106e64172573c3390e892b961f68add8ff61e021c5d107071526d62f785e507011d6e01c806087172b9c572838b136a1d6c56e8649015218648a651518676453e3818742a29b02346f1514b8e861d04186864f029e10948a4c8050f19451e3788736a28b16fc1e45143804e008c207514187aa15f27c7c3351f1d44fe14686b4a27b13bc39b513b8bea16042e58621104a20aa89cc2e10a1d44de09d815c90071e2c401884aa26b003c03051298d6e4192889c38f0861399e565872a95c70e24211480d8b9220344154adf804e0dfa506c3d50a1d198603980aa871719841c58439141a2b6e29188d0941b2b6c01e8a0d071610e42f586a70d521b9c2ce85fd0c952b6e5068add0cc20e2c01e8ae508a210fc56d8adf09c601747334869824e21a255dc4e520f928363308521071610e4468c4e50a911b2606684328cc30e2c21c803d15c6198456e844f087a2b6c56f805d0d92233e06681108d930e2c571866115ba113c56d8439007a017488985ed078e10f456f816b20d2032c1ec810d005602aa330d11315c60e2c21c912915b6110c56f851707a6136446788d10a82204c5708abb1ee228342188433098a0e5433086c920cd283605780cb141a44ce08d8131029144ae3378432a25300f4889838b087201742f683c706da2b8288bc71f0a1d445628b85410262204c7b88148a2272b8c88a838a9ccf17bc88b475b95c21494733457f902a14fa1cec4210d221d6c423438b871615fc244847f15ba0e74803864915ca401c8898ae6a247047c0104f7b8de21ce2722c5eb0dd5382e30c86928aff0e2c01e88cf11a22b8455d84e121e6399c36a84f909fa1494255857f00a6016402e80ff020a3e2c15582a9060e0b3c1478081004115fe5708ae31f92205c3f9857f025213647bd457f89b20e2c1ce803d1f92205c5708abb0fe613848798e670daa1494255857f06c617ac243847515b63e2c56f81fb0712011c1d4457f95ba2b948918ae687170e741c583ad89ca15421c5c03d073a39140948d5300ba2b6c02c8ae115c613640df84e121e62b9c28a853f102e1fcc733852515762b7436a84ab06c63e2c1c083a9075a382c2bf859f07163ce4730879d0c3220442e4511f8b460e0288dc0af0712109a88cc4f1084539161ce8e44901f1d5440750f78b320e02872c4df20c9438628e9036a12706bc1314f8f835e0aea0dac1b51f1d423e03b80aaa0ef00b42d381a2a0931bdc3a04f6587a210821cecae1073a2b8c28f8e66873b3d94084839d15c213647e488170fe63dee270803d1cce2aec29286d509560d8c7bd8adb1f160eb42df81fa9f93145c8974f6595c213847e48f649feb0a2415a4fc995c2412489788170fe613641ce84e1007a399c55d84f90daa12ac1b18fc915b60ea41c383891b262b7c07e843087671384832439d95c20ecc1ce4f7b8bde352269dc6eb06c616fc1d343b3808e138401e8e6721e62aec288851f0a4a1b5457184ab225e0d8c40a87f9200634ec2f58487076534ee56e8ae715ca186434bc3e909de1c521cec69715c6136401e839d0bd62b8427088579fea2aea1cec03d15c2011c824912f102a1fe4572885715b634ec29d816b15ba3dec1c3839d07122b7c0658431021a0f3c04183ea9ef700f45709049225e20543fc8ae510ae2b6c40b87f315ba138455d86d51a9216fc1d3836320ba149c7bd8ae69a931384375485789c217bc42b8ae70d9a1baa69dcae12092011c01e8d3b15b6136c6a4504989c2145c7b24d4995c213846a48f659eca2b8a6a4c0471a911fc63f880929a9300f4570853b02d644bc40b87f30a4a138455d86d520ba0d8c6a4501f819242ea6a4cd3b15b641241d385bf0a4a138480f8d4920ba027436a86d1034607ea824c38707122b7c06583d30861407e1bb83791a762b6c27083a70b7e07ec0d18ff58daa1baa69dc36d1a75399e270908f20c938360d782b49b530fc42874d958a4215226a7c65508413526064810c9a7717bc1e34ae98b320df23f8c74f0ed50ece7c581fa807b2b84270803d136a1fc41d984390c9a2b8c22e90e108c2))) (q (q (ReplayFast.packedGroup 6 0x4a7e01b85ad253b09f47c881aca537154c2ac86208ecb1fb43b2529980de080291ac32524694a5e1c4844308454a564ab8953004148d60af923497af035c85d4bc1804603dc93c4bbb97822eec2218bd6a527165c2d886090d8215f25dac45517692ee621f844517712ed6224845b17692f0621e844f17814a462fe8642a2a7138429391528ccf199c1ca842e86ef14941e984670c620ddc205528f877a16640138382a36b11048da4fcf8b2a3f3a946c4d7088614fa936c4d724d94a2e26b8544a04b112432a8ebb0e6e12c425d853f22de108275dc86d10de20145308421095e14fa74dc517204a150273bcdcb1d1a089c7774d7f804e16641de83809ad3180c2d0822d0c8d359e115802901553586081810908193566116927e839f356474d8e77039e35826accd59038607646b44d599afe071475d41d183a2075c0e681e31ab107460e881dd038e359a944d2891de507460e88d5aa5133a9c1108ddaa50f3a8410d8dd4a50b006c00680aaa50716840cf4f6f858a3b5a783c777103d3b8604680f49dbf11942a44ecf8b4a0672760cea11baa08847754e978052066a74ac6091f391b5e29386d71ede41722bfcfeb0afd39c67498dbb044a3aca0e8c1d11ce13a267708e9704463c1a73ece7d1d123b7c10a8e949d13086410e8e889cfb3b3c76082231cf94a0679d925b014549fe2d0819ca4fb1094274853ea4f7144c29f527980e6029293bc6a908521a8293ac02d094d49ce18690e2a4e349c430d8619157949c659b861d158d484e9098814a4df175c33486a6a4db145429f526b89de1082934c13b02d1499e27d84fd05d1499624385ed0795498e1ec8020a4c310d421984d124bf142c0ae525d89be0f2a92dc02b094d014e02980c5021549662ca81f68c0b49240ad81590246181292bc0c1018a008292ac05900a60082907c029241d47fe22c91fea4a713642a052518b9620443ce524f8a12102a926c13b02b1031e1cb80c70861487602e921ca49740b48975249826e047c0ab5247a3520d9a922c2050485490e3b1882ea48320546c1523f8852124291ec023014948ee1e88424a15342a41f65239840a0b8a91bc6550e79448e09191229a9f11441e883891a9d48d60648158a0db48d42a684c720d948d627d923386521d0a918c4e3090a1542906c2f1241948be098877ea4571864915522d811a146c0a1522b8de61c52914c5710c8d05468f88150a44f193c912c3270e8d13d627a8862a44718641e8839ca4431c043a2521f8c3e1c5290ec5ed090e0f1a90dc4c70a99485690a921d24363b1290ec2150442370290dc21b1b95485674692151d01486610a82231da9485e10e8eeea42b085c6da43bf8b4a068a1d8c3bf0762134a909c7f907d9484631a8637014d483e2d082390345483618c820505d147de102823ca39f138c2a647c58f8a1eda7bac1330a3a050a575cd971a8603a46f4481d88c244ba0f4c03d03d22be440e8165136e13947ff90210dda2bbc0548aeb0bd6023402580671a81207657c91cf141e057c8fb8af7103a2bea46cc8390c4120760928321136e145c57c9021056e2bac142881d102620543e58feb2006236457e8f7515a2185c5604f758de204cc870814305961c54042808d0bf216243108f750401236646c88db224a2b02905c1330285473e8e792091581473e57b851711b2236c9058afd21c6440c56891cf1581482e18e8323224a0c241a750b3862e0bbc14490b2a4130bf48d652078d5a204a902c5290c6a102a901c0d71eb9480627385e9078544963a191250e8d40f6240810c83d300f40f4903d21df43bc83d503d82c6283c81e8afd15f641ec35b920115a2458487090030f1148068de82ef158147f614a82890dbd40f646c88db06461d0c37f84e520792bce35b907a83d300f40f48af70cfa2bcc57e91d715a2441450791f7a3d62b02579d0ef15e546e601480a2a36301ec0104af3a14e0d2c37387290b2a1ca437b872b0e8214a442b484d81ae10da30bc32105de42ec14482b504920b8a0f4d1f70cfa00f446d88d915f62bdc507851d1b06057c4098815102e26dc3e5901b1fd6400c3d484610642049415b82bb050a06945798ad102661bcc87081430e2a0b2c35b808d010a184430b861315de46c457e8201035e1ebc52f8797109a09d4024818b0d7207a437091b895e70c7485d8afd015e2b8406b8af2a3630c8409282bb0e8e47f437385b9236147fe30c83eca3fb0494190874720ae1ba427d85090a1a139c205815d23f710a424951f985de439a7d5c6031f5547de098803d11b6236457d8af70a3a438c6c1830d102a3fac8018ac1239e2b4488286f321c2050c38a8afd0d6e020c30886190e861d1c3738aef09f614242d88413236316648d851cf861a236446d91cea3eb3d8c6c151f388e219bc35351f1a292109a8f7c66d0e8947b627c8548a3d70c848f4c2fd069d479e23386a4a3cb0d8428751e3862e4786177834ea3bf19b43a351dd903e1ddc07951db86424766179834ea3af0bcc8de503da39a40f437451d5864e474e33c8746a3a30c5c8e7c2ef05120b8c15a820f0376410415351cd8dd20c8c37687430e8e1b4c8e5c5b120d547260d781b5056a0a4c01051c7837200828e2c7430e8e1ba437687010dfe16c42cb857ca06b04ec81a51c38052068a2f3c1af03e917762ee85e70af9) (ReplayFast.packedGroup 6 0x2aa41198c3f135a30f42c38f390f263e6c616cca3049630b2651c5ad035a00dc606c251184d2aa654a8ccb135e084c60687950f6e2aa2606cf390b1a341a554c2131552303413d4c758cfa14d429b8609049619ec12885a90b6231bc3458c59152632aa637cca91526315a606c67d0a6a14dc6838d0b0d16182433d85b11a052aa663a8d0b049e33e254acccb135e084c29a853918762aa4606823300ee2a546378ca301b200e460c4ca3935e332c61d8aa9042630341198a9518de33ac13d8d2518ea328a675c68319d6307a651cca3048e33e2637c0db18de09f43418c1e9a4b341c629858d15423f0c79c4cfb98a6039c6804c6f81b60414637827c99d714d4299867d0d061a146378493078234aa63ac33f19d52a561198aa904262a54637827d01da3402637c6870d06349254ac213030a1e7441c879b0ec61fac03b8233155231d41cd8c6f152a036c07d827d00a21a0c0198c58952b06143c98f9b0a6a14cc29c84910cfa09f40718c5301b209240188a9498df0f7404f83fd0a6614e40b48c7718de16341b34c75842614d42998539183a0f7404f84930cfa09ec19e816d18ee17d47eb4c1d8a6a14cc2469131091530364d78ccb18762aa441d8213047e06143c9879b1f363e0c3f58763181a33ec2c98c1d18ea49441d08d010802481a928c5350a720d9c1ee920724a2036c07180ed18aa01cc06c8031007e26a4653525184fa01443438001197217ec10052078a6a14cc2459251226319f406d827c98eb011c29a84cd0a66130c1cd83c50792100434f849101b6041c07d80510066312260eccfb0b262aa463a8213240e0d9c95c86872262100404f8c1ca573084c90385350a6609f406d9251183a111c22e8bf10c722f52928c5350a6610042464c1d8a6a14e460e52078a6a14cc29c83dd226209f406d848d240e307665c8c1d0bf606ac1008c5500d64aea903c5350a66115c2208453177d44c629a85330a7219f4343848b197230742fd81ab040231540358cbb81ee4aea63accfb07360da2606c1850056101c2cf8381073632ec928859f0056101c1c08c0d0bf614cc29c87931f06080403580a501b609e413e833d0d0e05ac63a8d7f076e307265dc39b24a230342fd91311f8a0612606ccbb240e3032928c5870d0a16ac9285131873606143cd879d0ec62044898858725671a142d585caa26344c465d9207876e32e434380ed04f944c61cd802b040201ac000805101b60292606cc0d077a32ea55ac16b18d92aa610987b90f2e0612553caa719b6095412c8c9f030e313a553c5fb03560804627800104a62a8e4d48c9e954300dc4d44a9f8eae205254cc037034d2a061898a80952b26a46514a93806e06b253fc79314f33e6c0d34a0780e2061c1008cab0f5e280e2c689fd8f2e3ce24d7c83b193926b62d885350a6e17f434c867a935316bc0d649a58c5a15f24d1c5330a7205ac62e499f806e44c241dc83b045208ac61d498d8a6a14cc4d289a92572112431c89aa90774acc299853910760bec0b5483b987608d466592b3258220ec503818d047226bc4c682350a0614042618a031346027c86381310a2e26b437891031e96267c18682e8934714d428185010a66130c4fe89a32572144c680848d092217a4375829f22060bac4cf4a038a6a269407c8c5293fb13342618103020e03e462c8c550d1a110c21e8a9313fa2a824d7c5350a6e2aa44d78107013e03e453c8aa2931b14d429c8a03131a041c04f80f9140229e621e8c54940f20ec96092b3031a14d4266853309862a944d48103020e027c07c8a9f18aa10ec21f8a99156627f62f483ca90774b0411c818d02f614d428084ff0a6627f4503813514f20c5437a814d0f2221c441d88cb154a1cec32786550c1e2acc2618a7d8dda1ba42e99040907704d418a814d1ee2204c29a883b096229fc2a2846108ba2a9c8108a9494f304d429a85370a662ad4554844b14f2204c7b8811b029129e629b85331f922ad2503c235031a140c2808537140e4b0c5404a07846a063428185010a66281c9618a7c940f036c11a8239031a065c0ca817b0a6a140c28084ff0a66133c503830d05d229e445f844b056e0aec145828d037606e42be80210c1e01cc04c866309223152503c5350a06140450384bf029e3dc44098a7f258629e253fc4b108961512503c535140e29e422592c514fe14543789207225d4b1628084f70d9e1cba503c5030a024b0a4fec235031a140c2808539140e27f4961c28905d5281e29c818d0a66281c29a8a03089614e42998a070266145c861d0c3225d4b069608071046a08e4959821325860cf496380db25894b1e95985330a7205a2962d2a10bf2341a961c5330a7205aa960c23519694afe5458a87087a2a1295ec8110f4d4aee01c80d8a57314d429989a9134a10f44d152b79a5a095465552b580e24a869508278a56730ac11a8c6c99db17ec66b82130a6a14cc29c92a300de036c06f80e9040205b46248c090f5e00e43cb80d9000e061462e818d00bd335e10986831a6208ec1188237188e330c64e85fb00de06147e28200992f325c6768cc703ae322264bcc9719ae076c6424c9783a6078464b52b1a46a017a957c4e700c94ab610a8f38a55716ac95452a380de4a8a954c58724a3494479c52a79f160e0401381faa54b0ee47c552a38bf609f4950c7c50401)) (q (ReplayFast.packedGroup 6 0x345c11b8c9c87c708dc29c82fb0062084c299879b183e13fc129824704aa0ab464b898d0aae32246258c811932077c03881ab18161ec43b68aa907ba35fc62e8c9302da0f8c55245578062084c0e98ce318a233c42ab8cb2931b084c6428cc5131a313c66d855783561ebc3cb87c30316155c20a4c1f846e00c41098ab504a6091c12a82ad1842309c6258c99190e307c6404c278b22074c612c18b1966314467887931f0606aa610cc851962313c66d8591183b06ac7e2818a956b1eac6638c850386327a3d5c7ab18fe074c65047ab83920704644479b810608dc01884c30c2209041238eff09ff133c15c829d156a337211bc2fb0426140c27f84cf09ee130c0bd8195045208dc14d82a1046a0ae43cd811720ca09540dc808100420d7420987ab19b230c46108cd28f5713dc2619065183a310465f8d2f1a66347c341858b0f55307627b84ff0826140c04084cf022e307465e8c2f196e30861f39294983b308460e8c33187e307c6134c2199ce34b462c8c1f8d5606ac3988414983b01bc2fc82010f5e1ec43e1876d183a0f9c5544c1d99ca30363558414981317e41004ab599e6072465646218bea1882552c109192900c60188d10954716543754a9587ba122a503c1af03e526be0d981f4934714cc29c8ab480d70c545484031899e00c4035829b056e1e6e2678253057117ce13d87b9085a3e12018c06b0062020c28184ff02f606540c68229053602042678503022e17cc29984cf11961e6a2f9c4cf0a06045c29c85f3112e1e6e01081b9057117ce26790e3061a0ada0c3c51d0de6409a035c06b05f6268a035c06b0062060c17d80830482281c0c385f280d70bec0358a068b5300d44d4406b80d6084c01881850b5203a43ca87b70f263e6c1098aa504f901ae1098031030a1e543db87931f36060c17d80830a6a14e454a8611135e0904604879b00d62a9413e80db25762a8a552c61119ae2a92604cc0d0a6614e406d816d181130363ca87b70f263e6c109827d19ae31d4610479b8062020c0c18a950c220bec1098241135e081c3cd4aa38a6614e45514aa98a6614e40498aa381b6037c0b68c488f3706143cd876d0a6a14cc29c8aa30126036c06f816d25763122551c1850f2a1edc27b84c307ba0f941f38aa31a3235fc0138d230d162aa41cd837f180b0e042d1906495534aac9548d270b5a092c6534aa387ce0f7460e839b07820ee468d868b25564aa468e85ad049632924d7c03105f6084c0c2879b0eda2a5455487931f3614d42668533099e130c6088cb1154626bc1ee83e507ce335466883b9091a042463149af8a6614e44d78092954700040368c4f04a209245518cda9553084c553c1850f263e0c2fc9298952b16a417d8a078a6614e40b58c62935f036c0b68c62931b33641188cb08b53084c018818503060bec04185330a72061c2f982410b52036c0b68c768b531e543db87931f36084c2d48d2d18ea09f22d4c2130b5117ce1188cc28b53335c13e4187842600c40c287950f6e1e6c3b687931f06060c18082fb010614cc29c81fd00de090467682010be6061c06d816d18f9061e29a853704fa024c33e83dd0c86157c33d8d348063084c4d785a90062311c11d822f030a1e4c7cd8f83152a281c4c68c1f197a344c6518c59030e06ac95b4a0799622a9c667498d842608ec0c287950f6e1e7441c87931f0608bc66185f9040201c44c68cd7140e345a4c6c06b0b1a09f431080db07ba02940028023131a301254aca95198606143c98f831552328c6124aa998b6061c29a8537107606ac2f985550bf23ce46968cab0f2a16e43db867b19de19f47ca4a95982233646588ca30b1a17e46278f391f8a20ea4c6c5350a7201ac06c818501b61e543db827c907701c41004031806204a46634031935e084c0c287950f6e1e4c7cd85a905f620ec623823b131a345c018827d19ae281e69a8cc31a62096412a85f9140e316a018c5350a6614e406d80e302da3124039825904a6036463c8c5f006226a24c6c1850f2a1edc3c98f9b131a09e419f8cf6931b14d4299853901b6038c0b68c4900e60364018803f034e317a41dc2130a6614e41178231107630fc66b827d01b605b4615483b98ea09f40718c0c8b5326bc41d821319962a5455481850f261e547cd87b70b5226341228c3f135a30b461e498d907626bc6658a951552084c0c287931f361e543db85a904662632626c035035926364c6827d154b31d469a498d81c6314c1288d0a8b53011c0b98213047e08f462a8d0b135a07dc4c685a901c6315c0ff8c4c8b5317f44d685350a6e14cc13e867d0cf616a463781ff0d1e329c2008c5f020e12424c6c9ad008e084c29a84cd0a66130c65c827d0cfa263404f80f901f60f2c6398bb517722a924c6c98d195132e606d80ed19521a6c6804ca98a7214d403980d9006217f429b85330cf616a40d68ca7080248fa62acc5504ae342a62acd0b0a6a14dc2fe85b90cf619f434d827d01c603b462a4c1981c609e2554ca95199626bc41d8aa9047e08f41098c191a15328e29a85391975306660c89ad1a05306660c85871e721e543db85350a72328c65c8ca9197701cc65d4cb98a6a14cc200869b020a1242654c5871e721e543db8cfb04fa1a3c65c8c55030e329a651c5fd0a6a14dc12b85b90cf619f434d8cfb04f92aa654a89af0426) (q (ReplayFast.packedGroup 6 0xbd49354cf184ee0d1241ac83519e233b44d54c5f826a317a965c26b06894b260458142a58f0cac1ba523984da0d22829c61b0e210dd617a9238805f0dd47f7925b24ea00ba0a5d053029533ae30c851d011a11640a187810f0a1fec4328ceaa30710ec8c152c5a08a1d02961c1af066e0aea960c0b9101d152e232854aa2ab455440b52bb8a2a150295cc26d187d1cc620a873104014ade19e83051cb14ab61ef8142a52f4a5c5a846978a321a5a955d0b502854aa64218860a54719bc350529f9c7e355c0ea8e10a33f02dc1e8919f02854a761028240a5330c3c19b8e4aa52f0c4c943c32b1cb54a0e139834895cb0234572922ca4d708149335263861e2c4a211c3d1084549461959092a44302dc1e89220a49b08ac7654f55865e3d521bec59f06f9487e28c921e8db31b64363857ca47f09b466c522b8c3a36aa914c4e308d61522910c14f2292108a306c60d07b5486e7b3850e98a70a2462951c78c9e3d52211c44108450fbe8e383ee95c7114c1e88ae2a42f06bc672520789ba496c7e651df866e477a902c679212533be29883d1016e11046778149096a1d5c3c45201809635028e3c3630d6e31fa8ccc3370e8d464610a8ea6a30b1bc43798b649a5714646954cdd835e33728b9c265069145c60fe823ca2630f443ff880b096a3d923e8c7d1206d31d62bb857306c231d288fc02d22e10dfe1bf837d1f16009c8cc511380ce355a7e6c4dd1f9a447c62750f78ac648a2865c603042142fe0bd817f047941b60c68244a06b0edc87b502d83720af2813c2691e053fee558827513e53f5e26382b69f8b1abc3844e47816e108a6aace47025235527e1c1af1f2b0ad415d812105313e1608d91b28987130c2874f59835e096a780c59d0b3e12b277fc04702213b7e21e927a9db716840d14ecb80ee029a705c611048506de0db81f89acf16940d04d358d6e0a141534d33840a0982364c4750cde1b22698c20504b934be03d8262997f3d8481b446d88da32fa696c323069d34ae379921e9a4f0654122438b8c4e15f20fdc1fb031a0e2c0304d25863e0d32117c263045e0982691c18d0bcd347e19191de9a3b187c04783ec998f11b46634d1b887a2e7268cc149015e10da68bc38f0185342e94892210c85341e0dd906a9a0730ec39c4d018a26494a67dc5a50e5d33e62638c4a99e7046c85f4cf1906a09ac52f4cef87a202dc0a49149084533b6139826d14bd33ae38a84eb89d64642673c6190e2133961958ff499c706bc434820704b533760c681f299b70d7c24d84d299b318743494cd7812a026c0104045818a06e40224cd599aa088c10a8eda99ab3c0410e8eca99a706040be82b88727127414c82b8808b0e4c0224cd186260c445094ccb8b323e823a9c0390046018a2aec7530ab9331e3379194900f034440348b7916e22e40104cc5866249320acc15902b613f490d4cc388de444a65fc66f1eb132f6271846b0a9532ee092833502b532e6239854b098a131c218850b02a932de0e6929e996b146491541bd82fa06f2658c21725312eee5da8bba977311245dc4cad85f60d3a655c1d5255932a610a9216994f04c47fd4ca585fa3212651c5211dbd328603b8d66993f04948654189865a40d20b9c1730311313e26e8c4e9933058c8364c97850a0b2c0fe82430536090264ac65524d61cea637c6f106263d2a3e7c2c70f9e1f343c7886b18dd324e21a8433072e498a646c13b0a721bf4294850e99130f4494b4c878dea4092642c6cf0e51320626c896698ff137428f905c91af235c471865511b931f617d835698f30c341aa4c7789ca14842a64c758e12143a0e8c0470215073e0e881ce98e74a1c7694c6f826a319e18a873918c712fc0a54c618bd607e216dc2db0a1d317e18a918498bb119c62c4c5b86ba454c47c494f8872315c62c8943929e10f42278942929f253c221894098b30d741b0920498af0d741af920098ab049415d41fb831a07ea629c2f507b3063415240c381860f642184c5188b2382a627c51f094d312e0d7832b0575312617a8205032e08f2623c5db22e5310627291c48e3309bc61f47118e2213ac38c4c3f8c361a4a61ed12f205a053261dc4eb09e640c2619c383081530566658c15196930c618c87ac985f46b44d143858056167c1c24c2d8cd2198c2be4c2b835e0ae2613c18102fe0baa612c037253907fe0ba81fe984300ec02f4c1f820a028a60ec17f042215cc0104c15842a3232608c00b0155302e6838ccb0446323255ac02925052aa662e8c63042a3182552c59b0052067a4c6cc9d1986085467047e1849a0baa3d5cc3b191a0884665479b826a1dfa3b6c59b03e21646012819e8aaf15a432344ff842e4a8a1f1c3d10de24092018c3e3006246b227bc4f709fe32140ec8c1089ff077c0e98c0a89ef331c64481d51829133e1e0806287c700c44d141bd8ada06f4010423b807600e412f422f840e471a018c537099e13dc26182fb05ea00c4186822f056e0a74832823b046e2ea211dc539147108de18a8b5e845f14cc29c816b18c60cfc63340319a2e00c4109823707c613fc6428c31047608bc66c8cb10b1a2ad41298255189e307466d44ff9a2e0f8c01882130aae074c2c884ff04a6091c12a8cb3186e3144678823b035633bc3d787970fc1164601881d3046e084c3d5859104a6091c12a8c248aaf) (ReplayFast.packedGroup 6 0x84c323483d86d220f435e539f86d220f435c539d9c960b1470f539b8c72103a9ccc00f000e018a9cbc22d0ed903860708da29bdf38fc6f780df1b594e5634186208f4f1e9c3d981ad000208029c9c1250e8a4e46286815ca4c30cec33c80d724c14e3e242938d89c61522852c4db2149444e06d804b2225055609b8154a717035c0b88cba9003186428e86f11a9e41cc400516d8ffe3dc4098916c997311cc65c46bb8d561aea9c4c1c503aa3ae29c3cd8d07463c629c2c01b001a029a423c319108d4e0e32a937097c7146c28e8be2a42714649094c3d826230f2909c3d1087a1864909912e81e33c1c0785381804a06862cd81a0a6ff0c941aa51178e4a445a2bfc519011a15fc7ba537d80660374028537b8b0a07fc3d0c3670fca1e8273bc44b223136d673b8db4a6f312cc25e83aaa6ef01342298d929a5f34bc108402f89be00ba9bac60b04214dce40987cb21120b1a356c6f1062604c40a58345097e1ab29b8c7ff203610929b7c3130de21cec9b6cf490efd4d3e28e900325d240da8e2c85b25d24382787c32309c24712758cefd1e1e074c7585331a1ae1b7a988c06d0125468601d81eb00c939de8d08e77044237628d0c2270446372a6dacea51b6a39da642c5bb2341211e178834c89d30c0464244219082211c3ff8a61225e151427484af08414c2e2968513231944f622e930a884b109c21284bb227913fe6c1881f0fbe20547f5881320361f2c28b84d90dea0c44099873b05923a6c1a28143057e13fa65cc0cb1972058427c84fd086213440aa527d8cde4c9290dc44b2622204c90d9330829b112c9a7927d1026053286ac3d1088202dc28d808d0262052440487890f1a1fe43ba90d4a6d70e8c1b353698262052a9b3c48907594d9613b881b10394d8e28b8540a6130c4c9844d198232134468c53619eba118c12b825905754d7e83592c4a69b178c2ec906aa613406c7b8934c96df2dbc18a830f17412dbe5ae831316dd05360a7814d09664c22988c7ff1ee24c4293ec78d24fa20142578426a66344bc2a284e92661446628a912e9c8f44644098e46a6bb2054801935b8a2a4c6a42cc6d109c2216265cc161197147be19391ee8ea703dc3a951c986564722940c499250131be28a8c6ea52705fc9494f5f88763d7a56ecadd08194d6635383fb0d411cfe25d873ea6af0f543074cbf8a2a32fc95d5355853e1ac436f51638b8a03cc1d580af070e12ec8b18436a6a7145498e534b898a1bb2633c13520363dc437a8c66a2930c4c32a873c9c8f02dc225934b0a8a13b427484af029a452472347e18fc20b9a998c4b31011486e276912e901302dc4048424a2cf4cc4897514b816e112c9a5912f061a204c3a28f710ffe193c8b341518e860c3405b844b243612cc257914b09e205429a8c5df0dd53fe61898ff8a69f112c88c534d829a053c27984b8a697112c897911910254d262ec839107854d1e22492b88d5b1ab43ea473d9ee2406c39d873d09e6318a6dac2251b694d16070912ea68719545434a97934e012c54b53418b3a1b7a99fc6f10e294cf601283bea5fb19e49924fb38bd63eca040c20d01011de63bc90751ee2205c99e4b8197024bf45c34b8188b62e023c7ca610f1e4cf692984ed0efd33e62f58cf90dd54cee2709066a67317a41e3532ba5764caa88cc7ff1ee202dc0a7814d097a446299bc11b029d4cce2d0818d0c8d345e2378d168bc31784999533580524932999c5d50af94cc622489eaa65f0f5c040532d8822104c1b78492a3cb126c8f2532b8a8a27c42308bfca65314547f053278c6a11e42055325819a4c8e234932187a610ca98fc6f30a2a4aec98ecf610e294c6e37993198c361c5298bd21715390dde24c853507a6119c3338376a16f14d485b437986f2129a8b4c0b722d13ee612d826103763ee21f9c3f30a1d4c3e0dd8262a2cf4c3c8b353158fca20aa989c63f0489459e2259166a62302dc9884cd984de3362988d167261f12f4213418f831e07ca986c63f0825118e1e9846323294c2e02580f2a4371d043a1864f061a49f40a684ed09e214fc8b7842486ef0ddc90d509b8afa3d9c84d530989da14fa8b6c3d1016e45b2983c0b7029249f63c68f71100a204c93e528d871e20c28aac44322aa4a3297ec45b25f9413e421904e970311245c0476b8ed6024a1cac39509a54c1622a8d1aa60716fc3485301a58e00f279dcf3b01554bfe22d845516fd4bf62218b9ca2031bdc88052fb9c22070470b52f984da0d127c8c2271c71069e7c881a6a5ef1f4c3d34a81861e2a02602cc05094d4bd61c4928b10261ffc8b54d33865634ca979d19b0fb94bc689f863b0e5d4bbe3eb8348a5db081412d52eb830205f415e52c785124b1a974c6b7210d1b163629174a5cf065411e502d839616a2093c1272059011602a8127008942e636d90b89063033441852e58c720912971c59f0b3a4172970c05d19b92026404879102912b762cf864489d74b7c5808add09d54b7e28e861f16024b7685a8714a5b74b0c66e805919c54b668fa8f74a5af15a432252d5a5aa116c2218beaa5ab2f1c2248bbc85cb180c17250318a2a40c286fd0df05914b4e24081128abb157420a5181a3021032410c82110912c0628d92d2956f33b455b826516014b4e0488142a5a30a1416340c388d2030a967c1350f9d4b36240840ea4d7))))) (q (q (q (ReplayFast.packedGroup 6 0x430a212c79110e21e3440280b70caa10928cac4e308d647b48ca44b990d61e2437a84b920014dce0999372a7c70c4474d519389ce464a8d4d1a902e54f8601684aca7bf327c2868ae6a7bb032465d50518626319c82853db8712111c2134d1d87a234729ecc6f9227d4916102924501f20982078c517011609ac07842f98a52190417c53d782be33129eac1651ed54f4e28f84dd27a31b54832500da01a1c521f7c7810f0a1fec43287150e2213bc1f753cf960213cc90f513985be44e28fbc18d23ed437629190dca36b023428f84dd1f9a481c69e516d811a45b43b991b4810b02143a487e306d54f3636a933a869b0bec1a653cb80c2364a9e4c02300c2003c05253c78a421194206527b8bde49ea569c16315a54f16293850ea78342d47f453bd82620c4c0a1877d1ee2406c8d184bf1ef54eee9558fe0a1f7099c87d536b888638d2078c0f1225d467e098808d0882467a99ec6b7265133160648cc4a65704d498cc30f20614bce28584fd08f60dc404e840ca5af04c43bf830d069d49ee27383caa4c306040be82b4a44316149b543cd9f363e0c7b98559079948661da85f08b6f16dc0d6519b8626046c91051718b2a190a8b3c33b01ae1d14284850d086e13440ae50a9a42a08f401e5081a1e607a203ecf790c0601f4108506f8d9e45627b2c6b71fb93a9624884a509253a3617e8e589d0306040bf82ec9cf7127414c4835906a00f473d8a8d04de268273dc26704d2277a6cecda301ba3532621cc431c0d32a610f8e7a988b157c96b4c439c32086c6d149f382fa05fc12f49f1860e38c24f7c31302621bc480484bf1fcd27b60468d9c93d713841c1479f8f3e17c24edc9db243232a476249db9d1a3a9410c8e8093a715f47b386c3138f0a4435a45cd86d24c542e647fd8a3a023499f88630f061ff485449b78ffe406c7b284bb0e6d265630f861915f1152e290854a911b147498c40d3938e034c4ed91e3132a034c4ed89c718fa22324cac9b713e627bc4f689c713a6034c4ed8163132a0c543cd8789200641ec83f86b721c227c24f4c08322e126de06989db138e2234447c2fb1a5922364db89ef13da271c4e984e5026641fc4f886f30a3a22342a685510a4227a40548d2b0c3e024442d8c451886378c405864907a227aa446c88d111e034c4ed89c713de27b483f89f113a6058c4ca906f061a0c5462089f2a0ff1394863506f8a3a1bcc099879b0f123fac3e690031eea3d6e164821f0e2927be4f78f5b13e6034c19389da93df034c4ed8f5b13e644b44f889d30a2a41bc4f789c71b062054801931b195a26da837cf5b13e6034c68f89da9eb7274c37a80d313b644144ca81250642145c6c18813102a1f2c7f590031eb627c47ba871513a604cc15b86110106271c4e98285192e4f041654f5b81a6276c90489c69e8f3d8493d47cf8dea04d418a87ce93d711c44f54e4b8de63d1a3e3c13b1eb5034e069906f13de1f1c88589f28f8f1f1c4e345e7835e179c99e81f889d318dc27447c7a2ce204c3e587c713a60c4437a8c6702662654163812520fd1f1e06987c7067a062417b832b132a05b41898e4aa0df459c4098f7101a641bc4f986f7214e433482b830d13a61e6c4ca506f8f8e27b419e906f02e2438c4ca900f024a42044e9506fa0de1f1c4f68311277a274a840d16710261bd46338133210226528b3d06f0f8e494c4f6506f8f8e145c4f64c6fa5e60d124d3c4b12335208641086b881a71f1c06989f313e227b44d3899513cb04c463749a781a627cc3e389ed024a4eec19e84ff02e241ba231c6b71fd1034e8ef89ef0f8e27b44f88515134e274c379833724c226dc2318815200632d44f489e5132a271c447888d024a0cdc06982b7057619c433a828d051606e412593b10af927964098f71026a0c3c800811926e5034e19b8745024a4e4c15b82bb01a60a2c0dd8249276241aa231d12f0a7a459c22a89e50cf2118c4f452618f8e27b428a935b10c6219453087df24c24be41878994934f477c4f787c713da1364995881f0fbe4f144db826d06920afc4d353c5a58e271a9e0c21f136d1f4628691088f8f1f443e389f1067a059c8034c0da1c20a1435b82a88f8f4f044f9888f111a4efa3acc6f3061e04d4653851d0f9e319c60686ab10b61f1c99f87590b121ae29e1c18d188e07d29e0c7d1132a2bcc65350898bb61bb2837d06f13a52836506857c9eb70cc47ad47d18fa2274c092832d2026271a3e8c7d113e2139486389c68fa34f044f98311024a139437486b7066a147409990890fa14f06447888d067231029dfc337188149868979167087249823e8c6f30fa14eee33e89ed13e2145437893bb13a60c4488189950a86049480d81330e7212c419a937326554eee4f689f10a2a4eec9dec313132a42ec5eb80af13d6459c32a844926e2204a9ddc6f10a863dc480d873b097219548d189eb17ae26524d3c9c7242e269a17cc6fd05f21cb23d8c7550f614ee67f58b00a76f18c42be515589ae0e248aa4fcd8a3e3fbc7e653b58da64ece2ca86e6a763065c31f8241275f02640508020a75b04940ab53ab887a49ec985881282af055c825815ca07340e472553a984f61ee42168aa0a74f0c641084f019e0212b4832840709be457a41ec58f10792a5e54b804f009227929d2c599070520ee2fc883aa7470f841d08366a743) (ReplayFast.packedGroup 6 0x17ec37082170e6150161ae9404a8074fd445bc35d001a007c00d8015280e22da9fad3f50de614e49fd812527d64fdc26a896712fa4aec188833526e532066409403281222e49fad3f5102a360c459940ba7fa22c29fac35d200643849fa88b0a8130d74a03d1531161500e1ae830f2806316c8719405930a454c4b34c5b89ca4ff44ba90c718b5500e82c878920064ffc83d94018d6e43829ffc135061e40c482c878920060d74870896727eb1adc7c34c81990223c288dc4931b2532069fd93f5190243ac4ba4c8192ce320495d8813024a4fac82b83390ffe139c2868747128a0574327844322354a0e15f9282a7fb0d7462753fb89ca4faa9fcc683267d4fde2708cdaa7eb13849f55273a4e6429a9f9c4e120e141b618790e298b311f462c495f85f641b2478c8f112bd4fbe29984e519b54fb61909090a70307c49c053dd8dbe434a87ac15f27b923c627090f511e14fae29c812519b54fa6282850109a51dee26b877a9b87370c110821b1d8d370e6e682151b852fd64fb8a5d016e2fd29f0c30f16f53d8e08d8f62a7b30bcc1788648a773041c054539fa77220521c5c63307154d562918548a3e31f4c3d951cb89ca1b92877c5a526a942f6126834e9b9317e46584dbf85f60a9a69bc0df1a6d36ce6e48db3042a36fa800ca6122313d3640a8feb1ee9384e95d84b11ef52c165308d8295f700940324af58caa26da56bc80523052b1e87790e6956f3d347f7805e9423035c8bd49bb8d8e4f62470c50b0815237e46f88e115f62844871830d13762adc56b851722062c1419e8f0f1c252ade4dd88e111be42f456349bb95f62844871811b1b06204c7b8803d21e240048f88b0515ae193c33c91cb15ea2adc90d89ba95f72bec56b9017158d2bee092853905862b1c9cf830715f6126436a84e109564f3415584d30dd60ebc7c5539f86420cf45638355262b3f7c0f452bd8646386c3a151f1861e0c4c56b8f5516093d167a28f3ea17b0c6419e828905de0d4417182b503d2083c0dd90bca3cb15042599000a1cf2b1c7ef8afa998b13948bc414f889a053a55bd0e7158e3314582831d1eaa00f43369217156e38ba662ccc514220c4c1a8803ca1cf407c5638a110a7647945828313007a07a417786d521cd479618e816aa3970afc52f9217158d45b6220916ca33710fc30c86f1267e19544db885a89eb13d465a51358c3211643fe414f823602dc1898425029d3f8e7f1873aa1fb09dc71f502b89fa40aa1a8c2ef06a143de08d90d4a06b05849b34f8f824a3e3a808c3890caa02dc8f891b29f8f0e248cd4fb786721d1a401c0b7088e0e2408d880321493dce93a83be9ec7136c02591569e8b3d8c9164e3d9e8a0bb23d8c7b1040138ee18c83549c6f0c7c1aa4e338ba61bb2716d01104c138a610782ec9c4b1be47db90f69c47057c1aa4e2189c21bb270dc4e7269a1bb270cc47b082138563a391cb0e85384e0f48354808301040ae43778a4a0dda6f3c2f306a1352e00d801f0282479241ec163201d20be28d919e8fd7402c87e83f4850f165434c864483374c540cd8219050e381a3f4c3fd20691f060158fc68d5716648af4287850e066c10c8e33107a066c10f82190426169c0168f7d03464fb414d8da31c5e38f471687eb1c6a1aac71b81f10fd11aae3558589037e1a240948d4d03d638542d685c9082a1f0441547eb87fa4a943f4c1291a991af62d685cb257a3dca143c287033608640948e2e850f0a1c0cd82190d7a3534109876d1c6d1af698a819b0432381a2e3c8230cb90a8689a80a2850f066c10c93151c0e171c1cf83a3107a162c0cd821f043218441438e3b1c7a368c6a68e351f3e04140df81eb27de38541ee85ad1f4e1fa43f587bf105e1af430d85c8850f20f40cd8219054238f441e829b0b8e0e7c1d1858b0336087c10c86111b46353471a8e2d020a0a1c9f783dd06d5171e41e819b043e086498a82131c0e368c01493ed0b8e38f241ec19b043238c22e3c58b06d220f49cf87eb0c36156c41785c68337066c6a581291c39066e98a8e050c22084c012876d1c4a16049f58e1927d21a2c70f819b037e07ac70985ad0b9220a47cd8a931bce03dc8cb419b842600949f68e2927d64fa43b68e251efa066c710829b1c361aac143939f1f4e0e7c1ee8e23020a4fba98ac223043a38622dbc5ad006e16da71dc2130b4a470c9f593e89b4316b42db48278ae21b7a2c1c5831b4208546cf45838442085c70244a1a7e236b425082171c5512869f893ef042638646d1821b1c62381c2d084a10e4a1924325867d0bfa38ec98a8e3d27c23e2c7be802d073617b40df8edb1c6e0a6c2c185ab1c5a172c355882b104e1ae29f0c2131c62086c70387250c924c547c393f4a62b19f41508ecf27da06fc01680250bd638cc6a68e370b0a0e8c1b48fa1a62a173a250cda30436381c2d08e3104263e8439084a121cb15c43254fa1842616849f08edb053638b49f98fa121ca3e2a9f9ce3d1c6612b49f953e1a7c24fd604580d289430a849f686df2662128493a53f3850e034c0478fa6a7e3084c05453ef84264fac05493e8a7db0a841df53eba7d6089410f8e18a7d7389c10b8e38a7d3368c6d582191b4132160dc8c84a7cf05849ee53798fb21fcc83a9379214945f68be883ea7cb0584807534fa69e1f5a39ec3130e79430e28b81330116)) (q (ReplayFast.packedGroup 6 0x148423e840b081a18e405141518672415c092939081e71cc439f84a710e6232c42e8151127a145407988f1089644bc4098f7125863e3c08c88a5026a46ca079c8f1089644bc40f877701b6003400a805f118601246c991df1276124c13a84e701e64fac05b88a490bb21742538cdb10e6232c39f92c301b6003400a806111e2112c4a4898090bb336c439856d0aca131c376885d19dd252602580491189217639f84a702a2232c66d84c70dda434c35b80db001a005403088f1089617ac24989491b263d0474788150de6145442e4cef9a3e17c24a4c0db092642544a44cdb90e64894439853709ce336c25380db20420d7c1ae8015001a464c02f83c90b7e23c4465864f0232112c9f58cef116a225c13a84210d2933be26c844b026a4c1a465c873094e1cfc39888f1126e232c643c32924661d1c28691ba9303347c88d494784ae0572465d2271166046c09a80b702921e34421880527b6251c273902123261bb44c088cb0b7e1134817415190e61cfc3988151225a24da0a8c873094e1cc447890490c9e1bdc896815121d62292639c321069d21ce4788731094e23246a3844b09b215144098c6710e6353c6778c8701b60b0c8618e4d0a72409c36782fd18e6434c1558e830dce0c840f682baa04f4fac27089749c9b22e4454889911b71904652487399de321c47884a71a8e112c6a7873f11921bd406d835d06b2006c00a85152206236c06c816910e604cc89790c3102a22647f5900305f6050c87087151bd639342c480b5010936fe35b8dbe91b7351c47884a7089614e44648d4f19de0c8409293f7056e1454897881520063fac40987cb0dea04cc86181430e2a020c3088c9711b5321e6a388f1094e232428983d1190e112c81384d90afe501a813c4a701b623c46a383dd0e7e232437a9021091a13642258d2902664eaa747c04b129531ce1ae800d0ae6006c2b29153194a1b3c17e84e92422456437383570422067c34f8c7303d1388e47885730ada19f432a867b09223cda6a3c8c91a8e1cfc9f584e112cd351e39f84a701b623c4006801b002a036445980b718be109c4c0902100c2351c4a34427816e1bd42134d4f8e621cfc6a788c8884f11342134d4f95a623f400f82c30aee0a6488188eb27da227238bc1351f09129e38b84a7119324341ae93f312f9129e67784a7058615dc00f88c90532388a464ccef1a9e129c1918355225a1cc416185730036159468f834f05f608440f4864511923d6496181af01fa434c15a829f03e523264ba896d1192186c8134e8389360d7c2b6856521a61e7c3734e238aee1594191912d27ba0ada253c35d09c2129c27d91be9b8725b49fa89449a9f22046a5cfdf01a533be398835d129f24cc270907111d51c5e3988717129e229429c812527ee24ca4c2c8131dbd253e39887170e7e253c49b47178e2e261264cc261195a08424c2c985063e388c44e8fdf1161261643c81250a724fdc06947178e2e38da4a7c315026a1364818877f1ee21e44409887111e21d642a2894f280d1c5e18f81450e7e05a456991611ee2204c3c490030f9a3fac18a81350dea1ccc1ae835f0ada15941a782c9058e07f414282b7056a131c86981af0dda1adc64c826101fa04041e285f10d4a18443908717130a253c8974c99835e2b4c00685730ada005433d82570d3a4084032905f021931d66e18e8f1d06085c6db4c29a2ee468a569c5170a3a5012404c35d128a454c4a5473f89ca1cc4478800d00361cfc40493fd18ea22c464c816315a604cca068f6b09fa30a491a80d298eb1cc439f880927fa22c44ab816318ed202627293eb11491cfe39888f106ba1cfc40491531266401c291835d22a604d40a28533058605946a586ef01a6146c445480999de353c9fe83d10a6631d408d93fd026a13948df84fb244a152432784391012034a63ac01b003e05141618141026a126ca068c750a22222c0694d4fa7fa05949ea9367246213ec8df897d22c21e34402896d1a9e2512677d3fd1265316635b90369117046c677473f828a1cc416188f1001a006c00a873f1116036c05b80d918b24a547a9806128214a569ff852109ca14cc2b985770936007c00d856d0aca3d4c0a093fd18ea0c8c83d86ed0dbe17c465681af0422096a62cc00d003e006c00a93fd2529222e006801f0036005462c888b20164a5262cc4e50a423164a07888698b314847b5816527fa034a39fc73106ba454c8038adb0e7e222c23f80d2911724a40b2888a8e7f0d748a988f1001a007c00d8015252a1c2c62c940715b610e429185330e7d50464928d478096351a39fc135023646cc05b870b028a0b0c6a586ef0dee1ce4213c79110e21e344028655062a1cfc213540f88fe15227c6c6f30a3a3dd438a806f01263e346044c2981b614b41ee83d10a3648b404680a50efa30a4405540d8dea1bcc4c5530b86221d6262bc43d2616204c88c494f91e2110c21c894f18ae252aa03c35d12da454c4c454038906315a640c52309ca43fa398cc810e614ffe2728ffea7eb121c62b4c5b8712110c3bd812d0752161415f880c8eb31bd432a873a8e631cc418790e30eb2316ca024759a7fe1d649fe897c8e63500c9fa81330e721bd49fd94051b06145c40a8feb0e62050a39cc35d12fa454c4c54731903e1f7c409901b0f9604cc18882c705921cec39c834500de) (ReplayFast.packedGroup 6 0x107e79984211cd61a440849144883b23c432a83e38a7623c421e835d06be10847378f311e6e0424083848b1bca139c1f3930307910d9645488b501e622844788ff711760f8c45b41db829a225407988f127ea250c336873d03b622a445088a71eaa135c45d8edf102620543ff9003191202bc19592511a66225c44c8365114a475c20e436584ca0d9220ec8b90de2487a1b2cef70e6a487c45b41db91e203cc44a814d27ea250c336873d0ef6076c4044347808e45520edcf5527ea19f426c811b03b60d1c20e854510260d94984441d92ba253476f838910263dc43ff884b06cb02bc928434782360d1c4ae894d119a144c02782bf1e790d1e08d84d906b2196432b831318761514422878f0ef2204c40a881710de4c247fc87f90fe6340c05780bb0172107c20e84ed0dc20d1c46388c510ea20344078365074d0d1e15f812d068e013c1328d3311a5076e08d84d9001a159400a892512520e242898edf1026205c7b887ff0fe6212c05792511a66230c032819f009e43e479e81e103b6356a404d3f51226244448784d71dbe204c40b901b0fe641d48ef89230cb2195c18984d710ee19f41ac811b1a061b8462d8047009e3ecc45f477ba7ea1dec40489108ef7135c3bd89131dbe204c7b887ff191202bc08d85730036468c473830d19311dee26b88e31dbe204c40b87ff0fe6322405785730aca0c648f08261040a46f4179864b0d4216fc2f5877b009e22f239ed3f510f23d54476873d11be4bd447148dfa7ea202239ec8df1282253449285130e7a44ba46fd2f518a2237c49448eda7ea23b2336d3f5128603cc478864f10f219b4476c8a925ea229a336d3f50cda2504327894301e6314446f892911c70c648f088ee91bf4a2c39ec73d102519b632793f5128623c497a866d10130c648f088ec8cdb193c97a93f5101224944f2866d129921e648989110e6f135c8c187ff1309053644a80f311e2006c00a887911be03644a489811312238c327814d243622820a6c64f11e2112c39b914f061a053445488b9247645bc73b47378c9e23c4225921b115222e445d86f10e6d238e47188b912b6144c8cf48e395c6314428a844b223220543fc88e298a3244c7fb895c91c7347447191df1245238e7fb8d3311c52b8e28a8989089631447239119061a204c40a87ff0ff233645718d9b04c20814810891099b333644894d9b95c6347481088d299b3112c72383130a7646ec4944c518ae6159445488a11a664e1444c864b0c3e023c6cd4989889602dc45488a111723fdc28988bb0de21cdc3278d33113234743fd8861243d1cde28983d11d7626dc39b8813096214fa4c0c949002a006c06c88790a7603cc478835d06be260424684e70bd20f24023870b116e0d748a9916d12ad26061ae91530896502405b8ded123614ec8eb816c929323c443c89810e16252405b88b6929314ec248801500360364478894910f126064c0853b0922005400d80d911e221e422580f30ae61594321898919b21c0c6288e011bbe22d44ac85132295377e2258ddf1c8e486c18691c69bbf22a430c88b898a3112c05b88a9116a22e44528f5504ee193c2108c5099b315942b986430a76124400a801b01b223c4225902f20e2447470180b7116926262b285730c86244c49088a1123e02dc30c8e00930314ec2488015003603644788879089603cc4c489811141262629d8491002a006c06c88f110f2112c18e8949016e22d471188ba9293112c70148df912a21e44788ddf1df604ec7c38edd1292476c225898b12b626241e885130caa40942108cd90dde483446f49499df6475c4a44edd912a3b7477d480d901a16142c083e8a0e3262c71189889f0f454477dc0f31bbe24841ae90709bbf14ec079835d001a0d7c00a8f870922377c88d891109ce0f141e185ef00bd377e807853b1f0e124428a88f110f2112c0068573003615b484a831d0cf602948bb895912ba44bc32a881326e2377c06f8efaa2ef112c0468de0a12b14ec0b8502f92b2388c4ae4f878e1623c407988791f0e25264788879089614ec00685770aca00549f5901709c2139c36f848d00c233e44a48d929f0f14544899095102a3fac801835d245a13cc38986b71f0e246a747c2f1069d21e607988831d1e21e429d80f32376220a43cc0f31106221c43c80f311063b7629d8ad382e2403a1f1c51307c522565698edd22ee40bc908888710f321e47fb90f11129484676e9177205e47de29d91bb82d238ea8bbd02f1dba3a3e80b888095a745dc76e902f23761364478844b0a762b4c747853f103e1ddc80790bb02e202bc19e8f8f129203bc8de82f1011607a28bbd177237723c474788b109b2112c29d8ad30a7e204c7b8811b026246ca8bbc4e727d5446e29d80f311e20e6c249839b1106112c006801500964f2a84ac35d1cee2484838d1531235417e3278655244a248a76ecedd205f03cc747891a9dbb14ec80f8e8f1dba05ac8f188f89dbb3fdc76e8e8f12fa43c447c83511265409e2e290f89dbb407c74788b09d670bd48fb4e8f86ba26e2741c6f1263939367f5881524a5353e0b2900a9a8f4f7c12b815a89eb1bcc29683d109e933be7598de304363b7266dc1611575129e1ae800d06c2006c2534981816e380a465c2171b5921ce76b8ef304323c9242ec481013e4e6a39fc0831ee91cc619c9392894f))) (q (q (ReplayFast.packedGroup 6 0x1bbc27d900322521c4a46ed38f02cd235e7cc85a5266123562d0925891a72b7432448cd8f961f52464c12501920572463c49f1cf5231664282ba917f0c4c6318f7a917b1a0c43c48bb8dea0c441a19009134e1f7245cc1cd133d22d617a803c912b225467444c189821bb2459c5a50dd5071e2c381c70b5a172a454c3dd2479229e1cd8066913316c444c48a587464dea44cc49d093616548e048978066038c02848958252305a449c129181d130e26084c2911316bc5508883a5ee197210fceef1b96087c76248819102088411282171d0922064408db9042a3712440c219044636ba43ec4f9085d0b765a48a1d0d5a2d2a16dc2dd05b515169a9854490f736cc43d8e8b042e39fa43dc22104363b0a2c1c583188515fe22b857e90f3147499f487789ba3f3243ac58b27450e4e24f839290df164c1b5483b843220ea42cc22d1f550a1e2fe8286909700948d048478a2e2f8a362c7050d890b9619b8126846308c4172460d84722ad203fc07f0c1921162928858904f317406c480f8a524bc2117c9f3045d20362269168899714b4898439389960e4a404c09f25c91fc629493268f1f0174932477b8a3e481a3bcc55f0ad6176c71086de8e7b38fc72481c91c2d1cd623c90188e1f145c61444ef8a361c3c27884ef25ba48b2387c51b011a0fb457287fb09e6218438a469382624b22336c25b0372335a315c62b0ca706ec15d46518046465a2e6c70522e9163e113821b1d9115b60118077183d144e2c9924702e50b460158385080e49748d34115853a0b4408a8f7e897b088c1128d9e86f314941bc41d783ae12f474881cd1d5d12f60e381c11df1075e75f8eb703ae39d2257c529061110962b08826883f163479c441d9dfa37841128f3486e31044249837108250fa628b8c3c87c732d47c6438d8cf2459a0edc06d01761fc20a7c6f125bd05369cf8ede828f059c2a740f3853e12b206cc1db01b2502c0a340d9829e03cc06c814d1fee24fa18dc16526cd0536079831d11920366079814701b2053428f85230aee159483d90b30dbd05360a7814701b2147c49940d981b2053c49993fd028d03660a384e503b623c400d801527aa152406c93fd0872034c098811b029a4ffc7a9896d202225120a6c0b7001a006c05289ed12ad03ce0a380f30299053e0a380f3029a053c7fb88c8829f053c0a380f311e2003400a831b123e4ffca018cc51226244445f80651f8e10ec02788830912364a18dc14f028e0c6c189832b06ba003400a838d280633142448f2b00ca0fd47968d910742370a1c6d3fd12d90c6e0a78313028e076c478801b002a036418d80b7065637fa18dc313001a00544499403198a0184444887b009e0cac6c8414f862603cc478814f0636220c8a487d525f22204963887c863723c4189814727de046418d831323450c6e32a84e506ba0d841af878d0f22201443892370e7612ec3788c95087210fc2228adb12b6252c83e85211ac20f120a3c14701e6247418d89870666051c079831b130e453c48e431b828e0c6c49b80f3123a478c47e4365889a109218dc14703b622cc18d831301e64a1c48e431b83b60cf40b541db828e076c9fd80f3123a0c6c19e8ad286374fec0a38937028e03cc48e831b23c223f21acc5192335076e0a380f3203e24740a6d3fd1235051e0a380f3029a4fac270891a829b053480f8147912a03cc478800d0ae615b42b281db06ca051c4ac891308920d6433d895d0caa10841c689291f92204c9b880af1a66494432388d5250a067c4638db504d20bcc61f895a871b11241ae91491026255c88c915312b50d664788959089203cc489831d219a3d54494895b0c9e108495c88d5258e23ba0a3c895029a076c1b280f311e20f8c20e841f028e410c49041478ae6159438586430c3210f4289912f1026051c487838d0c9e19443298131087a0f44289912f102a1fe41f4900310263dc443b83590e821bbc08d8c570e1e052424b858f01764b020a3c7ff0a5a0c9c82f87431e5e48ec37781472261107e44a814d03b610741f188f1063a43347aa864f083e186421e851306ba0d7c89792f50842204c40b86930d221ffc83a85bf22d612f4257838d124a139c1e4804700ba04b40f088c2871b186421e84210d220f44289912f102a1fe41f4858510261ffc8b5838d0d264bd413985cc883f3d54327831d087a24f4210923f21ce4b1c482441d87c623c41b280f3123e10f4289912f102a3fac40987ff1ee23d54327923b22d612f48d1814716022374963890087c723c41b280f30ae615b433d83e3123e10f4289912f102620547b88feb023604c40a480af1a662c0446e43e38ae615b433d88f106ca03cc1f1841d0cda10f4289835d06be44bc97a88130e6a45244a684e7083e186439c4735887a144c89788130ffe48ec05792f506ba0d7c487892509ce107c30e8d33007919b62b285730a260f441ae86430e16454c39c902512660c4c61d441d8aca15cc478835d0caa1074321915312f910764788655127e14ec21e835d06be10744c586191e6a39b4245810909ce3c0c1e482730bde233220ec8f10caa1c2c39c43e38ae615b433d88f1087a144c1b280f3083a248c89788131ee20f8c33693d925ad19b609880f312460c64478843d0a2644bc40a8feb0ae615b433d8b0111ae0bc4922884687c715cc2b6867b07c5) (ReplayFast.packedGroup 6 0xbf40ea82ff069604540e1899d13da04cc37a8315046202a431a89f31d5629ac10c90df18bd075617e82ff069604540e1826904ce075418a8e9903c207240ef8ea91ce6357c01d82310206008c4e580630152028c03c83bd0fe108c61a58c91191e0bcc17f8db718ea2ad460f41d585fa0bfc1a581150386099c8798a1d02be034a0e1c33d14be3a7475681c903be0c5473c8d65141206e40af81e900ce017c293802e822b0bfc19e9081022a08c40e182fd0e421c947808a6c8387045417982310f5a1c7c39282ff0386074c10a81d5196633046288d6e838704541188c0f03860764670871f0e421c941a582ff05fa12bc6668c511aed12be18a8f011d7235f447c8a1d11ea00ec08180230ca2217a118c1150e3e1c9417982ff046212bc43d81d304373b3410d8dd0895f12bc2c7ccdf19c201f2257c1d3044230dc61a807c84631c7c390872506960bcc17f82fd058a27ec18a8c751ef208c456e42c582be058c4ce8a6f2186115c2308a690c6a29c208ac2f305fe0bf408a858f062a30ec162872313f6057c0b1899d14de430c21c8457089629a453584af22211c8e0e9871d9e061aee1138dd0858b04542c78c3b062a0bfc17e871d0e46076416281031af90b162c782f305fe0bf438580a907ba433c37c86fb1f3a335435d80a3002e0a6473e82c51d991aee004802300560a646b986bb1af11c8e4fd815f02c602a44ce8a6f2186433c230844b08ba14245388a6b198e299a38ec1d313f6057c0b180a913da267453790c313e6112c535458f86960bfc582858f219e1c7446380a902061c8c11181291b1d1c8e0948d768e3b307c1138ef48b1f0d2c17982ff0df6163c1108be3134e01dc9ba458f9dea089c10e88c71f3a3b1a08ac34b05fe0bf4391871d187604542c78c4313ce074c0ec8ccd1dea35dc11388c718a3040c86d49e78d9a29b2463c9a71b99163e14282fd062a163c1a590908b1f43cc50e411585fa0bfc1798c3b0e3a1c8c1a58e89022a3dfc00880170012314418a858f03a627ec0af8163256226740518a6f13ce03b4861458f9efe002400b8c3b118e163c62b821d19de028c08181291af5231e7bc8ce1118d315e6de80a302be040c4fd81d91ad9314662188c71ef22f8c77a821d1d8d2f8e1118be29887344c1118cce987f36ec74982171d0d303e17982ff19ea3a747738cf7042a303c7688ab58e4a1c7c03e48c7918e2ad261ec5d31fd930ee6078ee6985315f4616860e983f08841128eaa981f3c441118e9c97c7085476c4bc38b4a470a582cee31e1a088c74c4ae583da1d42571d0d3056d2b7626186e895a7434c15d4ab5822a143a523c02b274927ce33791e693db27b44e58269133927b6133826f14e1279e4f38223044a34e24f3cd63044234fa4d3cddd044636da4c5ce71044608846f14989a1ce09bc4e649878cea3d52387c11b09b21c3a4c2c46123ba3d0245fc1251a8e0aea3d1c0b90e85049e1448126895b149425645f786263dec37086e3096e1bc4297851d0262329c35688bf277a1e24801875710f217dc2c4822507be1e8a45fc131117d260628a8cb508aa463a4aec0b9237d256e22c861909e1256604590fa929b40cc887494b89ca328a3eec3450faa1f7480d8a611c252526092833522fd251662386e6924b11c41d6467f89b61fcc83a914d0751188633f8620923b162c1b3490f8cfe44ea3e2c7c501ce03b46a147c59a9a03946f4455f93ce2f0c05b8a4683bb161c0ee8f388aaf157c2ab473f89c2134a381c0d9235e19ea279c21901c620ec3e2827c89e313c4279900d07d9124e0998cea86831b7483240b9868224744a2834123aa036419387470cea41ac487864f124a1c0c2498b470a1a142437784fb017248d459d8b45089213646c189230a8a205459886111fd61cfc996476ba1c22d143a7cb0510c502e6099851d11ee23cc59d8b45143a112490d84d91b06248c08d91150a8a205405d80b90c363fac3a7876b028525161a0832724c1250e099851d255643824a0c067152e363249fd39d1c8124f67898f6f1e0924a63088240924b347c1a0492188c22482491c4551e8e32d2490c51d225e237c40a491f8d0641ca489d35b07c50d0649084e50dda0d0447488eb09f62c7c48f891292430d0458f8341164224842494643a5c6190a2ddc5bb0579247e270891e8e071c0c47388e506822c1c7878703161d248627088df2481247e47186d10dc914fe98e853e923b0c8c93086ff0dee41ec620891127fa1b7a487c4e10cea036428684fb0a6e214c83248f1921e1ba2471c5990b2e4172249c6f706822c9437b8903120a3c3c5a44341866e1bdc3818341067a0c1424989cd11e2288c37b870311c62c52478c50d06762322249c3370dee0d043818b15067a0c142498a2311c70c3c78944938dee0d04381833d060a1bdc1c68b41120624140348b53089a124c6208b4e8927036c29d8f1f1c36124a1a0c7030dee0cf418288e32192247418687470e06238c33c91df0c9e1bdc19e830509f63dac272854902ce10e4478848508fe247c490830f06822c4a490ca211436285c50c83890b8a488a48fca63061e27ea471c91d061a143409292eb11c64fbc62048e3861a238a48ec7030dee0cf4182904c92270cdc70a491189ca41ec487c5970dd923c637f87031f8523b6368908691c70cf49d648df8a3a)) (q (ReplayFast.packedGroup 6 0x1bd408e8bd903122924210815f0a2e034c0998d831662204c40a87cb1fd6400c4378bdd25923dd4870871515de020c35b861105f61f6a437c18914921084223c321088d10860c48a4901e22da408e8bd9024a0c840ad8b3121ea035c1a680d317a62bbc22590c2831304745ec813517be03c48828b6881e303c471b842101e32e3c59884b9149204d45ef818901e110862108bdd023a2f6428b813517be494c40a900316620bbc14490a32651111e08a834e884304548de4135888e29242108b8f026a0c745b446e3a00640da09ac447149210845c782c3023a2f644ab8953026a0c8c95e92250e862edc37f8f950b7241ac4788fd71ea200440048d1f1f86475454e92af25aa122c8454135888e29242108b8f023a2f643718bdd0a2a04d44ab89532062494c1868815224a400c5ed931b0cce2bba3edcc97054d1b8e2238a49084244b45c745c18e8648942868946888f111c6438b8e896341044a2444792ae254c19c844717b6123e89287a2888f04745ec81591b06207c3ef834904e631420acc2bf18a104760ac84b1171d021685087db0eea1f6483a8277009630ec85280f50cfe170408e808482b3111c524816302b240ac2a741598dc6111c5248163064a056406480d7091e40a48e746e3888e2924371903501a51b8e2238a490dc62f744378163171e2b548ef8bde90df40fc5db80db2226012c0df8d5727922b7c6d68e5d011621bc70880250a231d6c6f74447888e034c2588b8f02ca0d541ab830d09622e3c22380d302ca046c3718bdd27aa4d9c2888bdb23461e24598900318fa0bbc577931b16d1111e598844709622e3c371866717b6036c5ee8aef0c9202a430d826f0116373a333c2fb2359111e2238bd308e212c446884f90cce144449284e512ae254c337912b0d4a02bc89987890dd23fac59886c30d260e2c0f44447888e40845db44478236136c223804b22ae16fc4a8c4e50dd91f7643d9006897312c45ec842121e22f7a210c42120862f72210c4b117b21f745ed895116d23d54327867917a61124210934709712546258932b17b11f762588bd909b21f747b888132576442c5ee47dda0b21f72410cf490bed12c641084b117bd208637180f181e22f723eecff716d11b8e83f8b308963255c4a993be81e303c42588b6881e31b8c0788bd88dc72b5452486e313dd03c607889e5149103c619a812509622da480f8bd7226e034c5e980af089603c425ccaef258e2cc2258c31112a225543708bd90972034c258827704e22f6c6628a9c897325544a886e117b21bd49f38a491fca12e409a82bf0f9a4dbc1648a9d0c9e07f466281af04be2f6c066865517a512c6258831106262da462b8a48896312c45b4905114921f7456a8bd889631bc459892c7242e2bbc54e92cb057e012425846e3857e4c5c59846e18de2145426c8ffd2576407440988150dc21b8c80d90030e764cfc2c485f510412b5656a93e701a52b563788c5716d20c447c78a9d04e20afc0248345096340243ec84bf09622b5262bd017166131467c78a9c9887405c5a54c3b80964de41a44c3780fe0b6a61ac3150eb130b626d804f204d0b5616a807f0a1d307e29090b69823002c00c82fb014521be8d4886e981f313c1fe83f4834300a40d04be38222008c0874add8e46495408840c7818e0f4c56e4b059db60efc3944add800a003c055499f9f52267a391c3610e452b4e779885f90be3b5a12ec8f904b907660ec8e9d1d26077c6b241d983b236040e98d7c83b307648d54ab9817e1dc43de4ab59dae46447794a7186be0d8421780d894d70a3c7d84a6786be0d8406c847522b927b603b87ad26ea1cb22eac6690baa1a9a4f3cde704211aee03b86ba935b01dc1084727895e1c9a4d3c6fd05221b1c35a499d8d4a16c4354472386be1c8c06c48f98cde036461648c780323042440ce3710f704548d6485f842e376a10fc21f10be21ec10b8dd890f73b5442fc225043237023f8c49927891c9e52f8e3f1c2e1c9c0e687511cd11c9e97d8e3e8e4b2b0c5648ab9220a2822391c47508611c7e08a8e368b1f3e6c2d444bd8336163c25e8e388d77008c055458f8336389a25ec2151c1d12be25784bd1c1e08846d544af9c0e3e446d142c5910212ba0eacf7320b904560ea82ff05fa0454118cecf0ea21b9a0eac2ff022a0d2c17981af1c1a3ddc569411585fe0cf408a9080838706bc1624115822a0d2c17f81af058a070c08a834b05e60bfc4c587250e421c7c0ea823108550b160f982c50206008c7e9442b842a08846e3421b84363a4a0e1c34b0386163c3928115225a0bfc35d81f503e6096c12e82c50b2a1a642d885fd0c8e19ec214842b081a43cc94746bb835e04522c7c1c30e3e1c9417982ff0b1d08c6865807b02fe07d413188990461070e78181c30d763a4a257ccef095e089c65444af9b6208746de41c383863a4c766821d1e050b160f982c504b5070e0e182f31d2a04541a580f92125070e17982ff1f3a15c408a834b05fa070c14c8e0c858b040c32842318e4e01f430189ad1a5d045608a82fd05e643cc58741d585e60bfc61f898b1936327455a41c3802e0024051411585fa045489690f31695045608a8e9305fa07540e1816502be29bc88289fa83870bf40ea82ff069604540e1899d13da08c44fd8163058a29bc861843908961a943378a6a8463) (q (ReplayFast.packedGroup 6 0x2e9c0a182cb0e2a020c489861101b64e2c1b844b18d9e12c22e1c81f0fbe0dac5ff9283156112c61468285026624cc5d4863b101e1bd4180829b0596050c01e81fd01060b121bdca5314ae28e437a831126161cec6788a4f0c9e4c9406941fba3be0b4c02681fb01e10dae37a831126e507ee6c188151fd6204c3e581330a2e14ec0fd8335142204947c793ad01b24bac27e850b0a1a04dc09c834d0fb6255415d82b7028606e40dd8285051a020c01082cb122a104c0fe837b18510d3626c8b4b163e29b415f93e283f703d405d8a57147222bc45587db06221b8452a40f59b06204c7b8910520b22ea205dcb4b220a2872026c2d30266145c07880bb009a360c40a8feb016b0c9c3a387a30e864754338867524c213ec28480d90e0641049da86e70b32461a058d0030de602c2026c5171b0620547f581fb01a60b0480188130f9622044aa804d1696300457e82fb01631c4c69a80b0809b220428b8d83102a3fac06982c1063e498419e853b220a0d340928f8f056e0aec14281b90376013414680b514be07a457c804904ea12c465d40b59b06207c3bb88130f96205428b82fb016225d45fe8aaf08c2012413a80f5130a020c057894702ba20fc2be84fd0a160dec98640b182662464165404d8a2e360c40a8feb0582207c3bb88170fe6204c80d87cb09b204cc5a38b4911ee23cc02684610a8a0b2c57080b1016a184c3d8434d82d228741a68a0e83f7360c40a90031fd6204c3e581330a2e036c87a888112aa0dac8828bff1696300498d89130e2607ec57e436b9b0620548018feb10261f2c099851714a6287452a931b12261c4c50781fb83f60b2a05dcd1f01750b0609992c881770b4c078888112aa0cf40998517063e408471b8d83102a3fac801814301060b0465681e90116034c87a848124fa02ec52a8a43149e1c542218808817744145f78bcb088602ea160c8811b06205c3f984d9063e0d3c81082c30a762d2c5a48b29061244143b58639143a1adc4f990f51f1e1b9c59d80d3152e16fc22590f88177046c26c81330a2e03c47e4870f1026205440b83151ee23fac3f9897b12ee2fbc8998143015e01b405d80830e9a000c81e87c90fda011c79e90f922aa0b042e1836a92bf4b4415349558dea1bcc6004827995a1e8a3edc529104e431c4dd86cf098e334c3ed491983fa17020fdc2851b7d028631c87350bd6257c05081fa827f18d46524081812e0f5c09f80c10101245631293b69177028469348b38b3622ca3b3c5fd04811d2621b80d8809b11845368b3b04ea0f4c9b08b2909ae01348b145c19fd6400c0a187150106382a22ec0a125cd1086800886285a7117448d82d316be245c26c853b01e217045ba92bb103e1f7c3a48125066a4eb47c782bb026e04e453d81b900420afc1a4827304ca09c45b98ad101a61204210863922851d2645d84d905a611745af80f10b822dd495d88151fd6204c7b8891b122e145c29d816b145a43c408d8131206244545bb8143061a02bc8928b730e92034c9b291b3057e2db49028a7a8e9301b45af8919122a03c406d92fd16da02ec3a487670126084c13689f09177117458745c18b8228b46c1881f0fbe2c3c48b891b0a5226ec36787db16e62d7c7c78855a50629ea3edc8550dcd17065af90f124e62dda22ec2d30a763d0c16985c10a7603c40b5845d0fb63fdc6c18ba914ae207c87187df061a3fd40d792c7156222ec57e47db8fb639244aa90f1057e485c50249559b0620548018ba7174a1bc444693008fb7360c40f87df102a400c3ed90f114aa3fa435b8cf9258e281450788bb857e45ca3edcd83102a400c7f584d90a2e2e9c51c86f1023604c488a80af258e45ec01e8b990d26408438a814301a62e0c112848126d51176169845d1fee2d2a2e0c53b1e8643a48668b4b08bb2c7c8788a1c85a703c43ed82d316ea22ec4aa8321024a0aec22e85c116ed11761908125056e0a3415d891b122e136437892bb102a207c801877721ea3e3c0dc81bb01a629ec024845d16e62234230827515a2261407a82fb015e020c4a3883f0afa0654989445da04232b45b38ad108ba25624abc44926e125561698b0e91771f6c16980f11236245c5ba8517161e22ec5bb8323224a4af45b9874316ce1bbc29e88152006255245dca2d0262046c26c86f1257640c488a8815061a02bc7f5900311762dcc4aac88d12a732b456849478c5a082412148bb8a76145c516835502d204c4810834f22f612045b382fb16da050c38a8ad10886020c404c61108390b4e3ed80f11012185c169831d16950b4e092900f21762f5c06c8317067a136428b82b725d60aec14a824904ae06ec5a486f12576205480191bd05e20b4c7f0871503d21adc308861b0dce4d5c2be85df168d202607888090a7621be18b926105120ad417782e306a2083c0dd824b02d247e499280d92081202607887db1b0620548018feb0a2e0c745a58b49143a1bc409891bd05e21c540a18ac10c22186c1138083011608945a380d3259a41dc74947db8fb60c848f487db23b62c3a3edd1d7145a12e6871830d23d22c3a258c0af13091086064903d0653025c85841898e8e1d0c33a86710dfe12c20acc85d0c72202439a8f88826b0ca43d1411d863a2c3a078c189171e12e452480f116d204d45ef811d17b2145c0ac88ba831304d45ef80f116d2) (ReplayFast.packedGroup 6 0x487c0a98ad082b302d40588d83102a3fac05080f1145a2c3c8718131061a2c044a940bb888e4dfa05ac0b10176220405080b5169202840788d83102a3fac14d90e702a70c8465640bb814202d40788d83102a3fac14d8153241244b405d40b589b203c42bf8923016a034c0ac8b46816b04cc05a4153a1ce0fa40a940b389f2142439540b191022fe45b8896712c60284078835717ee0dc45fd8b450de604cc28d80b114a2458496f878901662bda1abc6f3026602840788cb510b6218c7b88783245a034c87a8a5122c24b7c5fd83e915ed0c7e0b48e5885f33d647068cdd040e0a2c92a429b82662c020acc6f3026614ac07885191b0620547f590031eea1c541f283e707be1d5c6948c7b1a42121c084837f223e076453640b58de614ac28c833d1b064b7c40988151fd6400c7ba871507be202c6868c7b05f607a2058c321195a4b7c57b40a1816231dc05893ff0162148405080b505f20bcc37e872d067a07a40b280d3011623442008dda827f0bc48d640b5816202848f1831709ca3d4c37488f10dda1b7c8fe856b1c1a17c2050c0b127fe02840588b7318ee21ec0508b0f014202c45ba8163145a046c098816501a6148405a8b771ea6252c4688b6716da10e480840b582c628b4098816501a646fc44786ef0b862b42058c3dd000602845b880b1202e2d12058c3dd00062d141ee8003014221bc5b840a1814231dc05080b102ca058c06993ff0a42294c2728f53129623443768bc717d610e42df8f6281430a6c1ab80b502be034c1ee800301622fdc09f8af70c721cd45e2804b0536363403380a1168904fe14d83dd000602c45fb815917f204fc5a2415981a6022c7ba878510ca438435b902122b2250205ac29b07ba000c05a8bfb01622fdc5288169110205645fc8af7063e109a14dce3707ba000c05a8bfb01622fdc5a2811506960bec5fc8af70a3a109c528815f01a60b043c2886521c21adc810915915c62aac033829b03b1109e28e86f502660c548b08c670f121df442d87cd1eb614fa05ac0b1016a31dc8d68f5306960594213896d0add109e0b2834b1ea6148423e84a70e861d1c28486ff017219942138915001630448c044278d52102c5238410816b0f7400180b11a3e2fda058c33d016202d430986e118ee07a417d852127aa109c06946e1816a1484058867d1ea6252c63b93d501b20d2c2b74613816a1484058867d1ea6252c63b93d501b20d2c309856f89ca310448880130ade05f4005817b0dda17c403081f28c2704cc08a834b02ca058c4aa80d304de170c77b8a55062a3002258c88d25521c6205ac3dd000602d42588bfb0c264dfc5284613862a0c7c72d44b186460d5205ac3dd000602c42588af7026619f408a8bf90de6147444685c310b6218c0698f710f06057c5289161016a2fea258c2fb168902c62588c77067a02c40f484b102ca034c1378ef2896302c41ee80030961170e28e888d216a4b22258caf70cfa12c45fd8323225a2fe43a187a30c361c0479293b50c8912c669286f515ee12c40af8a5118ce216c446888117f112c637a8af701a605a404583210a7e1e14432888d096114fe7ba84b197f247a45a240b187d202c2095c1fd1c1502c625883dd0006236c095853f17f62fe4692851d02be294418a922f01621e22095c4b111b6034c2e1852109ca3d4c4a5907b11a23dac37686b70872058c2df812b17962fbc7b18a568257184c8708f0b10b6218c094812b18ce1fd452790f91485184e52a8bc91ec62fb22e1c4b111b6255463e83dd0006236c0b4812506420adc15d8bf901a6170c1558195031a2aac13a8049184235d22e1c2850a3a04cc35b90ef21c2216c43187cb0f060b2c4f48142896312c41ee8003168a14fe29093d48963034c1ee8003168a109e5a58521084e28740b18f6a884f0c54917842712962cea247c5150de614fa1f4c323104d0dee18886e086e30c8c24742e5919a0b1a169c4fb0a1210320fdc1330a2e0c3c3c3834503f6050c07580df07d107ee3be8feb1ee220548f241539802441452a40f588b61512059c2fb01631f34058404d817247ba001c2d30a2e14ec078804d1b06204c40a881f0f963fac80187df03f603d419b8003275a0cdc28687450cea19c41c680d9026e04949758133058643ac7c78143010602cc06e9041117e0aec89f81530372092c962883f03324ec418382aa81bb2d1c9418a6c81670cdc0998ba5163e2e9c3798715111a0adc3088c970079000e07a82d3009a07ec29d816b066e360c40a90031fd6204c3e58f710266145c07890a70286020c001905914a6287445688b114aa1bcc81b8715111a1adc3088a0f0166034c9b282bf140a325c70640b3866e0b9464b80c1056e0aa40ca88688007360c40a8feb0266145c19b90a70286020c40b87f32006204c3e58f7109b203c44978933125a24c45d28b1f14722e9c89986f30e261c5444680af00da1adc308803d05ca034c230871701ba02cc5cc800307a619e421b8f5d0fda0e1c5c18fa707510b9619b92db192e043c08582e5055211ec57d434d992e0aa207ac1fb1b06207c3ef881320360b4c026853b01e203d41bd8335275a13f4285850d026e04e46c188132036207c3ef80f506f6049419a881520063fac3e581330a2e14ec7c792eb069a0adc15d8285037206ec2e18933174a2ea401086f50962)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26045bb897d067a048a0ccd0eb03310cee88090490c9e23d459d894d0e6e2ca20ccc069067a066419d833901721d1409292eb0a724fdc27087ed208e1c6627e90648c27184c489438d8fae0d0a19dc4e101920cec1c680d9024a4bac398876b056e19d414687188e47339c35b8722925310c406c491388aa1c8e30c91650d2d123e132815925dd06660228199168a3e3c6c1881f0fbe03720ccd01f01e21c8c80f8d83103e1f7c40a8feb09b2049419c82b705160a343b592eb108e0cf406487ed1f1e0e340dd81b90e6204bc09c80d9004219c4125872b02861c6482081990106139c1558bbb060e24a442a848f17fa4a0c557485590aa2dca391cbf717f22dc465a88650fbe4a0c09292c31555011666d891307ba01a446e80c924fa1c8c27084990a720cd409292eb008a23124b6c17d02fe096a489c91307ba43ac87988dc92bf2c5c81b8b5692a71adc99d492d88f64d22489c3dd203e244c46e852509c224b483286b716a2360c40a8941a00624c658b90e116ad24b61ee93cd11b9246693090469227032419d92fd01b2244c97e80d906760f740018bf712c62fa47c7804515562f1494184450fb21fcc616491389c21494092873125d6411c832491186763f7c3d148dd80062fea46dc313277a1ab406f827710424cda466c0d924ad22fe42d888f8a5a4632445c21d1bc5213664280d70c790dd647c8361109a0362113c2271b49048e198837505ea0604091486f850a0b92425c1330dea0c444af4827867a3d0a172c1330dea0c4417243f387e602a2407c335056e0aec14581b922f9202615f8e2e8fbb0c040ca82aa87b30c041ec47858a52418a3b3c6f10efa1e143ee44118f62103c208836f228115ae1958e0c86a30afc1a8420b99ba01640c681af051a0a2c2b5925724aa082c3b3825e86d70cd41b547f5825e1fb619a93ac8fbb406c43288bd0e751bbe3748fbf0dd9063e195833d035e312c706903924c2048418582cf1eb2030492b9255031d0d461a8888c8247081409d80c906621f7431e825b05d2098409186ef0b723d9a3eec13b0662055a3e4c0b922110d1605c905685cb0b941a245478f9a151a3d8c63f13491e1e789833f1e151dd6290846522211dae19c8c548e9b008c9cc80a48e871b9c2e985df1fe241ac89f473587623212395c67901b241121a6c6110699151e80185468e3314dc3388257208a41040ae86eb0a0e178c642456b988e4f0c37581b320810f8e3e690030ad5079e2df81e685931bcc09983450faa1f5c3e58feb20060b2498d83e28e2f1394092833927d64bac620470182e20d5a377ccd71891032e06593228dc30f0442546df88fe3652333c3370e8e19e406c92611881184e35b8ce68b83216c38a456b831a151e6068e4a8a7f0f745e044cba58e283a25cc8dd239d129e2268b3a88fb035c92f8f56808b049446480c9008a4bcc41f43e9a58e2bf21bfd2f31f7501060208357993e143482b40418672049423b854720ae3edc286804127d10d468609238846b11542278bc681633d9c714857c814302c405081630469047622084531779028608e8319046a476405042359c760472050c357016208d4337919508e2105c05080f106a2034c046811d06323fdc1f488d109f613f490691e106fd0d5e05080f1023a3fdc1a880d306ae0c648f0813f06ff0284078833d03d22d2450e814f8262053a1abca57105e2fba11ac235023a20f4058423586fe0d5c1a884a7046a294c5e380b109c604c45fe80d3014203c408e851b08fa2ffc378888b17d611ac2a84235894e0d5c1a880d3014203c4046811d01620c6425c8a55179208d408d82f1040a43549338cbd17d912e61a880d30142057c078435786a20e6c25380a106ad129e1a880d3014203c4046811d06323a3c05080f1067a192405481e9088e378a23ecfd90161111e4ca861d17f9109e3c6877501dd04761bf811c87d3034c0788bef179611c4229804b1bc24f246c9437f8fba02c21b8c44109950d5e07880d3011a012c6d693c91aad0476058811d0637058c9bf42358c9202a49158ac6823b02c405080f120f61adc08e9021198a0c6c0698a9700ce02346a080a906ae2abc0ec823523590d5e046894306ae2d9c53d847126ed047605880a101e204741b88b7514aa319c3be829b1692199c5634371816241ec35b80b5014203c41a880d3011a250c6758b7286a302c40b2c1651c6d047605884e5016a04741a8897512e230048e6895c86a302c483d86b7014203c487088630f0648b41a880d2823b02c4272891712362ddc8e6811c86a302c4050816527aa0d4427d8c7d237e2d2a1abca2d105e2db21a8c0f10c92265473640b5826204cc51640b18162475c05a415f8c32116427740b5814202c405a861701e20d445a4900f02be034c79f8815067a056409f81e886a302c405a8bd70142403c0af80d301e22fe45f4844109de187c09f8af682a7142428582e6816b02c405a897512e247445a440b5816a054c6c1881506a22d2c37880a101e20564058851b158228741788205026217021a8c0a101e202d46c1881502b202c419e92c703d20d420acd0031fd64f3a0a9c31d016102d6528813117f2028407880b1062e0c745fd86f125be3a3c57b40b1816a02c40a98b0f097247ac5164153816a02c40508b7502b2321c5bb8b0f01e21bc46c188152006) (ReplayFast.packedGroup 6 0x360c40a881f0ff2400c3ef871912264a0c74087cd14010b1e3958f5482473f7c022c009008a2d14163812314390b1e5a282bd9fee2874135d0f11695048e871830f161d0116004804504d6048c19e816b057a29548368b74857b0a647248e3f067e438a14cc8b1115622b44578a2d1b060dec40a8a57200650043a1426b824629445fc8b71061e14744b0896512c6259c33e922f0f121e4480188710bee2fec62c8742824719f47fb812304d629548788c0084d7000c13589e51b0620540ac83e884d7000c6c1881502b2132a091ca5117f225944b08bfb026217dc189936c808b002409180b504d6000c02280031b064e7c14c4045808a295214ccd83103e1f7c4098f7109b2438c08d911520b20c34057891b122e215417c8ad084d7048c0048a5117f22dc45fb8199861e1e6c08d8fe5057e1e249b48aab0a8e09b40c68af68247002419e807f0246000a08ec3dd0c920472091c3dd258e19240b5811d9cda111c4ca90e680ff0a245288bf917ee01fc5fd86ad04e615ac555407f867a05ac19782891c1a4b1c5558ced101101165298981145900260228123001201fc042c6cd210d01fe03f90eb15b614e483f81251f1e0cd45a58b0f0622139468a84d30952364454b83b10dd901fe56d85230e1614e409d86fd0f8e034c563808b04d6374466f83f280130114091807f010a0024488833527a62d5c19e830503322c52077c499156d002609180850a3e1264022807f09ca14e4004891100fe0cf47c793d3060a0cd4077811d03330c44789411d962604743eb900325d23fa208ed28314c503be58b8b55269e03769418a7480134ffc85580cf024a0cd49e98c85210e0af4360829900123012042c045024601fc069808516ea04cc4b9896f09ca03749ff806901e2033c60089550a3602349168bed06221df43c083d108821f2c1b8888f0ff60fac1f682c70cae196424b858b0ab903765ba8bfd04ee1c5c0928335180221bc15b4085808a048c042807f09ca14e419e8069019e0494662833501ba0c140698f131de609c4558831114f5037666284e520421ba415b82bb152e019c14e8c171909033e23880d723da44aa042c12309ca02140928f8f066a0aec23e81bb0ddd021602280d3024601fc2728085024a3e3c19a82b705760a1407780dd019d03be5b988dd1559037689a827701e20b9423b8b6d14f6113415f8ee4819f14e46428a9700ce306c609833f1125021602281230e2e3e3c5ff8ab11ff60afc773407f810a147c24c84e50a7201fc46890ab08e2049419688c480ff021480b8125065a4bac85d93fd0a3e126409d84e50a720cf45eb8f8f019e03740cc80ef220e44847b390990a1e0c2c03f83db210e0bb42b8829311ae252492d824081df126427288c481bb2f5c092832d0932139429c8f531189021604293ff01e2139429c9017024a42ec66280af20422f5c069808d023a019c54b8c2301de134c3b9838712622cea042c0d3071a021407880dd226a0e52042c08501bb405c5a4408581a60e3404283952406405c85d84a71f1e02bc59d80dd15c21f52042c085072b405c5a3408587ba034c80b8b2908be23dc479873901090e361c690170e0245441ca8b570a3e234423890ab27fe14746278b2f16722d0c1b18826872b45445ab9151072a23d2498c7ff08450e568a8851f27fa13947a98845093204ec29c8909072923d628e8b5503ca2ce2413c08d0096136c7af4701a2a2405c4e74395824a0cb41ca88c4871b45446214123904e1c0402288f5071a138419e8171024a0cd49249029024523d67ef838c909b21347bf47f589c24f421c6c33d01a60e3400187f51e89237613882e48fbb04ec19887dc8e030114413870121e6034c87588dd17f62ddc0998f448e0301144138701067a05c47ef92b68e03209c02280d30e0223745fd8c0116ee023422b8f4d2231211e001808d0a2e3cfc40a8feb2416050c5ba895b16e51c0619e80450e011f76740917e8f9b126442285250ed73d9c506467f84ae1daa1cad0b7072a3d9a0f2c08d12b633aa022d3e7008a407c0f2436b89c2431a0f2c36b0cfe0792398c2bf14dd19fe7ef836ba03e1cc46c1836b103e1f7c33f83430e730afc7c78a6c8cff0c44587436b8e62360c40f87df102a400c7f588170006145c80f81250cfe0d0c15f836b1f1e29ea33fc125067a0c3418882bb035e1fb453d8855025e0afc0a18b0115a213a45ba933f20420f941f38b67009e19fa398d01f071b2dc409983110dea049419a8f8f056e2aac14282bf058e1f341c6419989324b8c7cb4045a7ce0664022873121e625e446e870b0e72360c40a8feb203e2ddc5a5829b0d9e2bf409287dd101d1cc68798bfa808b0664022901f1696079619e81e4896b360c40a900312bd079609284e101920cd43f6863d09fa048e8328f7f056d01160228199108e048c80f81e50daa138419e83a7a18a41920f2c8dd18022fec5bb852b0266255496f8d8309b22bf44098815102e04943e58feb20061fcc7ba90e10e2a020c35b861107ca0f9c1ef910f192e202c5e582b7055212d4186818d074e0ea474d81e51561048e022884703320cf409184e10e622d4480f8d83102a400c3f684fd20ca1adc498472388aa1c8c8974731833201144238fdf02451c8e40a87f920061c8a091cc01169623745fd8bff08aa44bc40a815915fa)) (q (ReplayFast.packedGroup 6 0x2d408c8bfd1802046c3bf8fe702962d243c58791057e09dc13687f310e22abc0698ac7242e348c66e92e116ea16fc0238bc912aa33cc26d873b09761a1c1d54119825a05e408e811904da09cc098877f0f12400c0c188bd26dd060e5588afd07c62dda0bcc13112d625a45ff88210efd046608c811c825b046c9b4411d85ba1474098877f16961e24378891f26dd04661959013258e485c08c8ced26d102d6187831316ee30045ff8b4b05124b1c672921715fa06946768ab10c360afc94187d70fb2400c3d487110d6e0aa4375818303cd01fe5298a55143a199c52b86f10a3a139419e807f145a0c4405a82c91fc6036c89a865502ce03c42a58a4e816b295c5168311016a1bc428e88ad116209cc13b826d0ece28140698a0f0286063466e80830a8e0164105886b18561cec3ac84d110d2193c4038a4e80ff4b1c90b8a0f06a22812022c04521e6011403f800902f204b408e826b0006440406c833a82f3047450e412d968a047619e84e920de05e43ed90c721d203c426a80b50a362c043be8feb1ee220542a08a5120b22dc203fc045001243cc096811d00fe410c135412d80fe287208ecb4500ff43cc0cc807f2086047487890e3061e43a45bb411da086294c52b8a05025a04720ccc07f2086145c00186cf1f9608d4897881f0fbe20547f588130f963dc40cc8131160243c457e905918a62dda0ccc6cf14a6295c09692f9141e0c04629884b145904b618890e9145904766c18273057e408a03fc36b20861b3c5fb8a5117f604c403f8aab04e60c4c0a59051023242145b8407f8626485c5b890510dea4b3c136828507b22bda022c009008a01fc08e8199057a0b9409682f907e60b940fd89e5162e0a641388a7485332424195829885f30024022807f023a288c004804500fe04740cc82bd05ca0be2138c2bf04e2206c6c142f99fba1adc1d88a24825b04740cc82e5025a04744c742e5867a05b417242bd8332047409182bd01690b967fb92b6833304740cc82e523be2d3c7ee86b7194e2d42172c11d143d0a667ee85eb035e179c36086d111f234c20cccb45023b04740cc8fdf0262048a0ccc11d03323f7c14c40b185123394195817d01610a66069800314aa295c22b87fd0c3e048c50792c7016906667fb8fdf0532295208ec11d03320b1e7ef8bf88333477c6a58fdf0a3a25944b088db17f504767ef8a5080ff0024022807f023a0cf40b682c703320fcc4f2812d21fa2d520ccc33d02da066452d90fd133506661638199131e288428b881d102a400c7ee86b71fd22892163c3710262048c16389cd0a2e02e41f6834907190b1e16382e5072a0faa172c38d065e138405c833f05f10b1e1f4813101720b1c172874087d33d541c682e589c20b9433c80d9138621fc823933a86e30664511898f06e202e428b8a2106933d5432784e104ee2074230881910861a5419fc5bf07d21baa08ec07f00120cf4022816d023a4adc94b833d02da296487e8996823b01fc05c8009008a2d1419e816d023a0cfc6019405130609dc3a08679208e2fcc752844d1c690cfe004804500fe287c08e8b45067a05b419f8b4d0a3a07947aa832f0cf2036448c933b1665047602289c900ff0024022807f067a05b47ef8e5901a6000c42382f502390be628b8277103a11844908819209e1d12163d31913a9048e09180d28333295428b80d300060794529407f80123f7c5288bf917ee01fc0cc8b7085271adc833412d939e27944e641239e8a000a022c009008a0b1c091812c84cb036423a8a7083a313843689350831f23e4716412d85f20cf40b58265031e0a4c87882930236136428b813126c6445440a8817015e29d47f59075057e050c096808303a10a4e5a8873113de2d3a0c7cfdd0d6e0a4c8788517096a24340c7429396a2329c5a7426585f2111c50f8a251446138413282bf13f509966c18815200621e430886f10a2e1c4c35b881f0fbe0d2482d830d0e32227444d89fb19a20994504820520ca12ac27d8f9905da0904149809b24ae19b2223c2f9067a05ac33e80db1fba1adc50f8a25076222dc27f818f14610ec63a7932885f33f7c3e442e58a2e1c8a163c12300120cf40b582c705ca0be41d883f3a1e22d5a1d8d2b713ca360c40f8b55121a1f7c0c780dc85f328846c1881f0fbe4adc941889d031e27ea172c33d02d6287c94b92b6858f0024091804505f20b9416383b107db438c1878b148763048c004804505f20b9416383b107d7498c87143e98d821b441bdc33706f61d021d8c0450246002417c82e5058e0e5605c84e11b06438c40a830d061e239c47287f920061d14823933b0c262c2a163c33d02d60b1c5a98d83103e24143ef818f250629ca163c2c7071b02e42708d8321c6204c186890111fe1ffc3a2864f208e4cec33c85cd166a2cfc255904523060dcc59542c7867a05ac163437ba4c21caa163c4e11b06438c40a881f061a1fe480187df0c264a0c1bd884526761b04163437b94d223bc0c742e585f2288c172837194420dc435b85171b0620543718a1286e313846c188150ff2400c489933b14310b96510833d02d63d54197867901b2063c48c8f550cf203644c3832f017214dc2e682e485f30cf40b58a1f05f20cfe19e830525322c4217cc32f05f21b0436882c7a4c20b1a17cc5cd065e13843759261058e166425542e589c2) (ReplayFast.packedGroup 6 0x2ccc27088f10dd21bb435b86c106ea3fa44e4885b1ee244cc05783791fb6020443491c90296425c15d4157969e23ec47e849904260c241858539024a04ec9eb815703ca138487687cc83cb2724599861f09de11041b840ef84260c24185883d07ea13746a7843920f6079437686b70262046c07785bf07d227343788fe925be21844e1884327fe252c4e589c50c36427a1f4c3f52016084c04583e907d64ffc6078b53131237421f5cb37277220bc6e88b41131211c45a943e9a5d20dd2077c1311a9e2d5c4e7818301161df40778f71167246cc4a58b4283cb288c51281e5131d0f8e0e58e7887b3084c4408308836b084c0da43b18ac643921d4caf306eb4f040c1436b9bb20bfe17f861b0c3a2e5217fcbaf0c3e2e4a15fc009011602444ec41b59b6a48549718f80834b0afc843413f9166470a077c61f034903061678e0c810b03bc0428ac9158604c45638009007a046c83d86b71fd2028442d88631a9e3dc43c189b1236648b455f894b1579021607781310a62021406081b5027e2c4467986f522c2319c25b87890efa216c05090f3169e14747ba8fe90e2a1d5c1ef86b706d504fe09f8084836b06d48d6813f09ca04c417f8b150f9e319c142877d014241ec6a7900b0dda1b044e6834b245a0ad41ba8b36836b04fc2728131023646b40508d4f06e64ff4805908711da26fc472834b0d6e1b047f48f950dda216c2da8f710afa44cc8d98209015e06d458640c1810a03bc5a880c111022d5a060c0a1023646b46a789cf09ba04c41788b17238a3dc48d98b4307ea328c23888f4810b03bc0048395164200240608085164903060048b1f00120dcc58381450fd60cac102851d0e1623a44758131210e23b462786b701821b047cc8fe910b6218c7b887832266050c057808325da34cc0da929d037619ec3169290872b0024593438da1e62c7a1bacfc31ea64ffc2da86ee86e7319c8e2436586ca19548d9880d097e2014436914681df03bc44080ef00122c840048085810a2c7a19fc32f1342013c4eb432f8096012454140ef865e0cfc50f80ef18e50dc65eb8b3c81df3e3c5618a6f21ea272405082f116222d3c27080ef0a4a2ccc374808d0d6e250a1b5cb3306a34cec050412b810604aa19fc31b144628940f28165131d079628e84e5067e28840f28a191ea6252c6ca8a17143610e426d804b20f61bb435b85bf1fd2469487c433fa042285c025833f01410d2643b877b1a810d0e6ed8dfd01be3bca19fcd4f131e13747ff8a1910ee1dec886432f865e0cee0048b20865f002450a84e500122c94593851d0de20cbc4e08cb902c241f481a8b1d16362c8c21f86550c3226dc2e0432f80122c9428e833b163607945918b1f00122c6c046851f21560cbc58c433b80122c9c59286f1163e3d4c0928f6d070e00249ff8b23164a147458c84db0096117c8438c4f0d6e0d8c38991a507510cbe43b877b2401055e14a909c81df138487a8f8f0a7203bc83286c111ae076209bc11f026e055a0f9c23500e646e40f942f98de22232172c65512ad0b7604f92d285ab146c07842c9966a20bc59f42bf8dfa376c6dd87211bc6087416a8dc6857b16bc32e42b994e2324a14cc5810c4109c610e8aa680ff0d7c03f426d87ce2472135c705138d08d607b865084170cd446441fb80561fa20f3c6650cbe19ac06c857c83b70f748da41b592da3ee20d2c51907dd06667128728831f16ac48741838a3a1a4a0bccaeb1b3a038c69b414b91f24c3c0c7412d8b7604b2093c68b1e45047683b8c4e82331b741b98c7e816b448c3ee40b19e9230d203fc5650aee0dd2022c35f06c21d22004c009008a01fc19e84e50fd64ffc07890ff190245e405880b50626408437486b7194e2abc5e4811b245e0afc57640b5a2f2295450282bf091e283c37486b71fd221943ef8343061a0c44516926b143902c6272833d21fe13ec88484fd0fd6295c3748b4b09ca45e455882bf023625f436986c3204238cc0588bcb15fe2dda03fc009008a01fc09380b5210e1adc36a86cd0232329c5a941198cce421c36a8b5481bb1bac471811c816b0024022807f016a05e436686d5024e037408c8313026229cc139811b0295046606e81270d9a1b549fe833d035e04640c18903062648bc58a87910f9e1bd443882850e761d6415c864f168213444038868830706bc28f84e51fde49d40f941198656498406040dd8daa199c3668b56816b0024022807f02f21b5433381270d6e329c05a80dd061e2c5a06ecca70e1604c43bf89410f1102d619592610daa199c09386b7194e14749fe81310932139419e80c102320f747ed837901ba1f543eb8f711fd6400c46f81430e2202d430d9133120e242c5978a751686076c15f8802823303743eb900319ce2ce2060c32b0d821b549fe851f09ca14cc0d781b5189e060c08c80c11ee607d208cc5db023226d20c1c1af0a3e13947f7802d03e505e683d8044825b3d9c71e857c824f147c19e84b92016059c1fa847f27a604246278f8b03b2281c4fd40c1835e07e41958c4b2392338c060875b02ce0ee4326411d8b9a0cac672812703763eec05841199f761f3205acf691f76307a03fc04509ca002403f900715b641fc291833d02ce12e436f847301e228745a3904316960c4c59d865502621dfc3c68b2915ae2cea03fc009008a01fc09884e50cce))) (q (q (ReplayFast.packedGroup 6 0xf742b541c79de60734792868b00123a9c1118a5f048a071c13d839b0f721d4c21688b91bf90a0e7798d8d039a00d41818f2483933af41f28ef31e4a07241418d8d07c211f434686831e3e1354793447d801246b454643e1850636347928ef30d7a0f940e48a5f1d4e09141f08f1f078204143a683dd09950f8635e868d156609f41cd83bd07c23c6213ec68d15361d4c227827d1bf90a0e1f28ef303923c9435e800908fa0a0c78f83eb1e4e195c1cd83b71e3217046ed80e90d261d9413645c185063c7c00486bd03920fac7938657076e3c642c5839b006a297c1158ed70bf216dc6fe842901f612441ee836714f21f8a2dbc0e325690a0e01a81c90d7a002434680ed0b820a0c79387b90cae1d841cd805088fb3c9477986bd0392297c0048ea7047e107c3c987951f361edc8168f2704a230646fe43ef9e4e0fae34185c087cb3bcc792867d07ca3c8c35486a10b5a16040e685b70b9237f44148f9b1f060fac36b8251014e3b5c6e48dda87cb3bcc79280090bd21af40e48a5f0dba3634362869d1e3e11f46ed824307ca09f41f7447d9e3e3bcc79287531bfa09f41ee847c8dbb17a40e486bd0cfa1704793869d1e3e03b414187b90f6e1e5c21687e7104a107c43a8ea71e323e2c1ee929b1899029e02f80a68daf3bcc0e68f2500123a9c1118a5f047e09446fe86d19f2622e2362cf251de61af452f867d00121a9479383c1275237f401c8753004a091235ec213044a088c6ed8aa51d4d07fe7c981fe8d5b084c051469589fa2382349c03500a119b627084e71f1119ae27d8fa28ccb13f48c5465f80122a3232cc0091755195e2cd884e8ca34d2c93d46218c423c5c1d28d848c430e7c1d08d888c3b126439f40e581ca37ca309c67901b205fc1278e148c1705ec53e45f78ef21b9a2f3cb6f146d172e891815c8b27164c6c380e71a8916fe2df8dea8b8f038c0748d988b833e4c81645bf81c635422ddc2231e41144e289858d272916a61cd8380891b0e8c246459381da038c6fb45878b5e220c2d4458582fe3d9c9ba4577914a3c620e2c593038a00d41d087a1135115ae2d6868f0b0a0e7c2e5882b0fca0d9a2b1c0fd1cb115761288ed687d308d46fe41a981be32da02fcf251e460f740d4855d020a1604779868b07ba017c75e81cd0b5a151c76b81778456093c0bb405f804a00ec0f5805e83533c947918ef31e4e0fa475e855d039a0a640d4883287d304140128f251de600ec0f5806307360fa42aec2130ada21ca1f4c3e9031d12e63608fdc807300e425c44d5878213520e4c1c91e15151e2fc88d90f4d09f634680e7184a09f43a5929a8a27280c41b44cb9d4e3c9477982230b1a07bc75e81c1083e1e4c3ce8f9b1f0620e49ca8f2709963b5c604800114fd132e1288a991bf907be01d81ef099513be07683dd080e183478c81bf074213bc791868f1f42488227fc2550e0513be0df81ed1d7a00d4028875d0ebe3e6c3f283670aa606b20d0d395205a0a642c585891d7a3c8c78c8f2903da00b41db8d670daa46220bbcef30f0e0d3c01e409987fa3c642c5802902f60f749ca8833106e3e6c7c187e7205a0d9c9108ebd07363c8c2da81ed0b36068455285f1013208ac2338ed701b220ec6fe8177007e094c010828b127906a67cd81a887cf0f9c78c84e9876e3e2a26ac69d0951133e0808e58896b1a3c4cf41c78b0e071c41587951e7112566c68f19270e12362c2889724864aca15ec1bf004604149268ed7057a3c8c1f4c1e11e150af62fc81050782132c24a848d0ea600ec33e869d082e37f475e8f27107647c415e40a79de6008c7928105254a3c642c5924d1dae21cc1f4839b0782029c7918dfd0d1620ec35e87af1f063af441687b5256609ec79382550f0d0fa60828f25092a123420b84b51bfa4a8c33e81f109961a7401d83e88997008c08284ce87c30f8428940a79e4a3c8c2c08ef30d1600a403980fb014e08ac76b85f9097e3af412b8f270d424acc2d584911052105c2e344bf8b5a172c40887a68977094479340ff81fe1d6a25cc0ff00c512de0e98f0a896b009401c927703e2018a254c5b103e23fca0eec21303b9129e0ef8f0a88fb3c7c79286a907c211f2247c59f22bd11f63558f1888c303e472c4447820e39621f6c0831e4a09141f383ec87e70f941f38f1f07723c621f7c2511bf90fb67c58f1887d707fc6c643e99e4e3af42fa888886eb4e1c791437197722efc2288bd4865b05cc75343158a324cfa189c31506264f845d8430f865a2e5c1878b6a862b28f452e8311145d0c4e189831516c10cb6189831516b50c0e34585811b410a863058708844f002428d851d1729053e0048ba701e2053c51c41e58a3a4eea0dace311b4a088470441a59ca6089c704408581de46b4042415780963634096c02305410216077808500122c840ab8b1f023b084c08e812c82af084c00489c10116376c0548c0f163d04b626e851f07ea402c36f8489020e06d2077c085001203bc38f8b21163e084c38f83030a4614cc004849920160fd426e811d025a059c08386df08e62c6c04881a4825b084c38f83030dfa137436b811d0d8a12642918533001223a4475832d024a04ec9f2812d13824a041679065011636ec6e38721111503be042821306160284042821306120c2c18b80ef16a223f447d8b4f0de2055c50f813125be) (ReplayFast.packedGroup 6 0x217c0fa8ab4853302fc141c417091506b67d781ac83f3084c6c68ddb25124df47be93868167049c27385fd1eba0e3c218885725220f1405981f90d9a0e1485f427b8736038c0e5800900020edc10b8f190eba1d7c3b18f9b0fca1ef454982790aa6084c1b383dd1fa109c607681c884db3bcc000821304a2215c55a84ef10bd088624880d7063d08761ee83fb0aed072634381c8842f0e6c44b41f5880207d20e3c0091dae217c0e341a18c4206820fccfed0165017e2fe81f90b7205f4428846f09ce049c02f41ff8b7205f433c84fe8333168490781990af907ee33c82590e0507e62fe9171013e0a1a0fad333241d07c65dd8bcd17c210ec5f841a78bfa05ec2d0870283331b640cc417382e601f20d0cf1b1b0e0e8c78a4177976a0dc20b9d2690a1d055610b8dd4823f047c0aa412786be0d8449440f7845a1654301817f0bd6174c6ac819f0afa4104003826b2195039603b90ae814f322c66482211871026635f819880df16749d9405f9fda1ba2007cfed1ccd000600081af001e00041238001001e01bc1a7824b00be08ac6ed821300123c947798f270d0602645468249048e08146fe80df04fe1ee43db87e7104a029c79181e3053236341ee83f307d9029e7898d111a1e16d42cd85f10e8e0e6c189826d024a0eec78c405f80123c947798f270d0602645468249007a20d46fe86bd044a3c8c6ed81e319423634992805f173a106c78f40999e4a3bcc793868300121a8435282490d7a37f401e822b1bb6037c13f87b90f6e10b441286e11b1a06841ee83e680df3a9c792800f000201bc779822304963c9c3418009050501be75384b71de5003e79280011dae003c33e806f1de61a3434586831e3e3c8c79381ed0cae095c1cd83b71bfa3c6441d858b0f5e1f9c1b4406f801e3b5c0048f2500023a9c10e8ef3047e1a0c01e8f2704aa0d3a01cc7b90f2e32aa007d1ad000206bc76b80091e4a000401c8ef310e600f4121800f04ae37f441d8f830f6a09ec13f80e301ce363478f84d500be0af2007c039001221cc01e82431dae3c2c0148009007a3bcc6888d0f000205f4037893b151a07840ef8f231b1a16d42cd85f1007630841da8cd70242003a037cf2700523bcc79280010d421a940f78d8d03be0264279844724f237f201cc0091dae3c94753821d047e00f201bc59301ca35d2007c59b0f3d0016002800f0145000601c8ebd014e000407b8f251de6376c0378225001206fc01b81a71f6903de77980091d7a3c940df81271e461a2c0b98dfd02ee07d40d480f704a20fbc6c64177837e3af47798f230d1605cc6fe8213046a07e20b9c009133e1b4407180e7042636342b68f1e824f01dc7798f25037e049c341868d1e4e3c7c30482511bfa07c40bb8ef303f63c640048ea702e61e543db8e5904f2041c0718d8d1152132a0f8c213274e0d3a093cef3060601be85e8dfc80033bcc0048f25007206fc76b88730bf200046ed806f196209c49508f831d4e03a43da8d8d04f607c4093400190e63b5c77980091d7a3c9401c81bf00023c8c2d685810d1607fc36885471b1a14fc6fe4001800208fc75e8ef310e6029c0048f25007206fc0f88d8d069e0f941f58dfd04b23c9a000c8731de6002475e8f25007206fc0008f230d1607fc36883e91b1900064398ed71de63af4792803900021a3478f81fb1e320cb46fe81f381f607ca196c8731dae06fc1f283cd1b1a1e4c0f8832c800317e400481bf04f60c0c3dc87b50f6e37f43cb842d1f06209403982010002107c0d68ea7253600a41ee80aa814f3af47928039037e0f8479185ad1de61a2c0538ddb044a00242f940a787c23c8c7928ef30d16002475e8039037e110c23e80a70d523c7c32c84bb045606a411a80db133e37f225dcf251de61a2c2c085ad1dae21cc2fc8547089e12fa23ec3e103ea00e2221c3e11e463c94779868b0b023af401c81bf1b1a00d46d041ff9e4a3bcc345800910e607fa1f0c0091e4a00e40df85ef1de60f843418f270886376c112803d048a090c0f882511b1a37f42e382790f6e1da498883dd07d9110e7928ef307c21a3478f86831e4e00e42f785e50bb617ac0df847d03e2363422183e51bfa03ec8fd44438352328430484690c2619ea1f2cef300123c9476b88730bf216da1f0cef3007217ac0048f250cb20f846ed8225007a09140c68b2287c317bc00485eb170e3bcc75e8f25037e0c0c1f08dfd03e236341f281a904a203ec7938f1f0bea110c2c343e5806a3bcc00483e488fb07ec78c8ef300123c9401c81bf1d4e088c0b987950f6e09e472c80db02e10f9643981a704f50f867928ebd1de60c0c6fe8009037e3a9c111803d047e0f846c68bc107ba09442898f2687c3088c00483eb09750c0e00481bf006e0c0c75381f11b1a038c0d382808607002411182838b1a09ec13ec9fd0f7107366fd82191be107267d4902c838f0f347d641a980ee08ac8dc40e581ca3baa0c7c5bf1c6100e67928ebd1de60f940e48f230d16073414181c7004a0c0c52f827d1bb6090c1f081a91bfa094401c8f2707360fcc0c743e19de607346ed8f250d163c7c0758cb71356158c6fe427d9de63c8c0e68a5f07ca3c943458283038e2acc2c080a704563c7c76b827d0bf20e6c25f43039d7a072479182831de6073479281c7042621cc1128f7d1bb63c640538ca11e3e)) (q (ReplayFast.packedGroup 6 0x32fc10b8be4843b13640368923197e2bc410bc6b706a103fe6c18f6105f101c600480bd23be010410b80ff1746010449b8071093213841008221279a12ac83284fb043907fe28a8f4e80e30cdc93086d3053a01c40ff4221866e49841104217842e3fdc11bcfdf16bd08a627083a6842f477c10b8ba70daa138410084ab20ca166427d81fe8443178c9a681fe843b166429b8f8b0be2213c15485b3055e1d1210bc2c3060e062426c85150a82205427088df03e607ec0cb837a8407186c048845509d5062626c800312462e9207fc0ff064649840c440ff81fe4b0c19b8e0d098e0a7437542018daa35220ffc37b03f71b0c89f40ff81fe0cdc93040ffa42e17942f785db060e06bc66e8337056a0a341bd872b20d6424c00680ff14e106268ea832701b206220fcc13116022e9c9e68b9483eb138469d84ac83e71bcc09985171b06204c40a87cb1fd6400c7ba90e10e2a020c35b834c83173e0c3cc87bb0402062c13f8caf0452320a0eec51909e9053e0cd8e6c817f020c8fa814280db4d746c140418cce14ec077804127a60282028c6f30266202a020c04120fe02fa020c00900822c9c004804127a62ea2020c53b01de01b47ef80ad00122e9c27286e90d6e01041138fe1029e22d402841c986560bb20e3d19d15d21b9a067c4e5019d010602084e50dbd06b60048bae834f02140ccc0a1030b1b541a8404180821484272854d06964ffc7a98ca301b215bc29d8175810a02f67ef80a080831484272854d0a92059c02080bd017f14ec07740bd89ca14842a6816700db1394092806d0dd102ce7db867f02a102c681b87110c362d82056c0091471024e0048a32810f00244eb40719a0e0ad2028c85b1ee248bc9e98051175101b614e900480d704c4513405f93fe01ac53b4051846e28e201cc0b122c100d61b187f920061a5a019c6190629003e2269382800346b46c680011de6003c06d80e901c603b46ed80711bf9003e019800f006a3af412b8f271de646b46c680092332129c54689a1152203349a14035a35a00240078d8d1de6072c4d08a8b151a00cc01a8f1f0892033454340358012133c4d04033801e3bcc8d68d8d001200046fe8033006a014479181e3151a1a1479385fd049616e401c85a10c1a07fc6ed885f0cf6105c15e40519de6363425380511e3e00d40078ef3235a00240008a8d151626843438449021a3c9c02f8a8680a3003c0008595006a16d42f88dfd1de63634253800f1de646b46c680090002268410b806d08f61d8c3068d690f7a376c42f8fb4806b36346fe8033001e3bcc8d6800900023af40e58a8d006a3c8c45c868f0d0a16b43d28f1f1e4e06b43b1821303f2100442b859f270e014201acd8d1de63af40e591ad0012003c6fe88c1118600cc0008595017e17f42d888510332093c13d80b30e05003e77991ad1b1a0004007803501b603a40768ddb00e33c7c72c840102da035c2484035806a01c478f8ef31e461a3c8d680091b1a0e943288b86806b003c0df803503da09247538ef300122ad40568184806b00042ca80711e3e003c0df8ef3235a36340048ebd04e23c9c136803d0aba00d4004800104f206b43dc87b50aa615643cb8f83195632c475382391bb501c60078ef3235a002403882571e4e021c7918685099e277a043c00f00e2092403881ed001e00048d68009215203ec200822080e3003c0df8ef31b1a000475e803500e23c8c0fb85ad010e08746b44087801206b4109885f00e603ec8dc40719b1a3af401a81750002235400781bf1de646b400480711e4e16bc81681ad0f4a084c04986030c8e10041fd8ddb1e32021c1ad87548127084c0f9885e80e317f42d8842904a219ec12c81fb034e221407d90a8801f3bcc8d68d8d001200046fe80e3001e3c8c0388f1f0d1e0e945d589df170e04341e3840705a22e4c1c78d1a80e3003c7918ef31b1a37f40718033037e46b4004800101263c9c34284950b562eac140859f07f61ee43da87971f061dbc41181dd1dae17ec03882030cb6441405e4093812636346fe824b0b7200042fe8ef301c600cc0df80390b4207d420b81ff0cf5024e0078f231de636346fe80e3006606fc00480011d7a23544cf84b50b5a1a1478f81ad1e4e084c10e8856801f06fc00781af017d01b600080390c06165403684010466191a036cef301c600cc0048ddb251201b47da82bd0f721edc20b87610ed2085c54a8092817f3bcc6fe8f27000216546c680e3006646b40048d111a1e3af455081c90b5e1e947cd8f1f035a1d8c3b887b50426085c14081c70c064184323852908020fc46ed826300da0c3416d80bf017a438c03e86550dee2eb20e3c0011dae071c03884010531003e6c68dfd037e003c75e81ed049600e67538ef301c6002476b8ab5256a09e42aa8038801f16c400085fd0b2a3bcc6c68dfd01c600cc0df800f024e06640bf827d0afa026414341998b6200042fe8ef300123b5c0e3828304262ad4143817b03310a0e0d685592569003e77985b1000217f42ca8d8d01c600cc0df91ad001209ec141817f04fa0a1c7e8852908020fec00780d90f0a221a13ec0090002084c11681ad04f23a9c2a9827c85073bcc0df8001038e07d420082828607046c26c911483bb00043018d690c8e077475342bd80da2ae47da41f59de600240008ed700e202fc3b787b504f2) (q (ReplayFast.packedGroup 6 0x2cb4539895921cd096612c80491b06207c3bb80b104fe0c4485d80af064a40847c78b2f1d1e29d489e8267159109fe6c18815200604bc0588517061e273a12cc04917ae036485d80af024a09fc09d83251b06205480188130ffe02c429c8517056e060414a8653014218743e68259070e2ce42118b4284ff360c409812f0162273c4e590bb17ae02bc17289c4809304bc058827f139a0c245a98125064a0adc7c78a73009209d41898305015e2cdc31e8f7f06a109fe13f80b1061109fe18580b1062209fa189c04904ea2612188cd83102a400c28b830f84b20282185c12f0162360c40a9003137e272c8708cb50d6e0d444e1430983f2028213fcd83102a400c26c8b1716ae15fc8708217167109667b28fe08067108401942298d6e07fa0fcc1250642126429c84e1056e408415d884d1fb907ce08483c2825f02c41a2812e83171adc99d8b1a825f04bc05890f501e504be87a80b1072a136429d8009164a1bc40ff86b704522c7a079c009071902c609780f321e602c436789bb04b201c429d80091266049419a87ed04fe26f2079c2590a76002407987ed09fa1fd45af40f38162096429d8009031604cc6c188152006204c3e585170de64b6487080830d6e1c543088c97054d02c60798069016103ce079812f8276096429d87ec81e7002412c803d00e214ec0798b65025e360c40a90030012096428b853b16c63f8435b822916bd03ce6c188151fd6096429d81f90fda1b54079412f8d9e1fb427e907881633e3c058800904b200f429d87ed025e360c40a8feb160207ca058c33504b20024058853b031503ce2708718816314ec0048259007a360c40a81592006145c3f6901509fa02c435b80f300050c1e14682b6860b3cfc783830481e70aac1538f7d01e50c0635b8300860b115c7704301850a0a9a095c1331eea1bcc38a812b0595014628e805085fb10fc57a42fb8bb617da0f8c0411e4505de0bb81f085f301c41ec40ef80e203ba08ec0410239078e0f1848c818f139c4964005818e001217bc07108b90bd6038834e815b028405642ef80e242e216bc07120750a9e03882a6855701c415542a580e20a92151c07105450b360388308858f01c418542a980e20c1214ec407091d01fe2bd807e853701c47cf429980e230ba143c0711345076e02081da829725b40a5427fa4c218aa13eccd3101d08be022822e84f713b4278427180823bca136c707236d095e0388257055509660388c7283f717bc3284071801201c417e804103f643cc5d141fb801207ea11bc3dd04b107ee0fd807105ee0bf411b41fb80e20bf4180803d1b0620547ef8feb03f30a6c00141f3a1e6000a044c53524fa20c423a86c9019a132427c8509021e2f8c79d40718082022416381f3011201c405e827083e7002404480bd0a2e07cc51f910516c60bd48738e4d03f107ce04480bd0082062e3f684fd0fea2e9a091c639013e12043324089817a0024044804104f50226004807102460bbc044826c83130024520412383160226004808905ea0bbc01e81f30246360c40a8feb02b2062412c818313b1062612c8a34811307cc0918089031201c40fd827d144e274408d84d9222a04c487180af016e3d14187917b16b909f617d89b3141604c408d84d91e8a445456680af016e45ec56741fb824607cc109830700820a720f9c123008207cc177816b05ea00f4378818909b2360c13e81ff102620540bf82cd05ae299c35b8f7102b2000c13f8a35226602bc0fd81d1029509fe99d800283e707cc0918089046e0bec5058fdf21c607a463c41f384260a1a0c5c08900e23f7c5bb412380123f7c04480a104fd0226004807101120be426c8299031232fc5d486b70316138409140898a2a0be414c80892206062426c80ad197e1adc27093cd024740840f98f8b09550226004812300e20be426c808913c615fc5cb818ba79a2ea2044c00900e2048c17c829909b2062406d82a90de61454295867d1b064b6465f8ba91026205480193cd0e2a2e5c2c4861501120f7c02884970d7221243df818a82470a6418881892042136465f86b70266048c27084ab279a3e2c0f943118a2a062417c829909b24aec40a9003267e184440987cb0de601040928cd3066a1fb403f880f056e04bc04d8c9685f338dc15482fb067a4c52176c2130b06432c25742c393161c74738421b843610ac61f42bd8b721a9a157c4810d4a1a9c2e989148553136495d8815200634ac7ef8002853b05a471b429985860a1e05e830684fb14546c1819b1d0506260c480bd04f90a0e0048a3a84fb0104004827b9fbe2e8a138c009176506260c480bd00123f7c5d3418984f602f40c4827105ea00245b04271817a09c4183828909b21bc40ff86b721a6420a0c4c0bd1fbe00240c4427b84e209ec13e8fdf0012360c5af881505ea400c17c803c84ff405c5af427d85de0bec6c18815200600cc17c8259159909ee13886f104fa0c4413d427d817a09f2138c07104e200245d882ef16f60bec1108b0284e30024038827f050609c4177827884e301c4138428385f60bd45b2427f80e209f417d821c84fb3f7c0c4427b8a2a136495d8c6f0a86205480d900327f21cea13ccb7b15b2186c6c1881520060564388821716d509c65b2826d85ea00f46c1881502b22e5c12cd3cd0005095e36a80a0844304cc37984d925be) (ReplayFast.packedGroup 6 0x3400d80a3044101fe07a800d0036028c03f822100fe018407a800d0036028c2b985650c8a191c10b816902e703d401e800d0aca3a340d1858280ff018407a800d0036028c01e80d90a6a0d842b9849b003e159400a93a7183a07a403f86450c8e0bcc37e852906a6085c0b941e9802a007c07a801b001a30742b291e3034501fe006801b0146087c0208169095d018607a800d0036028c01e80d906c215cc1af8565002a07a4663866f00fe0184538847102d212849d389e704060bd43258c6103461c9a110c0f5007a00342b2821b058a01c40d1421f9b6a00f210dc21f048600f210bc0d906ba0d849e341e981b2119c3378a7082ef08cc847417586560b5a036c487267100f60bb8009007a05d4004803d00da00240f48e37007905de00481768407092421b41f986320b320f9c2d704963fd20bbc031007902d610680b482b300245c8413f801224e207fc0091181030600489fe806b232c7154031910200c444080ff242e03fc18b80c1006a45e48ac84e121de3f5a01ac1f301fe030401a82fb01ea464c18b8355069e4984873853b0142138425c80431fba1bb4478813f09f213ec29283bf15ca192400682b50afa0b3c3078f590ce604040bb841c818303fc01a80f521ce0c5c1a780c106a903fe07a8317069e01c41188159006a07cc9eb80f521ce14ec05084e10972074471980fe82b303d48f1823123c60c5c01a81f301ea439c05084e114e605643248c451fb61bba0f9c00f23ed070e07a82cd1a5900d601a80a08183070c060821a83ab07cc1e4415986aa0b0c08181d8808741dc0ea40358932138401a8fdf204238cc0ac8539064204940fc84d30576010c5eb839882b300d47ee8fdf01ea13848bc8ecf09720744385853b0062056452f831724c238dc47c81d902d2099407e814a82b31c2c01880351fba3f7c07a84e122f23b3c25c8e3303a214ec07fc31724c238dc47c816904ca15f40a5820f01f2086a01ac00f1fbe00d451080f5141203fc35b874f20a503fe30d895d0766149407f8a4d0406024422a827a806b3f7c07a8035158a3f7c4ae8d83102a2d5480181591fd2085c59a40359fbe00d409882030c362574110852507661adc3a78710844303fc59c403592ba03d45648d83102a400c99e80f51b06205438584e10766149455e927108aa00d210ec12306ed02ee04f85250175080636085cc83cb033446640f5910203d20e0c5050a0216cc56541998d123bb20c3c041235903d68d6807105e2257407a418586e602820a4c30121c101263d8804881eb00c404240f3801e0212061c50b09fa103411c840a817b030c05e938907c5030e05e8d65038235aa05ecd7d27123a4a018c0a100da030c01880bd162902e638886b7006b00d425540318172030c58b80310186066407940318172030c58b8031018602e45858b130067115401940b98062030c07980a1040201c4098800f0a2e14ec26c8d830236205488a8feb015e349405c816881e702f407940c38062030c07a910517ce04cc0a48f4513f1052607a80c30062441409980a10a2e13646c1811b102a2d5c88a8feb040202bc05cc6d509c2050c12b8083095613a46bf810c806302e44ae8030818f04c428b86f1265207940ff885b10c612cc7b88a61268a0522018c0c7006202e458a40c7806202e40508525162e1bc41d984d9045100c60639105006202e410e8b568063031c05c8031014213840c3813101b6003c7ed8185044212cc26b8789102a468c0a48f41061a02bc3d18bd122f6157a063c0c7017203ce0078a12818f02e406380f28443400c4a990e08173003c018853b01b605a405c403180620876050806d9fbe2572018c06d006106161498cbe80db01b40508185220a06647ef8b148333441409885170de23d2c18682f50142138481086e916121adc26b81fe830b028400780f51fbe284a07ac0a101863f7c07940c38142138437486b70e9e4382018c03100db02840368185162d01b605080c7279a2d5a018c031220a028403693cd162901b6018910503322c4c05091050a4a01b47ed8b0880db145c29e88152006028499e83b2806301b400780f51322003c51780a109b2360c40b87f314261b542528a2908b6138436a83790062228444f81f5070e0e2430e8a2b018621a207ac0a1018e4f3407940c789b2085c65f40bb86da1294063847b0d821042036c06d017609e45be40bb80da02ec873821d160502ee036823716ae0874110406d801e14ec0cc806d0e4a02848828b131fb6441458a80f5161101b6007806d146228bc07f8a0a80db0664007853b0e4a066405d806d01e503d6378861b09b203d20c5c2450486065c7ea415b87f2445a09ac38b00e2065c0ca88f90afa08bc104825d048606e4856412f80e229aa095c0250555011618c8ff505ae06ec12591f90492083c022904081e7003c51140bb801e288205cc0711a4902c6227926c809301c445d400f8162012405c800f0012360c40a90031fd6204c3e5812f138214ec0b88517024a0ce4573900f02b6094458382c1007a43ac59282a9273a04aa024c00f001202c4593800f001202c409789c10a7605c480780f300122c1c6c188152006136428b8b251fc215fc0c58002801f02c409a80bb04b2012409780b1139a2d5c6c1881f0eee204c85d8bd7015e2d04225800f16a60c948108f8f1d1e))))) (q (q (q (ReplayFast.packedGroup 6 0xce270803102ca00240388b27164a1bc400c807f00662c6c05d85251632135c89481fe84b7002411780710416096c12e9105164d0976821822f0551096e0388009160e08be17c80f48417003c0edc07103b601c40208031143d076e0048a148247002458340ef8c120842065c21102760b3a040c08119b6006c00780ef0196048c23483d320d2000478f84a91e461a3c7794123801243d466d8081001e03bc0bd80c9000200940928335000208bc0ed810900aa045478f40cba1ea336c040801b0012003c5d680cb01de3c9a065c64f0caa032c5cd40818102048c10541b18a520c640cf829b00c233ea040c0810776120406483bf02f6092c12d825d04aa0b3c0ed84fd0a1606c418c83b70815096e04b8139265d0206240817b01920efc0408017027209fa040c3bb0cc602040648211066a096a040c48101920efc0bd813b0662020416743c98bd61a8a1ddc48101920efc7c783ba877f00a4012810c87770edc0cf859b0d450ede2d0819f06210ece971824080370ecc018801a8767002459180091fbe2e921d8c289054d084e10989ac8753084c1d8421d84263a5a01ec21d00790c06180803c817702ec01e40438426010a024c0490079030e061803c85f70bec01e4135826a00f207ac0f500790e9e109915a8113084c0444123824600f21ccc21321b10e5610986ba8133084c04c40e5842603921c9c2130b210b9610982e485bb0b7401e438d9d6600f21c5d29d00790b06160803c86ff084c330437b84262c121bbc94700790dc610988c6800b084c00242f785ee00f21b6c21313d90da6109855686cf084c5e14361842646e211ac213046901f6109807c86bf084c830435d8426234a1adc213219509e613c803c86ab084c3a8435390ba00f21a8c21310ad0d3e10987c0869b084c83b434b84263b3a12cc25900790d161099374867b084c1df43399a6600f2196ccdd00790ca61098eda864f084c7654325989200f2191c2130ed90c861098aa4863f084c8cb431b842649fa18cc2131ef90c5e1098f78862b18b401e4195832a00f20d1c213034508ae115803c846708cc01e422d845a00f2104c2090079081e103803c831b063401e419d842606720cfc213033d0c4e313803c862318e401e42c784261922120c2130c9502ae10980aa8423084c108423d848200f20e1c63f0079065e319803c8317065c01e4185847a00f20c1c2130c89059610982c6812b025401e409b813600f20a4cc670f9e216c0a441578c8200f2096c1bb042d02a60048ba4813f027c01e4045831600f200dc1a7003601fc0b2804520fe27d2022c07f02ca03d401e80410116376c0548f53025a363483f804b179d006e03f81a7030a059400d89d502ca2244022401b81ea00f40b2818306360ea402080f5007a1c2c00d808b14963d4c6ed81571489060e5bd81830c2e29720c1c165008203d401e870b00362f940a281830efa3dc4899894b17e9061607a803d034e070c0c2808b15e6250a0c2c16513ee06144cc41c38636069e0d3865906260c440e141a786262de4099865901ea00f41888c030de64b7c0d38be0862719644bf8313008a0212189c31d0cb10c464408658861f4b1c01e430b9982332410a8c8a86133c7475082231dd50c167298e09044638c205ac23f0575003600680b4838300340e0421d801a0872180c00d082102ee00680ba80930034024418b801a062a17dc00d275d0bce006935e826b003409a42f1801a203a157c00d055d03de00680f685db003430542e5801a1612167c00d0b950b36006876a829700340a540dd801a0372164c00d22f90b0600687b084fb003413e42b5801a0dfa14ac00d06510a4e0068c3c850300344a2427f801a252213dc00d22fd09e6006838a84cf00343174265801a495212ec00d2245096600693c284af00344e94245801a1782121c00d213508fe0068868847300346234237801a4a4a118c00d1f7508be0068604845300342ee4221801a449210fc00d1595085e0069040840b00347f64203801a214a0fcc00d20d507a60068f6683b7003441f4173801a18ea0b4c00d0af90086006802082c73a8c2dd8eec82b7091410f4141840a00f2093c39b0be104565c08b85173611145d54035806a38fa06cc2811f7a173a05bc04120a9028e31b803c8033006400488e8811f05fc0bd90bf242a00f200ec23f13b600f200cc08f0146045417980f5007a007400c817d06aa0c841c9814102fe05ec00c82ed155212f40ad88c68147023c93080f503f1023e07a803d02fe05ec55a407f80fe028c510808f169a058c8058b46814701fc0478b4d0146272c5a3851f016e2cac9148f53059102de5a3808f169a0fd421c84dd01ea00f409880a31396022c1cd804b016e2cfc65181db166902de05b84271f09028e0478b4d1a9e2d1a047c00900622c8a03fc0091645018627d924e803f00340bf91b080370f74047861f0c9202a46ec401581ae059a006c0a30ae6159403f80f500c2191c94280d900fe03d400d80a30ae615940308647250a0884006801f002a30740cf92170345036607a82c30079018603080d908d215ec006801f03ca049a051ca6700c3018403fc35d0012253a030c0f5001a005400f801b00c2307403f8bd701b1018603085730aca03d40b4864510f601842b9856501ea05a4322800d0036028c0b9416981ea) (ReplayFast.packedGroup 6 0x1a9c18293f081eb1eb4301817f01ea49bc1ca88d5030f09044d3816881eb1a7c0fb80e5820a0392065c0cb030e00c2065c03306224a2455a87ad08120fe4312803101ea00cc6888ab527fe0bec16d80332512008c55a80770732032c72c418780660c449448ab50f5a0fe420493ff01ea100420386310c4a061c04e804d82e201320c3c03305322ad49ff82fb05b605fc9448077038a04f40c381e50d5907160198ab502fe0f74121866905123c7c7538d8d1e323c9c0e28ebc830f00cc55a928900ee1ab408880cb80662ad40bf928900ee03e4065816a81eb00cc07a9289156a30c417a40c1830e199c00480c086d700cc014825100390d561fe802b074d0d4e019801c86670ccc00d422b864208aa15fc03300120afc9f882c706d508960198224867f00cc76041a1806606820b6c03302da06d2193c03315690c2e019849d061605fc3018168808700cc29387f109860a1c0218c14860b00cc34d869f020a078e78c8ef31bfa3c8c79381e31b190b9e0198cfe85bb00cc78f41cd806607346f942cf806639420c0c0330b2e0b940c082e6854b00cc439426780660c120adc03302b500060198000842b00cc1ec42059c56384410a8e3e838305ac0408170823b14ec3338084816f085c14682a480830ff401583268033099c56d9007023a006427281870082081439480b70dca180c7e781c12742049443342058032047413382cf008208141c5800706f6056a102c6cb0032047413382cf15b6401c29184e5030e010429986030e364e8423f83f1040a0674053807d191a059a167cadb00ee0b3c1c586cb0c0610049d042cf95b613940208729016e10047e78369043d099e02082dc823b0064020811d04ce1b2c29186bf059e1394719411da7fe0cfc1d4835500820d4c0c282ab268204749f84353a7fe0cfc27286031f9e090219fc355008200740ad835300560cfa1a9c07727fe02aa19fc355189e0aac212835309120cfc4ce85df03020eda1a9c04106a6056a1aac4e5198a0d541a586e480df180c42c93ff00dd0f8630183e106be1baa1f0c59d03050e2e02085230715081684482048307180c0c143d987b23bca04cc62901321b3c14042bd82fe0af217cc2db05f106661f0868d03310f8678d868b1dd508967298e31044a369216fc50d0a06141c27e82df00f90ca6012832880d704cc03541a38052166c0d1407f806201fa1ecc3bf079b00cc6ed43bf844a0ba60198f2480e32e9c7ef8b24801b01c409d8331025e003417441218242134a1b3c03306ce086a17fc009151509ce1398275018105960bd817f003903ce20082c681a7002417f40c181a6270436a89e301e62784060899302920ec44e840f3a1e6034a060c0c10cce0592060c9e31a961ccc079405f80be2a0406043bb80520e9a1dbc2a300610e2e39683458dfa0d121a9d3ff27e106960b881a4845f08bc4d041b1805206c21a4c007033d0d1e0078a8a867f1224354433b9dd235d477688a51d690cae30485fd003902860508b5e85f700cc68741b983720bea0f6c1ed06410c7618e80711a1d0c7618e938109810c760198894863700cc635406f80de090218bc0332511055676981551dd50c0e152803085570aac018419b8336355206ac39701aa10c217cc3450a1d0b7616e8ab485d710049f842e180ee0e62018c031040300cc8d641d18d3e056a0a5c0af060500c60048031029501360198e58806300c400490ab0a3e2c7a018c009163200c49ff8b1b011a012c1a48b1e80630024018804d02972c840078a150f922c9c882812305c2080418180af03a2052a170c00900622c7a026c2e126ce0132170c2e1006214ec007816a85c31f2404242dd90e6483c569404d80122704018c04d0062021212ec57904b902d693080b4801b05fc0064049801601220a9c07102a50b162ed89ae83e70cac0f940eb8d6603aa01fc17d007d08f6162823c830b48540c2418183021ac40b440dd8daa03720a5c32b029509f6092827c84cf139402080b70e52434437c8266859f099c10f872c857b159c0bd85750482276a154c0db00120cfa150c21b06c200720a9c153062d08767cc821d0636103a14dc213062e158461942898b6a0af2075c2e10541039e12786a281c3322c6828223199102ee05d80e11b2e03ac6f440e181ce038213fc7c51c6a37b40718d5284bb085c13540d788e219bc06b81fe82a70a240a9425b9b1635d41118d5c845f2a0c2298a8481af035c238866f15b64ffc35286a70c06165412040d781ae033407a81671249082e1ad822c83ff10d421984c523d900fe039803f0041076e11882ea82cb003c4ee41438d063cda032c39b00c9031e1ff8da8817738d46d380df1bd900f633e8009007902e60048114807b4c142248b8c806700cc0208071067600cc038822f063a0212019c20b006201c4004803d164a02e459380331382031c09886b71e8a2c6c99d8b1e806700c4020800f02d600cc05ccff704b502c680184550c3202e2019c033007b43cc004803100e22c7a019c071001200c458f8071001200c45928b270de205940198071001200c400781db09c204c428b825b0a5600f458d80b116324a342438b1d087a0f4488c8c71153d02c609885170736135c058844f03fe20542a286b71fd618440a1808309563e2c1c5403d803200f41a980bb05ba2c741b183471631)) (q (ReplayFast.packedGroup 6 0x17c5198051010640d40434083840201449ff8b7f011a2e240418b5912861adc8438b828107080404980ae80cf08045c380830402017c51989d700a2199c7c780150552019c1398342815f0c3c58c40938402014408e808313ae022c04993ff08cd024e10082bf279a2e0a041c20100a2017c9f38a3280bf08045c480510262199c2728b8b0de22c6402f92df16fe4ffc0a48b8707c22d6202fc20100a2199c5c58201061e05245ac405184020794049805101062d6402f820121c6441418690a71715020e100805121d22c62028c05104022e2402f8d83102a2c648018ff71716118c1d8405184022e240f2816b00be13642958b5907de4c7c6c18b831026205458c80511fd63dd41ef93cd16fd017e1008009170900be1008170802b0024100801505fe0d1c4ff90e3061a00bc8e982011b06204c7b889ff21c60c34098805f14ca0b5c1878153202607cc68c402f8402005417f8a87010610e41a389ff0a2e04c401789a10296080400a834702d627fc09882ff0a2e02fc08740838402005417f834713fe145c0988a87005e26840b584d90e1e3f2418688131ee244cc05780b11506020c06c8a850e6e193c3a3805f029a0ce206cc4811dfe0362041c201150e02c400a834713fe0bfc0b5865f01062a1454493cd14c90366100851722aa0d8c4dc8a88810708047e488131ee244cc057851702622a1c01789a107ba03fc2458083021d02c61008015068e27fc17f8fc910263dc489980af102a145c098802f134205ac27380d90cbe037423d8a8501fe020c08583b9151202c48a98a8e81ff08049098a8921e62a3a06ec201002a0d1c0b581c481b30e6c33e84870bd2397c06c8e34805f046c225924b236500561008015001203744d0802f150e11c4810832f00ce08bc6c9402f8402002406e89a1005e0cbc03382ba805f0804004801527fe03741b98a6501fe138c2418a890a3e1934017816702be04ec006833104da1c1412281b30d46046447c41b387660c3a0afc20100122a2400a848327fe2a1406e89a108820f441b98a8f091a14bc0dc844300a2471200ac20100120dcc547848d0cbe0de400a846b08ee2a1c1ac8a84802b08041b9848d06f200245478a650cbe1bc406e89a101fe0054543844d06b219542588a850a4242340b38125066a194c15b830703660c0200ac20106f203740af908d002a3d720afc20106e60024547865f01ba26840af8a8486f3080400480dd00ce268419782ba86e708040048372845f080454189a108be08bc9ff8a8c81bb080400480dd06e743cc54440dd8402123400480ff151e123c290847f0a9e058453289ff151213741bc837301ba29da1f0c1750c360f84174448f84020024542820100122a241008009151e0fd4100848d00121214239848915062a1c400865e891b08040048667152111f634f842a88eb0f8c1a183a108510abe011802502b5079610081e483cf13f409d807c82db08040b581b480d308040ad863102fe4ffc37f81e7055e01a40b640e9848203a41e6442b88560aec1d082dc809b0804026445d84021172234c20100124bfa05cc2010171064618b85a503220e4c0004191840211a40c882870b4a115c10a81830a521c6c17d807d0402003422e4469867a0094000440b81960a2612082890815119e9f883cc88c318340a7419989a216f2019c03303310af601982bc813300cc04c445d806643220b2c03302c9038601980e082ab00cc0aa433b80660cea195c0330655069601981a4836b00cc0da41d18066074201bc033006d096e019825a854300cc15041db8066076a1b6c03306d90dd60198374861300cc18441638066058a047c033011d0116019804484db00cc13640a78066029a0c7c033031d116e01989bc88af00cc569437780660dda10dc03304351156019893e88a700cc3f0444f8066309a224c0330f55111e0198c0a830b00cc0c24443806633f221ec0331bad10de0198dd2885b00cc6fa442b80663c62214c0331dd1109e019872e884b00cc394442380661cb2210c0331a11107e0198ef0882300cc72a440b80663a9a204c0331d3d0ffe0198e0887f300cc72043f3806633221f7c03318d10fb60198d0c87d700cc63643e980663bb21f3c0331cad0f960198eb487c700cc77543d9806637521d4c0331a790e9e0198da4873300cc718438b806635421bdc0331e110d0e0198d74862300cc6fc42e380660b8a182c0331da50c0e0198e1e85eb00cc6b842db806637aa16cc0331d790aee0198d8c852700cc6fe428984460ba2131c033068509060198ef283cb003c5c241e38012003c5cd41c58066393a00ec327003906e60048a7683670aec14581b881f700cc79340f5855a0eda072c0331c85007601981570039032e01980cb04024a2455a807701ea03940558395005602f407d8c4f00122a2207dc03301ca4a240658ab5072a02f49f8818701ea08040d9810701f607120d9c6a705ba19bc0d941c580664a240658ab5072a01dc055802b27e20c1408841878066032c55a86030b2a090434c80e525121eb40bf93f10526061a0d9c009257d061e019830305b2118413140e580664a2455a87ad0c0605fc06580e50b2a16d40c3803081cb00cc55a824904964a2406586a701ca078c14e8487008103d60199289156a1eb4301817f019600c407a8249049606cc0c3859f0b2a) (q (ReplayFast.packedGroup 6 0x3a4174410185d20f8c184821919420c12074c0011ea6138c9aa80d280d301dc00180e900d210ac205810100a1044e1a1821905e9040607f921d0641029e028800304b60c2405383a50d56058a03bc077090203a6001840b19420a9203bc003020e03a408080ab00ee066a074c0030052099a053c25b05d2045423a4003842a000c22b402d89f617fc10f83b2800703a43018003022605cc07f810d0b3e092403d80c52742060c1ad8345014e00b409d82990699029e18e80a6805b023c7d2813b005a08c20b9c11301d2000423f8d69062d044e00180e90226121c0ed805108163e2c06b4113821a094435340038576165430180e9011e000c0288113021a092403d835b038e06041af85ef0bb205cc12e819d017a00520c0c00300a203a43018113021a01ec1ad80c5011e09240e382b5049a0c5c2ea85ed048a08740c0826a838f165430193a10bda090416c81cb0029044e2ca869f08f64e82001c5950c0603a4001810d0d3e4e84080c47f0001000e08080e90736000c08980c902d60e6c30181e127fe09b40e341018b2a180c08080d7274104061cd80030c0604049ff81e195b60d7a080c39b000603a408980c902d5000e074807b06b61654301808f0d3e04041af93a10a520d1423f83f1000606441cc8269002a08e42ed86b505be0fac12140e9809a03a40f042018a520d1421341e181160ea20edc3fb0d3e078209fc0db01fe04fc9f8840105d2096c10c81da83eb0ba412d8219266a0bd209fc0db01fe07d4000820100e608142008f5305d201441118361027d081606d93f0840307d400080e301b610b418883a300a23d4c9f841f581b603fc0f081f3809a090415d840b01c60eec14941e188f20dd402840ef868603bc1f441db83520bd20b3c02f044901be037822c80ff01fc13a827702cd05e608780bb0099042e0858179009906b623082048287050c3468681083d050e0a183e2834f0b3c0f080e482a7077c072413f84b6058c1d18408822b0c2411183a1081103be1d1842881af11f41ba40c1871e0142026c0c10099034619680148167138c02840a9a71a0142052c01b014a02a485340a5814a0344059801a81530cdc00d40a5801201fc054808301de04c42988145014a06b428c801b0cce1b5408a81a702d60ba492983ef07ce1c3406b40ef866603ba08ac4e10daa2a8c68540ef835a020c052801b01de199c37981310a62051428c81a702d6340426c931f07de035e409881510163fac95640d18012054a067c6670035020e03f93cd0151000e004808300a2006c33c8115003619e40ed86750ce204fc03f8389034e135c9b188170fe60f7410b81f50005020e00d80cf010605ac20840cf834e014426b8009034e4d8c40a801b0c9e3d5407790030e821bdc0d690e10d6e4cec05440a5801207ca031c0d7014a018c1a940a5814a018c06b821a814b4ffc23880cf09f200a489580d10149078e10081e2808708040214071840201c2035c20100d5034e10080d2834b08040d2428384020a0a054c201015104fe100813e807b080401e41238402048a08ac201022905661008158831308040c441ad840206b2139c2010bcd089e1008226826f080409b426d84021faa117c2012309084e100892a8407080445141ff840224d20b5c20102d505be100816e83f708045cb41f984022e320fbc201146907ce1008b9283cf080449341e584022e620eec2011639076e1008b9c839f08045d041c1840228da0dcc201173506ce1008ba8834308045d14171840224ba0b6c201173d059e1008a6482bf08045904153840228f20a8c2011471051e1008a4081df08045b040a5819a0292031c0cf23e6018c34c8471232a01449ff83f506fa10aa031d1f30bd611c48f9869903fe4ffc5e0815101fa13e42178397232a018c01280ee819f08042388549098a033c418814682a315442a784c510f905360be817b0277073c0fb801482370a440ed40ef81ae061205fc0bf00a101a69ff80690a0e140c28680ef080e046c0c281e702d9046e18c85eb0cda1bb2077c14d27fe03bc100815b03820892077c06927fe0ff40a886a504020d4c03a80ef0276046a0a8c06900ea00ac3568201063201a403a83fd029605349ff83c90cc605441098251027a070456e4151840205349ff81c1029d05363e8806882970594203808e823705ac13340e1847e0c1a034c14b00d20384100834d063a0a1c7d240e180d2038408d40698296032c0a5840307f601a40a681510bd64d620a8c50102a23e240bd866d22b238cc101415180ba07ea0a6d3ff0099052e070821480d3038418c806907f6056a034c0e1063201a408dc44905860bec7d240eb89ce27aa034c0e106320614335863500d203ac1db40e181c2101c1fe8405023605ec2d383190296053410f81e903f2140428283c90ba23f14722414d8cd2046c18c85d707fa101c351414b8cda046e070840707fa0aac2d182ab0d5e05941a9807705ca23e42e986a281c3101c08d831d01c1046e20383f7080a143c1008287069a111a08cc2170dd503fe0d080dd878e014206cc4f90a12108a05fce691cca0e7c72e40b1a11a0142057c1dd087e110a049c2010fd9021e100844508762e4a041c20106ae412c0a840678c320ba200cc4e5218e0062028c00900a1017e100816680a30144333853b010a014483f80670402) (ReplayFast.packedGroup 6 0x17c00f8d69000e144200fc029000a000400e8329004a1bf400c8017001a017c18d801f0532000c31a83f1032244e415340298002007486e8328802f006422b40078c4618d4000801d06521684012819f0dfa0064047800300ae005c003820d08da0f6a00fc001003a0ca42d08025033e1bf400c8005009a2b6c014805100ae00bc00f8007017500a656d839b003a000401283290dfa0064002804d0eb600340b780ba803b0c5c00cc001000a0b840008019005218d400e83290132183200fc02f0069006600293f0802f083405f8020800f180c03d801f049a04bc1084005800a03a418b8001000e00140848ada800f001c002816b08ae43ac04080aa800f006400b800702b6018407540178032056c021800500a23e2c073803d01c601a2003c0430032086c0ad8165000a000c2138345000e014c073801700a200f4034859b043e176c0cf403d873e01da00bc0190436000c2138345000e1be437d815b02ca00f400b406180ba000201ec59b0452067a00bc0050032086c22d8003084e0d1400384e702ca056c0218053002e121456d401783aa134400b81090001005e10d8017000e059420e803d014a05ac351824f04f5014e37c86fb0b4e0e0418c821f045201740db40438032056c00280030086109c37b866b010211fc0b5404381b2056c00184131c3202da00cc0e9000b001400c814e807b033c68b803c8033001402180191942099a00cc001000a00641448043013a025c0b28105064606c4132805d03d6053c24f82890362064c14c816500060d1410082ef01961b1c05b829b0d2a04bc1668117049e066200cc043013a001404b805300320802029c043000a000c1a98367069a109c06b806080330cf413340058086000403e80970c6a02241ad8345000a127c09e83eb1f8100160418097020a014c1328295002a001402a8269003202e41f140bf8532127c09e82f9025d022603e8043012e000411a8053003a1834132811f1576117203ec043000204140118177064e1684306805d06464a9c05f405380520dc2021c225036a014c18d80430069014e14c83290001010e02181b500061bf4000820d0b42023c01283930652014c1328231051e04bc229810f018e35a40448c368087180c0da85a1011e000c03e80430df21c6c14040eb8d9e0d2a065c29f067902de7c486db069900a60bd817f0039000e01485270a52032c88f80b701d603b4001805100d20e7c073c437077e10a2034c3e9077e10f2001c529016e032c01480eb000201a427c852301da089407e821b087213f402e800302d6330c0ae803d01ce0292076c0290a52032c00080691942040c0a740eb8196038e191800080d300a4294852327e2059a014c0cb0a5200a405584568053032c2d08529016e148c27c802906fe01a421c80a506a210cc01e40cb816e148c29484f901c603ac076831701f2032c052803d1986033a076d3f1062d03ae291852901d64fc40d240eb81c6056c074c1030001038e13380b70872148c29480cb062e0c9c9f88395014a233c01e40cf80a211a42288158816f14a405b80cf27e1035e0828000819f000408282dc816f14a410a8457062e02ae0348d6880ef1074084807680e30024038406d99ca01b40ba40a7835e063403a8259058a02da03cc46b00a101d6104801a80e7051410990e3061a0774110827302ea3fd4036c3b1041e04b2034c0690d9e00c2034c4250146102c034845701ee1b9a034d20f20de1832021c20b069208b2020c16903d2046a01bc009031243dc0fd401b8ae215a42b0857505e60d4c01b832b04760614020825f04c206bc0218023255e0acc37685690aea15c41a9827900360b040c28023255e00540208601065615840f785f108660ed403484d30a6600f475840698ad215d42b8835304f201b400d4043830a008c95782b306a615a42b0830b131a03d42699219030a008c95786ec80832f0411a8314806f281c016c1d9002900ae7308e630d0638d2001c4d1098e0c6419183c28003000c02080010056101c14e859f070a126426f8371015605dc03a8079008600dc2668391075e00b41a784a30dd5010e1638369043e010a01bc0030082000420393f1053a0e1426f80370f1e0b4419080ca806f000c0208001053a101c24381f2800301a401b800080db0fcc17388990d0e108201ec03d02b210fc00481b8806f01a401b8041000601b4083900701e501b62728041006e01a436f9355058d01a601b804101ae01b402840378082000c0268069006e03fc0398361030e0004001806927e2029c23a8f5300a1029e026826f019d01a602082eb000501060208003051200a4034831e808301040718003051203a40f680ef00a2029c034804d031e03ac23b802e81d701a49f8800281c7029c034800307fa4fc2020c003051203a40f680a700d2013409f835507fa01040e680e303e903a60018289014e01a402693f103520f741fe80e9064217bc174811300d20134025805081d3000c09f833a814f01a402682e9000600dc03980a706c20c7c150825b00560dac0768429083e21d412487e3017a163c1f240a79b2604a41bd406985d2000c03b806901d202940a18033014e02740808599274a101407587f503460d4c11b9064820301dc074842b00a1029e03480a501d2014403b82e90006029c0808f8b0d1a11d2074c07700d2)))) (q (q (ReplayFast.packedGroup 6 0x7e04f8141043618440c282f706ee023c169840d018601341e783d7003e0e74147864f004206f405f825e8023003c9e9801d00220012003c00f000a007401d80070142031c008c00f27fe029405680390021001e003800f0a4202cc001809f01a6009c03d814b013e0ddc12b80770065009e04182d3081a0374022850b07aa0184006c44f04ad001e0078003013e4ffc05280d3001a103c02b8006802300240d9400d8132000c18a81c3013e006c047805300b602e400780b3000a0074299800d00de00441188041265e0114010849f0241004600793ff014a002405080c70cce06cc01c8150801b0264038851d0c22000c04f801d001206140fe8141014201ac379871510b61f2c16582850545000e00793ff014a148406980050036000c00080710176186c1748011088a0032008c003067e01bc0aa4005801e4f4c0078009006200ec00780cf00c60324052802900220004002809f0136009c027802f1b250046064800f019e004405980c123da10c2008c01b0176023c0df800f00c6029406480cf003a17140218025008e019400880d50572142428586070c9e19dc02680490c22056c0c5812703e101360478325003e0a440b440498012028401780ad0d2201344204047801e018c01280a50b8a136c023801d0012065415781850282028401780ad009210d41c383ab0fde013663381b2809306fc33b824b0152075a021c5211ed20f4c8938064805303240078063019e00ec00d801501a2016405d805d0086148499083d3222200a420681c30111010e00e8025071a0284056800f001206cc56d814900e100be22880f0804f02cc06080da8037003c00d900700e1006e007802701a6006c017403b8cce003a017c00f27a603c200dc00f004e033400c80cf003600b6052800f0012079433388010365006e007802701a6033400d800f0a3e13743858025014a063403a864300cd009e1d6800e804b02dc04e4023801e01f40a68034803b003c013802d003a029466280d900fa254200ec00f0cce00b4013907f00e2405c0508133001208bc0928cd30b864f4c19a827d0ca60094011812b042e082411e8315003900b6062800e804f00040928cd3004e00540ec8195005d009e000812519a6029a007c027001e1172013c043050600240ff8027005e057a013c009004e00040218283005a06540af402d9f1e00b2013c0430506002419a8093026e13f409c803b004e435c0d0403b824a002419a81ff059200ec05a4043828a1172018c53b0cce02140268213006201b405040318cce073c37880430382031401880a5042604cc24985c303f200bc19a81250ca60c1c02440438cce073c1098043009b41fc0b640318062013402880cd07ea0792026c04d00a306e40f180730381013610980350096079436a915901b20aea021c06d007f052405040358062139400b807d0d521a9c2fe8669023100ce02280508037005439e80e7003600d40df803f27020c8c2da802502fa08ac9cb8247040e0384019403f837e039c00d8035063600fc0268302807f4e0414c83230b6a166c0be828d05160ab41588135024e01a43cf403581ca0e62015c30f0141006e1cc80e70b6a00ac1a9859502fa06fc021803f01ae006c0b48185004600ec01a8055009a0a5c146802100fe025202ace1d03a6381201fc0e700560d4c2ca8185037e00d42da817d04a6037c00d82b102d20c1c14b807f013600fa021c0e700560d4c2ca8185037e00d42da817d03de1a7c052812704ea02040218095013613dc02a823f0e69015660381df18c900ae07385b5037e0924015810b02f2038c02a402b80564a7c055824b0466039c0f786a4805702ac125823301ce02940ec81ef00561a343438e6a81af09fc06b40ab81ce099c30181870155039e0d3839881cb054c1c5404d81be094c12a8035073206ec1fc80e505b6069c20881df03a617ec0d5838b07fe1ebc3d9859b0f861f4c073821b009a0e9a073c4110c1a07bc17481c50286106c32e855b0829037e22a82e30141013606f804d00aa1a7c09340e382b60744054c595024d00a623283d327fe00a43ba400d801a02a2063c00d07e902860508122818b031406340d18002034204ec09d05d100a62fe802881433f7c00480a0818f031c65d40db80a2332c04140d981b6229a02fc0db00bd0136087804c81af044402640818102013202dc05b0099017602e804c80a7014c026409f813e0132069c47f0099033e239804c819b122402640cb8212013202cc05900990326066804c818f032402640c582c2013205fc0c50099025604a804c8137026c02640bb8206013205cc0fd009900d60d68034816f000c06940ab80060d7a051c0030579027600182c68133000c0ab40978006028a044c39b070501461e5805081070f14028408188de014202dc05b00a101f62f4805080bb0174028407b86de014203bc5d900a101a61da805080c3178c0284057877a014202ac3c100a1014e02a8050808b0e44028404389ce014201ec57105d900ce0b28044805f0494178402980060d7200fc1410391007600480f10926028200cc051090a013200bc48300a1003623b8050800f00cc1744005821a0132001c0050006108c37e800706da0a92003c215000b00140268019000e005c301821100f6098a003c001003a0ca401286fd0032005c0068005009a) (ReplayFast.packedGroup 4 0x199c0fd900700e20c3c01f4001801e000400c83f5001e000400c8adb00e2199c0058003000a00740048023014a001c0a3835903ed001e00780050cce00040058023014a001c00481b3007200aa005c001001e006456d801d0036003c002800300e202ec0478001000e0064004830f014201ac01a80a5015e03c2003c00f0002000c01280a3006900060018005001e006c00380010176032c00580f109ba147c7f78c4f068216a2005c09108760f62003c0030022184400a8313032e025c0388227000e1a648cc800f019a001400e80090ba6234427d84fd001a01ac117852d0e2a0b741f680fb10b610644054007802200541898007001e06fc00580cd0d4e19a410b91ca8017004c005806502990056007801520fe01c200ac00f002a41ea008c0070006001400d80090022021c02782dd01960aea00ac003000a105c36a802d01e100460b280070036003c066899d0d4a198c00a815b0176004200ac18b02d2139401e401186a6092c05e4007802a06340018005001e006c00e800901a202ec065805902b60e3430880a100d6001c16a80110a4601c4379871501e20fb445f401191a2003a003c4dd0a3e4b8c2d48c4e8007003c3338005000e0e2400793ff014a1114001809f0a42034c00880a102820e3419282f7002a171400f8fdf0111)) (q (ReplayFast.packedGroup 2 0xdc8ff86f105fa1fda003c06300f2029422c81c48007000400e805f001e00242728003000e4ffc2a580a5006200340078001003a017c80380710cce002409883650015003600e800904060012005d3d30365001e001800903ce0016000804b003a017c05380d90715000e00e8009001e000402f80b103ee) (q (ReplayFast.packedGroup 1 0x160018001040a022c1e640038012000c7ef81710009000e0008003011a146c1ee801d00be003c00480070062199c803844107a201c40e28017014a) (ReplayFast.packedGroup 0 0x408e800e8003003c0008003000a4ffc052826f04e1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31603 : (runProg 6 (evenMask 217) (s31603,get4 s31603 0) p31603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h10 h12 h14 h16 h30 h64 h76 h78 h87 h88 h91 h92 h124 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u9 := (R u14 (R u12 (R u10 Z460 10) 12) 14)
  have u2 := (R u14 (R u12 (R u10 Z470 10) 12) 14)
  have u26 := (R u14 (R u12 (R u10 Z471 10) 12) 14)
  have u42 := (R u14 (R u12 (R u10 Z472 10) 12) 14)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31603 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1065 u23 23),Z5200,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1985,(R Z5862 u42 42),Z1985,Z1985⟩,⟨(R u113 Z2713 113),Z7159,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z244,(R Z4000 u26 26),Z244,Z244⟩,⟨(R Z1226 u23 23),Z5372,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2091,Z6300,Z2091,Z2091⟩,⟨Z2843,(R Z7414 u30 30),Z2843,Z2843⟩⟩,⟨⟨Z388,(R Z4456 u26 26),Z388,Z388⟩,⟨Z1563,Z5504,Z1563,Z1563⟩,⟨(R u109 Z2320 109),(R Z6580 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3145 109),(R Z7683 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4696,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1780,Z5754,Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,(R Z5243 u26 26),Z1107,Z1107⟩,⟨Z2017,Z6020,Z2017,Z2017⟩,⟨Z2757,(R Z7325 u16 16),Z2757,Z2757⟩⟩,⟨⟨Z292,Z4212,Z292,Z292⟩,⟨Z1351,Z5393,Z1351,Z1351⟩,⟨Z2195,(R Z6364 u92 92),Z2195,Z2195⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7455 u30 30),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4548,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1604 91),(R Z5612 u26 26),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2357 109),(R (R Z6649 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3202,(R Z7787 u30 30),Z3202,Z3202⟩⟩,⟨⟨Z933,Z4789,Z933,Z933⟩,⟨Z1850,Z5773,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z6919 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),Z5276,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2053,Z6096,Z2053,Z2053⟩,⟨Z2780,(R (R Z7344 u16 16) u30 30),Z2780,Z2780⟩⟩,⟨⟨(R u87 Z329 87),Z4274,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R (R Z1435 u26 26) u27 27) u60 60),(R (R Z5437 u26 26) u42 42),(R (R (R Z1435 u26 26) u27 27) u60 60),(R (R (R Z1435 u26 26) u27 27) u60 60)⟩,⟨(R u107 Z2226 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2975 124),(R Z7567 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z665 u78 78),Z4592,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5636 u26 26),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6730 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z990,(R Z4828 u26 26),Z990,Z990⟩,⟨Z1882,Z5798,Z1882,Z1882⟩,⟨Z2640,(R Z6962 u30 30),Z2640,Z2640⟩,Z3555⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3877,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5321 u42 42),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2069,(R Z6244 u16 16),Z2069,Z2069⟩,⟨Z2816,(R Z7384 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z357,Z4364,Z357,Z357⟩,⟨Z1510,(R Z5467 u42 42),Z1510,Z1510⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u43 Z3011 43),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z812,(R Z4673 u42 42),Z812,Z812⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5713,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),Z6788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3353⟩,⟨⟨Z1007,Z4866,Z1007,Z1007⟩,⟨Z1955,Z5828,Z1955,Z1955⟩,⟨Z2666,(R (R Z7026 u64 64) u128 128),Z2666,Z2666⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1072 87),(R Z5209 u26 26),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1989,(R Z5968 u16 16),Z1989,Z1989⟩,⟨(R u113 Z2720 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z256 14),Z4016,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u91 Z1281 91),(R Z5376 u42 42),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2095,(R Z6312 u92 92),Z2095,Z2095⟩,⟨Z2852,(R Z7423 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z397,(R Z4466 u26 26),Z397,Z397⟩,⟨(R Z1570 u78 78),(R Z5599 u26 26),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2325 109),(R Z6590 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3153,(R (R Z7735 u30 30) u92 92),Z3153,Z3153⟩⟩,⟨⟨(R Z906 u2 2),Z4716,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u43 Z1789 43),Z5759,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z6851 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1126,Z5259,Z1126,Z1126⟩,⟨Z2032,(R Z6037 u16 16),Z2032,Z2032⟩,⟨Z2768,(R Z7330 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R Z297 u78 78),Z4224,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5402,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R Z2204 u74 74),Z6384,(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7463,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u12 (R u10 Z579 10) 12),Z4560,(R u12 (R u10 Z579 10) 12),(R u12 (R u10 Z579 10) 12)⟩,⟨Z1608,(R (R Z5619 u26 26) u42 42),Z1608,Z1608⟩,⟨(R u109 Z2363 109),(R (R Z6669 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3206 u128 128),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4794,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1859,(R Z5778 u42 42),Z1859,Z1859⟩,⟨Z2575,(R Z6927 u16 16),Z2575,Z2575⟩,Z3510⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3842,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u87 Z1186 87),(R Z5286 u42 42),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2057,(R Z6108 u16 16),Z2057,Z2057⟩,⟨Z2784,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u87 Z334 87),(R Z4292 u42 42),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1490 u30 30),(R Z5442 u26 26),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2232 107),(R (R Z6458 u30 30) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2982,(R Z7574 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z746 u16 16),Z4608,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5641 u26 26) u42 42),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2482 u128 128),(R Z6764 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3317⟩,⟨⟨Z994,(R Z4833 u26 26),Z994,Z994⟩,⟨Z1887,(R Z5805 u42 42),Z1887,Z1887⟩,⟨(R Z2650 u60 60),(R (R Z6972 u88 88) u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3582⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3881,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1214,(R Z5344 u26 26),Z1214,Z1214⟩,⟨Z2079,(R (R Z6257 u16 16) u30 30),Z2079,Z2079⟩,⟨(R u87 Z2820 87),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z365,(R Z4430 u26 26),Z365,Z365⟩,⟨Z1516,Z5472,Z1516,Z1516⟩,⟨(R u45 Z2299 45),(R (R Z6534 u30 30) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128),(R (R Z7653 u30 30) u88 88),(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4677 u42 42),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R (R Z1755 u2 2) u42 42),(R Z5726 u42 42),(R (R Z1755 u2 2) u42 42),(R (R Z1755 u2 2) u42 42)⟩,⟨(R u113 Z2511 113),Z6801,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3373⟩,⟨⟨Z1012,(R Z4877 u42 42),Z1012,Z1012⟩,⟨Z1964,(R Z5838 u42 42),Z1964,Z1964⟩,⟨(R u124 Z2671 124),(R (R Z7056 u16 16) u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1093,Z5220,Z1093,Z1093⟩,⟨Z1993,(R Z5984 u88 88),Z1993,Z1993⟩,⟨Z2734,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u14 Z267 14),Z4034,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1287,Z5381,Z1287,Z1287⟩,⟨Z2099,Z6320,Z2099,Z2099⟩,⟨(R Z2861 u64 64),(R Z7428 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z404 u88 88),Z4520,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1576,(R Z5603 u26 26),Z1576,Z1576⟩,⟨Z2329,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2329,Z2329⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z923,Z4773,Z923,Z923⟩,⟨(R u107 Z1818 107),Z5763,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3467⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨Z1130,Z5266,Z1130,Z1130⟩,⟨Z2044,(R Z6056 u88 88),Z2044,Z2044⟩,⟨Z2772,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z304,(R Z4232 u42 42),Z304,Z304⟩,⟨(R u91 Z1400 91),(R Z5407 u42 42),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u43 Z2213 43),(R Z6404 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4567 u42 42),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u87 Z1612 87),(R (R Z5626 u26 26) u42 42),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6700 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3210 u128 128),(R (R Z7831 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u87 Z968 87),(R Z4800 u26 26),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1869,Z5785,Z1869,Z1869⟩,⟨(R u113 Z2602 113),(R Z6934 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3524⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3849,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u87 Z1190 87),(R Z5298 u42 42),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2061,(R Z6132 u92 92),Z2061,Z2061⟩,⟨Z2790,(R (R Z7365 u16 16) u30 30),Z2790,Z2790⟩⟩,⟨⟨(R u87 Z342 87),Z4332,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1498,(R Z5458 u42 42),Z1498,Z1498⟩,⟨(R u107 Z2239 107),(R Z6466 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2986 124),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z750,(R Z4625 u42 42),Z750,Z750⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5646 u26 26),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R Z2486 u128 128),(R (R Z6770 u16 16) u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3322⟩,⟨⟨Z999,Z4849,Z999,Z999⟩,⟨(R u45 Z1892 45),Z5813,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2654 u60 60),(R (R (R Z6981 u64 64) u88 88) u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1218,(R Z5348 u26 26),Z1218,Z1218⟩,⟨Z2083,(R Z6269 u16 16),Z2083,Z2083⟩,⟨(R u87 Z2828 87),(R Z7399 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4444 u26 26),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1547,Z5487,Z1547,Z1547⟩,⟨(R u45 Z2310 45),(R Z6560 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3108 45),(R (R Z7657 u30 30) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z4686 u42 42),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1770,(R Z5738 u42 42),Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R Z6809 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3388⟩,⟨⟨Z1031,(R Z4892 u42 42),Z1031,Z1031⟩,⟨Z1972,Z5843,Z1972,Z1972⟩,⟨Z2677,(R Z7098 u30 30),Z2677,Z2677⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1099,(R Z5239 u26 26),Z1099,Z1099⟩,⟨Z1999,(R Z5996 u30 30),Z1999,Z1999⟩,⟨Z2748,(R (R Z7320 u16 16) u88 88),Z2748,Z2748⟩⟩,⟨⟨Z283,Z4196,Z283,Z283⟩,⟨Z1305,Z5385,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6340,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R Z7445 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z512,(R Z4531 u42 42),Z512,Z512⟩,⟨(R u87 Z1600 87),(R Z5608 u26 26),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2337 45),Z6632,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z929,Z4780,Z929,Z929⟩,⟨Z1833,(R Z5768 u42 42),Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R Z6892 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R Z5271 u42 42),Z1140,Z1140⟩,⟨Z2049,(R Z6066 u30 30),Z2049,Z2049⟩,⟨Z2776,(R (R Z7339 u16 16) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z315,Z4248,Z315,Z315⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R Z5432 u26 26),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u43 Z2221 43),Z6428,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R (R Z2970 u26 26) u42 42) u60 60),(R (R (R Z7511 u64 64) u88 88) u128 128),(R (R (R Z2970 u26 26) u42 42) u60 60),(R (R (R Z2970 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u109 Z659 109),Z4574,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u91 Z1617 91),(R Z5631 u26 26),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6716,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z4809,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1876,Z5791,Z1876,Z1876⟩,⟨(R u113 Z2614 113),Z6942,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3547⟩⟩,⟨⟨⟨Z179,Z3868,Z179,Z179⟩,⟨(R u87 Z1194 87),Z5303,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2065,Z6156,Z2065,Z2065⟩,⟨Z2804,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z348,(R Z4346 u42 42),Z348,Z348⟩,⟨Z1503,Z5463,Z1503,Z1503⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6480 u88 88),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2990,Z7608,Z2990,Z2990⟩⟩,⟨⟨Z774,Z4636,Z774,Z774⟩,⟨Z1678,Z5708,Z1678,Z1678⟩,⟨(R u49 Z2495 49),Z6779,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3328⟩,⟨⟨Z1003,Z4860,Z1003,Z1003⟩,⟨(R u109 Z1931 109),(R Z5823 u42 42),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2662 124),(R Z7005 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3984,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1222 u23 23),Z5366,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2087,(R Z6284 u16 16),Z2087,Z2087⟩,⟨(R u87 Z2833 87),(R (R Z7410 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z381,(R (R Z4448 u26 26) u42 42),Z381,Z381⟩,⟨Z1554,(R Z5495 u42 42),Z1554,Z1554⟩,⟨(R u109 Z2315 109),(R Z6572 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3137 109),(R Z7673 u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4690 u42 42),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1775,Z5743,Z1775,Z1775⟩,⟨(R u113 Z2519 113),(R Z6822 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3432⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z4903,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1979,(R Z5855 u42 42),Z1979,Z1979⟩,⟨(R u49 Z2688 49),(R Z7140 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z3683,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,⟨(R Z1068 u23 23),Z5201,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1986,Z5864,Z1986,Z1986⟩,⟨(R u113 Z2714 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z4008,Z247,Z247⟩,⟨Z1227,Z5373,Z1227,Z1227⟩,⟨Z2092,(R Z6301 u88 88),Z2092,Z2092⟩,⟨Z2844,Z7415,Z2844,Z2844⟩⟩,⟨⟨Z390,(R Z4462 u26 26),Z390,Z390⟩,⟨(R Z1566 u78 78),Z5505,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u109 Z2321 109),(R Z6584 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3147 109),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z883,Z4702,Z883,Z883⟩,⟨Z1781,(R Z5755 u42 42),Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R Z6848 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R Z5245 u26 26),Z1108,Z1108⟩,⟨Z2018,(R (R Z6026 u64 64) u128 128),Z2018,Z2018⟩,⟨Z2762,(R Z7326 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R Z294 u78 78),Z4214,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5396,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨Z2198,(R Z6368 u30 30),Z2198,Z2198⟩,⟨(R Z2889 u88 88),(R Z7456 u30 30),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u107 Z556 107),Z4552,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1605 91),(R Z5613 u26 26),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2358 109),Z6656,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3203,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z934,Z4791,Z934,Z934⟩,⟨Z1853,(R Z5774 u42 42),Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),(R Z5279 u42 42),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2054,(R (R Z6097 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2781,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2781,Z2781⟩⟩,⟨⟨Z330,Z4276,Z330,Z330⟩,⟨Z1466,(R Z5438 u26 26),Z1466,Z1466⟩,⟨(R u107 Z2227 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2976 124),(R (R Z7568 u88 88) u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4596,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5637 u26 26),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6732 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z991,(R Z4830 u26 26),Z991,Z991⟩,⟨Z1884,Z5801,Z1884,Z1884⟩,⟨Z2644,Z6963,Z2644,Z2644⟩,Z3557⟩⟩,⟨⟨⟨Z190,Z3878,Z190,Z190⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5341 u26 26),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2076,(R (R Z6248 u16 16) u88 88),Z2076,Z2076⟩,⟨(R u87 Z2817 87),(R Z7385 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z359,Z4368,Z359,Z359⟩,⟨Z1513,Z5468,Z1513,Z1513⟩,⟨(R u107 Z2273 107),(R Z6496 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3016 43),(R (R Z7644 u88 88) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z813,(R Z4674 u42 42),Z813,Z813⟩,⟨Z1731,Z5715,Z1731,Z1731⟩,⟨(R u113 Z2508 113),Z6789,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3357⟩,⟨⟨Z1008,Z4867,Z1008,Z1008⟩,⟨Z1956,Z5830,Z1956,Z1956⟩,⟨(R u124 Z2668 124),(R (R Z7033 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1078,Z5211,Z1078,Z1078⟩,⟨Z1990,Z5972,Z1990,Z1990⟩,⟨(R u113 Z2725 113),(R Z7301 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u14 Z261 14),Z4020,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u91 Z1283 91),Z5377,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2096,(R Z6314 u30 30),Z2096,Z2096⟩,⟨Z2853,(R (R Z7424 u88 88) u92 92),Z2853,Z2853⟩⟩,⟨⟨(R Z400 u88 88),(R Z4467 u26 26),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1571 u78 78),(R Z5600 u26 26),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2326 109),(R Z6592 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z908 u2 2) u26 26),Z4732,(R (R Z908 u2 2) u26 26),(R (R Z908 u2 2) u26 26)⟩,⟨(R u43 Z1792 43),Z5760,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2528 49),(R Z6852 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,Z5261,Z1127,Z1127⟩,⟨Z2038,(R Z6040 u16 16),Z2038,Z2038⟩,⟨Z2769,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z298 u78 78),(R Z4229 u42 42),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z5403 u42 42),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R Z2205 u74 74),Z6388,(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R u49 Z2902 49),Z7464,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 (R u10 Z581 10) 12),Z4562,(R u12 (R u10 Z581 10) 12),(R u12 (R u10 Z581 10) 12)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5621 u26 26),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6676,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3207 u128 128),(R (R Z7802 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z959 u23 23),Z4795,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1862,Z5779,Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R Z6928 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3843,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u87 Z1187 87),Z5288,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2058,Z6112,Z2058,Z2058⟩,⟨Z2785,(R (R Z7362 u16 16) u30 30),Z2785,Z2785⟩⟩,⟨⟨Z335,Z4296,Z335,Z335⟩,⟨(R Z1491 u30 30),Z5455,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2234 107),(R (R Z6460 u30 30) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2983 124),(R Z7576 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4616,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1654,(R (R Z5642 u26 26) u42 42),Z1654,Z1654⟩,⟨Z2483,(R Z6766 u16 16),Z2483,Z2483⟩,Z3318⟩,⟨⟨Z995,(R Z4834 u26 26),Z995,Z995⟩,⟨Z1888,(R Z5806 u42 42),Z1888,Z1888⟩,⟨Z2651,(R (R Z6973 u30 30) u88 88),Z2651,Z2651⟩,Z3589⟩⟩,⟨⟨⟨Z194,Z3882,Z194,Z194⟩,⟨Z1215,(R Z5345 u26 26),Z1215,Z1215⟩,⟨Z2080,(R (R Z6258 u16 16) u30 30),Z2080,Z2080⟩,⟨Z2821,(R Z7392 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z369,(R Z4432 u26 26),Z369,Z369⟩,⟨Z1517,(R Z5475 u42 42),Z1517,Z1517⟩,⟨(R u45 Z2300 45),(R (R Z6536 u30 30) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R (R Z7654 u30 30) u88 88),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z4679 u42 42),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R (R Z1756 u2 2) u42 42),Z5731,(R (R Z1756 u2 2) u42 42),(R (R Z1756 u2 2) u42 42)⟩,⟨(R u113 Z2512 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3375⟩,⟨⟨Z1018,(R Z4883 u42 42),Z1018,Z1018⟩,⟨Z1965,(R Z5839 u42 42),Z1965,Z1965⟩,⟨(R u124 Z2672 124),(R (R Z7059 u16 16) u30 30),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z5236 u26 26),Z1095,Z1095⟩,⟨Z1994,(R Z5990 u92 92),Z1994,Z1994⟩,⟨Z2736,(R Z7307 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R Z270 u2 2),Z4036,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u91 Z1292 91),Z5382,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2100,Z6324,Z2100,Z2100⟩,⟨(R Z2864 u64 64),(R (R (R Z7433 u64 64) u88 88) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z405 u88 88),Z4524,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1582,(R Z5604 u26 26),Z1582,Z1582⟩,⟨(R u45 Z2331 45),Z6616,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z924,Z4774,Z924,Z924⟩,⟨(R u107 Z1819 107),Z5764,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1131,Z5268,Z1131,Z1131⟩,⟨Z2046,Z6060,Z2046,Z2046⟩,⟨Z2773,(R (R Z7336 u16 16) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z305,Z4236,Z305,Z305⟩,⟨(R u91 Z1403 91),Z5408,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u43 Z2214 43),(R Z6412 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2937 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z4568 u42 42),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u87 Z1613 87),(R Z5627 u26 26),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6704,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3211,Z7837,Z3211,Z3211⟩⟩,⟨⟨(R u87 Z969 87),Z4802,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1870,Z5788,Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R Z6936 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3525⟩⟩,⟨⟨⟨Z173,Z3854,Z173,Z173⟩,⟨(R u87 Z1191 87),(R Z5299 u42 42),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2062,(R Z6136 u30 30),Z2062,Z2062⟩,⟨Z2793,(R (R Z7366 u16 16) u30 30),Z2793,Z2793⟩⟩,⟨⟨(R u87 Z343 87),Z4336,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1499,Z5459,Z1499,Z1499⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6468 u88 88),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u124 Z2987 124),(R Z7599 u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z752,(R Z4626 u42 42),Z752,Z752⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z5648 u26 26),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2490 49),(R Z6773 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3324⟩,⟨⟨Z1000,(R Z4853 u42 42),Z1000,Z1000⟩,⟨(R u109 Z1918 109),(R Z5817 u42 42),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2659 124),(R Z7002 u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3906,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1219,(R Z5350 u26 26),Z1219,Z1219⟩,⟨Z2084,(R Z6272 u16 16),Z2084,Z2084⟩,⟨(R u87 Z2829 87),Z7403,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4445 u26 26) u42 42),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1549,(R Z5488 u42 42),Z1549,Z1549⟩,⟨(R u45 Z2311 45),(R Z6564 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3115 45),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4687 u42 42),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1771,(R Z5739 u42 42),Z1771,Z1771⟩,⟨(R u113 Z2516 113),(R Z6818 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3392⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z4893 u42 42),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1973,Z5845,Z1973,Z1973⟩,⟨Z2681,(R (R Z7109 u30 30) u88 88),Z2681,Z2681⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R Z5240 u26 26),Z1101,Z1101⟩,⟨Z2006,Z5998,Z2006,Z2006⟩,⟨Z2749,(R Z7321 u16 16),Z2749,Z2749⟩⟩,⟨⟨Z285,(R Z4202 u26 26),Z285,Z285⟩,⟨Z1338,Z5386,Z1338,Z1338⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6346 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,(R Z7448 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4532 u42 42),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1601,(R Z5609 u26 26),Z1601,Z1601⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6636,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3189,(R Z7782 u30 30),Z3189,Z3189⟩⟩,⟨⟨Z930,Z4782,Z930,Z930⟩,⟨Z1837,Z5769,Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z6897,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,Z5272,Z1141,Z1141⟩,⟨Z2050,(R Z6068 u30 30),Z2050,Z2050⟩,⟨Z2777,(R (R Z7340 u16 16) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z318,Z4252,Z318,Z318⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R Z5433 u26 26),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u43 Z2222 43),Z6432,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2971 u26 26) u42 42),(R Z7526 u92 92),(R (R Z2971 u26 26) u42 42),(R (R Z2971 u26 26) u42 42)⟩⟩,⟨⟨(R u109 Z660 109),Z4576,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1618 87),(R (R Z5632 u26 26) u42 42),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2435,(R Z6721 u92 92),Z2435,Z2435⟩,(R Z3235 u64 64)⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z4811,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1877,Z5792,Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3548⟩⟩,⟨⟨⟨Z180,Z3873,Z180,Z180⟩,⟨(R (R u87 Z1195 87) u88 88),Z5308,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2066,(R (R Z6168 u64 64) u128 128),Z2066,Z2066⟩,⟨(R Z2809 u23 23),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z353,(R Z4348 u42 42),Z353,Z353⟩,⟨Z1506,Z5464,Z1506,Z1506⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6484 u88 88),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2991,Z7628,Z2991,Z2991⟩⟩,⟨⟨Z775,Z4644,Z775,Z775⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5709,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),(R Z6781 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3337⟩,⟨⟨Z1004,(R Z4862 u42 42),Z1004,Z1004⟩,⟨Z1939,(R Z5824 u42 42),Z1939,Z1939⟩,⟨(R u124 Z2663 124),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3988,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1223 u23 23),(R Z5367 u42 42),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2088,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2088,Z2088⟩,⟨Z2834,(R Z7411 u88 88),Z2834,Z2834⟩⟩,⟨⟨Z383,(R Z4450 u26 26),Z383,Z383⟩,⟨Z1556,(R Z5497 u42 42),Z1556,Z1556⟩,⟨(R u109 Z2316 109),(R Z6576 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3139 109),(R Z7675 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4691 u42 42),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1776,Z5749,Z1776,Z1776⟩,⟨(R u113 Z2520 113),(R Z6825 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3434⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5195 u26 26),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1981,(R Z5856 u42 42),Z1981,Z1981⟩,⟨(R u49 Z2694 49),(R Z7141 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1070 87),(R Z5202 u42 42),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1987,Z5960,Z1987,Z1987⟩,⟨(R u113 Z2718 113),(R Z7294 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u14 Z249 14),Z4010,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1254,Z5374,Z1254,Z1254⟩,⟨Z2093,(R Z6304 u88 88),Z2093,Z2093⟩,⟨Z2847,Z7419,Z2847,Z2847⟩⟩,⟨⟨Z392,(R Z4464 u26 26),Z392,Z392⟩,⟨(R Z1568 u78 78),Z5508,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2323 109),(R Z6586 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3150 109),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z904 u2 2) u26 26),Z4704,(R (R Z904 u2 2) u26 26),(R (R Z904 u2 2) u26 26)⟩,⟨Z1782,Z5756,Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R Z6849 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3771,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1111,(R Z5246 u26 26),Z1111,Z1111⟩,⟨Z2020,(R (R Z6028 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2763,(R Z7327 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R Z295 u78 78),Z4216,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1355 u92 92),Z5398,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2202,Z6376,Z2202,Z2202⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7457 u30 30),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4556,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u87 Z1606 87),(R Z5615 u26 26),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2360 109),Z6660,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3204,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z936,Z4792,Z936,Z936⟩,⟨Z1856,(R Z5775 u42 42),Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3505⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨(R Z1147 u88 88),Z5281,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2055,(R (R Z6099 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2782,(R (R Z7356 u16 16) u92 92),Z2782,Z2782⟩⟩,⟨⟨(R u87 Z332 87),Z4280,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1477,(R Z5439 u26 26),Z1477,Z1477⟩,⟨(R u107 Z2228 107),(R Z6452 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2978,(R (R Z7569 u30 30) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z724,(R Z4600 u42 42),Z724,Z724⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5638 u26 26) u42 42),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6739 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨Z992,(R Z4831 u26 26),Z992,Z992⟩,⟨Z1885,(R Z5802 u42 42),Z1885,Z1885⟩,⟨Z2647,Z6967,Z2647,Z2647⟩,Z3559⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3879,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1212,(R Z5342 u26 26),Z1212,Z1212⟩,⟨Z2077,(R (R Z6254 u16 16) u92 92),Z2077,Z2077⟩,⟨Z2818,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z360,(R Z4426 u26 26),Z360,Z360⟩,⟨Z1514,Z5469,Z1514,Z1514⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6508,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R Z7646 u88 88) u92 92),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨Z823,(R Z4675 u42 42),Z823,Z823⟩,⟨Z1743,Z5716,Z1743,Z1743⟩,⟨(R u113 Z2509 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3359⟩,⟨⟨Z1009,(R Z4870 u42 42),Z1009,Z1009⟩,⟨Z1959,Z5834,Z1959,Z1959⟩,⟨(R u124 Z2669 124),(R (R Z7035 u64 64) u128 128),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1082 87),Z5212,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1991,Z5980,Z1991,Z1991⟩,⟨(R u113 Z2726 113),(R Z7302 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4026 u42 42),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u91 Z1284 91),Z5378,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2097,(R Z6316 u30 30),Z2097,Z2097⟩,⟨Z2856,(R (R Z7425 u30 30) u88 88),Z2856,Z2856⟩⟩,⟨⟨(R Z402 u88 88),(R Z4468 u26 26),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1572,(R Z5601 u26 26),Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3163,(R Z7744 u92 92),Z3163,Z3163⟩⟩,⟨⟨Z920,Z4768,Z920,Z920⟩,⟨(R u43 Z1801 43),Z5761,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2529 49),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,(R Z5262 u42 42),Z1128,Z1128⟩,⟨Z2041,Z6048,Z2041,Z2041⟩,⟨Z2770,(R (R Z7332 u16 16) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z299 u78 78),(R Z4230 u42 42),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u91 Z1397 91),(R Z5404 u42 42),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R Z2206 u74 74),Z6396,(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R u49 Z2908 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4565 u42 42),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u91 Z1610 91),(R Z5623 u26 26),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6692,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3208 u128 128),(R (R Z7807 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z960 u27 27),Z4797,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1863,Z5782,Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3519⟩⟩,⟨⟨⟨Z160,Z3845,Z160,Z160⟩,⟨(R u87 Z1188 87),Z5291,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2059,Z6116,Z2059,Z2059⟩,⟨Z2786,(R (R Z7363 u16 16) u30 30),Z2786,Z2786⟩⟩,⟨⟨(R u87 Z336 87),Z4312,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1494,Z5456,Z1494,Z1494⟩,⟨(R u107 Z2235 107),(R Z6462 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2984 124),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4620,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5643 u26 26),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R Z2484 u128 128),(R (R Z6767 u16 16) u88 88),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3319⟩,⟨⟨Z996,(R Z4836 u26 26),Z996,Z996⟩,⟨Z1889,Z5807,Z1889,Z1889⟩,⟨(R Z2652 u60 60),(R Z6974 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3884,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1216,(R (R Z5346 u26 26) u42 42),Z1216,Z1216⟩,⟨Z2081,(R (R Z6260 u16 16) u30 30),Z2081,Z2081⟩,⟨(R u87 Z2822 87),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z372,(R Z4436 u26 26),Z372,Z372⟩,⟨Z1518,Z5480,Z1518,Z1518⟩,⟨(R u45 Z2301 45),(R Z6552 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R (R Z7655 u30 30) u88 88),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨(R Z827 u78 78),(R Z4680 u42 42),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1768,(R Z5732 u42 42),Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R Z6806 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3378⟩,⟨⟨Z1019,(R Z4889 u42 42),Z1019,Z1019⟩,⟨Z1967,(R Z5841 u42 42),Z1967,Z1967⟩,⟨Z2673,(R Z7062 u16 16),Z2673,Z2673⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1096,(R Z5237 u26 26),Z1096,Z1096⟩,⟨Z1995,(R Z5992 u92 92),Z1995,Z1995⟩,⟨Z2742,(R (R Z7308 u16 16) u88 88),Z2742,Z2742⟩⟩,⟨⟨Z276,Z4048,Z276,Z276⟩,⟨(R u91 Z1293 91),Z5383,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2101,Z6328,Z2101,Z2101⟩,⟨(R Z2865 u64 64),Z7440,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4529 u42 42),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1588,(R Z5606 u26 26),Z1588,Z1588⟩,⟨(R u45 Z2332 45),(R (R Z6626 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7776 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z926,(R Z4778 u42 42),Z926,Z926⟩,⟨(R u107 Z1827 107),Z5766,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1138,Z5269,Z1138,Z1138⟩,⟨Z2047,(R Z6062 u92 92),Z2047,Z2047⟩,⟨Z2774,(R (R Z7337 u16 16) u88 88),Z2774,Z2774⟩⟩,⟨⟨Z307,Z4240,Z307,Z307⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5411,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u43 Z2216 43),(R Z6416 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2942 u123 123),(R (R Z7503 u30 30) u88 88),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u45 Z634 45),Z4570,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5628 u26 26),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6708 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3226,(R (R Z7839 u64 64) u128 128),Z3226,Z3226⟩⟩,⟨⟨(R u91 Z970 91),Z4803,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1873,Z5789,Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R Z6937 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3545⟩⟩,⟨⟨⟨Z174,Z3861,Z174,Z174⟩,⟨(R u87 Z1192 87),(R Z5301 u42 42),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2063,Z6148,Z2063,Z2063⟩,⟨Z2795,(R (R Z7367 u16 16) u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z345 87),Z4340,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1500,Z5460,Z1500,Z1500⟩,⟨Z2242,(R Z6472 u88 88),Z2242,Z2242⟩,⟨(R u124 Z2988 124),(R Z7601 u30 30),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z772,(R Z4627 u42 42),Z772,Z772⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5649 u26 26),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2491 49),(R Z6775 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3325⟩,⟨⟨Z1001,Z4855,Z1001,Z1001⟩,⟨(R u109 Z1924 109),Z5818,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2660,(R Z7003 u30 30),Z2660,Z2660⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3910,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1220,(R Z5351 u26 26),Z1220,Z1220⟩,⟨Z2085,(R Z6276 u16 16),Z2085,Z2085⟩,⟨(R u87 Z2831 87),Z7405,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4446 u26 26) u42 42),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1550,Z5492,Z1550,Z1550⟩,⟨(R u45 Z2312 45),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3121 45),(R Z7663 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4688 u42 42),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,(R Z5741 u42 42),Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R (R Z6820 u30 30) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3395⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4899,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1975,Z5849,Z1975,Z1975⟩,⟨(R u49 Z2682 49),(R Z7138 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,(R (R Z5241 u26 26) u42 42),Z1102,Z1102⟩,⟨Z2012,Z6008,Z2012,Z2012⟩,⟨Z2750,(R (R Z7322 u16 16) u92 92),Z2750,Z2750⟩⟩,⟨⟨Z286,(R Z4204 u26 26),Z286,Z286⟩,⟨Z1340,(R Z5391 u42 42),Z1340,Z1340⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6348 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2872,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4536,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1602,(R Z5610 u26 26),Z1602,Z1602⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6644,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3191,(R Z7783 u30 30),Z3191,Z3191⟩⟩,⟨⟨Z931,(R Z4786 u26 26),Z931,Z931⟩,⟨Z1841,Z5770,Z1841,Z1841⟩,⟨(R u113 Z2553 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),Z5273,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2051,Z6084,Z2051,Z2051⟩,⟨Z2778,(R (R Z7341 u16 16) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z321 u23 23),(R Z4264 u26 26),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u91 Z1412 91) u123 123),(R Z5435 u26 26),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u43 Z2223 43),Z6436,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R (R Z2972 u26 26) u42 42) u60 60),(R (R (R Z7538 u30 30) u64 64) u128 128),(R (R (R Z2972 u26 26) u42 42) u60 60),(R (R (R Z2972 u26 26) u42 42) u60 60)⟩⟩,⟨⟨(R u109 Z663 109),Z4584,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1625,(R Z5633 u26 26),Z1625,Z1625⟩,⟨(R Z2456 u64 64),(R Z6722 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u87 Z981 87),Z4812,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1879,(R Z5796 u42 42),Z1879,Z1879⟩,⟨(R Z2626 u123 123),(R Z6959 u88 88),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3550⟩⟩,⟨⟨⟨Z186,Z3874,Z186,Z186⟩,⟨(R (R u87 Z1196 87) u88 88),Z5309,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2067,(R Z6236 u16 16),Z2067,Z2067⟩,⟨(R Z2810 u23 23),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z354,Z4356,Z354,Z354⟩,⟨Z1507,Z5465,Z1507,Z1507⟩,⟨(R u107 Z2269 107),(R Z6488 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2992,(R (R Z7629 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨Z776,Z4648,Z776,Z776⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5710,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6784 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3351⟩,⟨⟨Z1005,Z4863,Z1005,Z1005⟩,⟨Z1943,(R Z5826 u42 42),Z1943,Z1943⟩,⟨Z2664,Z7012,Z2664,Z2664⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3992,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1224 u23 23),Z5368,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2089,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2089,Z2089⟩,⟨Z2840,Z7412,Z2840,Z2840⟩⟩,⟨⟨Z384,(R Z4452 u26 26),Z384,Z384⟩,⟨Z1558,(R Z5498 u42 42),Z1558,Z1558⟩,⟨(R u109 Z2317 109),(R Z6577 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3141 109),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4692 u42 42),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1778,Z5752,Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3451⟩,⟨⟨Z1042,Z5197,Z1042,Z1042⟩,⟨Z1982,(R Z5858 u42 42),Z1982,Z1982⟩,⟨(R u113 Z2708 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1071 87),Z5203,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1988,(R Z5966 u16 16),Z1988,Z1988⟩,⟨(R u113 Z2719 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z255 14),Z4012,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R (R Z1278 u9 9) u26 26) u27 27),Z5375,(R (R (R Z1278 u9 9) u26 26) u27 27),(R (R (R Z1278 u9 9) u26 26) u27 27)⟩,⟨Z2094,Z6308,Z2094,Z2094⟩,⟨Z2850,(R (R Z7422 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z394,(R Z4465 u26 26),Z394,Z394⟩,⟨(R Z1569 u78 78),(R Z5598 u26 26),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2324 109),(R Z6588 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3151 109),(R (R Z7729 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z905 u26 26),Z4708,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1784,Z5757,Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R Z6850 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z5258,Z1114,Z1114⟩,⟨Z2021,Z6032,Z2021,Z2021⟩,⟨Z2764,(R Z7328 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z296,Z4220,Z296,Z296⟩,⟨(R (R Z1356 u74 74) u92 92),Z5399,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R Z2203 u74 74),Z6380,(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4558,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u87 Z1607 87),(R Z5616 u26 26),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2361 109),Z6664,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3205 u128 128),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z4793 u42 42),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1858,(R Z5777 u42 42),Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z6926 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨(R u87 Z1185 87),Z5284,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2056,(R (R Z6100 u64 64) u128 128),Z2056,Z2056⟩,⟨Z2783,(R (R Z7358 u16 16) u92 92),Z2783,Z2783⟩⟩,⟨⟨Z333,Z4284,Z333,Z333⟩,⟨(R Z1489 u30 30),(R Z5441 u26 26),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2230 107),(R (R Z6456 u88 88) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2979,(R Z7570 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z738,Z4604,Z738,Z738⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5639 u26 26) u42 42),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2479,(R (R Z6747 u64 64) u128 128),Z2479,Z2479⟩,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z993,(R (R Z4832 u26 26) u42 42),Z993,Z993⟩,⟨Z1886,(R Z5803 u42 42),Z1886,Z1886⟩,⟨(R Z2649 u60 60),(R (R Z6970 u64 64) u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3561⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3880,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1213,(R Z5343 u26 26),Z1213,Z1213⟩,⟨Z2078,(R (R Z6256 u16 16) u92 92),Z2078,Z2078⟩,⟨Z2819,(R Z7388 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z363,(R Z4428 u26 26),Z363,Z363⟩,⟨Z1515,Z5471,Z1515,Z1515⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6520,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128),(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z4676 u42 42),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R Z1754 u2 2),(R Z5719 u42 42),(R Z1754 u2 2),(R Z1754 u2 2)⟩,⟨(R u113 Z2510 113),(R Z6794 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3372⟩,⟨⟨Z1011,Z4875,Z1011,Z1011⟩,⟨Z1962,Z5837,Z1962,Z1962⟩,⟨Z2670,(R Z7055 u16 16),Z2670,Z2670⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1083 87),(R Z5216 u42 42),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1992,(R Z5982 u88 88),Z1992,Z1992⟩,⟨Z2731,(R Z7303 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z263,(R Z4028 u42 42),Z263,Z263⟩,⟨Z1286,Z5380,Z1286,Z1286⟩,⟨Z2098,Z6318,Z2098,Z2098⟩,⟨Z2859,(R Z7426 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z403 u88 88),Z4516,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1575,(R (R Z5602 u26 26) u42 42),Z1575,Z1575⟩,⟨(R u109 Z2328 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3179 u64 64),(R (R (R Z7758 u64 64) u92 92) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z921,(R Z4771 u26 26),Z921,Z921⟩,⟨(R u107 Z1815 107),(R Z5762 u42 42),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z6859,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3465⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3799,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1129,Z5264,Z1129,Z1129⟩,⟨Z2043,Z6052,Z2043,Z2043⟩,⟨Z2771,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2771,Z2771⟩⟩,⟨⟨Z300,(R Z4231 u42 42),Z300,Z300⟩,⟨(R u91 Z1398 91),(R Z5406 u42 42),(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u43 Z2212 43),(R Z6401 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),Z7474,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z618,(R Z4566 u42 42),Z618,Z618⟩,⟨(R u91 Z1611 91),(R Z5624 u26 26),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6696,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3209,(R (R Z7814 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z4798,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1866,Z5784,Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z6933,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3847,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1189 87),(R Z5292 u42 42),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2060,(R Z6124 u88 88),Z2060,Z2060⟩,⟨Z2787,(R (R Z7364 u16 16) u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z340 87),Z4330,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1497,Z5457,Z1497,Z1497⟩,⟨(R u107 Z2237 107),(R Z6464 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2985 124),Z7584,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4624,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5645 u26 26),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R Z2485 u128 128),(R (R Z6769 u16 16) u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3321⟩,⟨⟨Z997,(R Z4837 u26 26),Z997,Z997⟩,⟨Z1890,Z5812,Z1890,Z1890⟩,⟨(R Z2653 u60 60),(R Z6978 u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3885,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1217,(R Z5347 u26 26),Z1217,Z1217⟩,⟨Z2082,(R Z6268 u16 16),Z2082,Z2082⟩,⟨(R u87 Z2823 87),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4440 u26 26),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1546,(R Z5482 u42 42),Z1546,Z1546⟩,⟨(R u45 Z2309 45),(R Z6556 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3105,(R (R Z7656 u30 30) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z828 u76 76),(R Z4685 u42 42),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1769,Z5737,Z1769,Z1769⟩,⟨(R u113 Z2514 113),(R Z6808 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3382⟩,⟨⟨Z1025,(R Z4890 u42 42),Z1025,Z1025⟩,⟨Z1968,(R Z5842 u42 42),Z1968,Z1968⟩,⟨(R u124 Z2674 124),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,(R Z5238 u26 26),Z1098,Z1098⟩,⟨Z1996,(R Z5994 u30 30),Z1996,Z1996⟩,⟨Z2745,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨Z277,Z4192,Z277,Z277⟩,⟨(R u91 Z1296 91),(R Z5384 u42 42),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6332,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2866 u64 64),(R (R Z7443 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4530 u42 42),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1599 91),(R Z5607 u26 26),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6628 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3183 u30 30),(R Z7777 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z927,Z4779,Z927,Z927⟩,⟨(R u107 Z1828 107),Z5767,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),(R Z6885 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,Z5270,Z1139,Z1139⟩,⟨Z2048,(R Z6064 u92 92),Z2048,Z2048⟩,⟨Z2775,(R (R Z7338 u16 16) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z309,Z4246,Z309,Z309⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),Z5413,(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u43 Z2217 43),Z6424,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2946,(R Z7506 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z657 109),Z4572,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5630 u26 26),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6715 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3232 u64 64),(R (R Z7841 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u91 Z971 91),(R Z4807 u42 42),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1875,(R Z5790 u42 42),Z1875,Z1875⟩,⟨(R u113 Z2613 113),Z6938,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3546⟩⟩,⟨⟨⟨Z177,Z3866,Z177,Z177⟩,⟨(R u87 Z1193 87),(R Z5302 u42 42),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2064,Z6152,Z2064,Z2064⟩,⟨Z2801,(R (R Z7368 u16 16) u30 30),Z2801,Z2801⟩⟩,⟨⟨(R u87 Z346 87),Z4344,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1501,Z5462,Z1501,Z1501⟩,⟨(R u43 Z2247 43),(R Z6476 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2989,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z773,(R Z4628 u42 42),Z773,Z773⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z5652 u26 26),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2492 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3327⟩,⟨⟨Z1002,Z4859,Z1002,Z1002⟩,⟨(R u109 Z1925 109),Z5819,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2661,(R Z7004 u30 30),Z2661,Z2661⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3930,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1221,Z5363,Z1221,Z1221⟩,⟨Z2086,(R Z6280 u16 16),Z2086,Z2086⟩,⟨(R u87 Z2832 87),Z7406,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z380,(R (R Z4447 u26 26) u42 42),Z380,Z380⟩,⟨Z1552,(R Z5494 u42 42),Z1552,Z1552⟩,⟨(R u109 Z2313 109),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3134 109),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4689 u42 42),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1774,(R Z5742 u42 42),Z1774,Z1774⟩,⟨(R u113 Z2518 113),(R Z6821 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3399⟩,⟨⟨(R Z1038 u88 88),Z4900,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1976,(R Z5853 u42 42),Z1976,Z1976⟩,⟨(R u49 Z2687 49),(R Z7139 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z5242 u26 26),Z1105,Z1105⟩,⟨Z2015,Z6016,Z2015,Z2015⟩,⟨Z2754,(R (R Z7323 u16 16) u30 30),Z2754,Z2754⟩⟩,⟨⟨Z289,Z4210,Z289,Z289⟩,⟨Z1342,Z5392,Z1342,Z1342⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6356 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2878,(R Z7454 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z551 107),Z4540,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R Z5611 u26 26) u42 42),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2356 109),Z6648,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3193,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z932,Z4788,Z932,Z932⟩,⟨Z1849,Z5772,Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z6917 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z5275,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2052,Z6092,Z2052,Z2052⟩,⟨Z2779,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R Z323 u23 23),Z4272,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u12 Z1430 12),(R Z5436 u26 26),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 Z2224 43),Z6444,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2973 124),Z7552,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4588,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1630,(R Z5634 u26 26),Z1630,Z1630⟩,⟨(R Z2457 u16 16),Z6727,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3237⟩,⟨⟨Z989,(R Z4827 u26 26),Z989,Z989⟩,⟨Z1880,Z5797,Z1880,Z1880⟩,⟨Z2628,(R Z6961 u92 92),Z2628,Z2628⟩,Z3553⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3875,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5314 u26 26),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2068,(R Z6240 u16 16),Z2068,Z2068⟩,⟨Z2815,(R Z7383 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z356,Z4362,Z356,Z356⟩,⟨Z1509,Z5466,Z1509,Z1509⟩,⟨(R u107 Z2270 107),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2997,(R Z7639 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z811,(R Z4652 u42 42),Z811,Z811⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5711 u42 42),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),Z6785,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3352⟩,⟨⟨Z1006,Z4864,Z1006,Z1006⟩,⟨Z1953,(R Z5827 u42 42),Z1953,Z1953⟩,⟨(R u124 Z2665 124),Z7024,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3998 u26 26),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1225 u23 23),Z5371,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2090,Z6296,Z2090,Z2090⟩,⟨Z2841,(R Z7413 u92 92),Z2841,Z2841⟩⟩,⟨⟨Z386,(R Z4454 u26 26),Z386,Z386⟩,⟨Z1560,Z5502,Z1560,Z1560⟩,⟨(R u109 Z2319 109),(R Z6578 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3143 109),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4694,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1779,Z5753,Z1779,Z1779⟩,⟨Z2522,(R Z6843 u92 92),Z2522,Z2522⟩,Z3452⟩,⟨⟨(R Z1064 u23 23),Z5198,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1983,(R Z5859 u42 42),Z1983,Z1983⟩,⟨(R u113 Z2712 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31603 ok31603)
