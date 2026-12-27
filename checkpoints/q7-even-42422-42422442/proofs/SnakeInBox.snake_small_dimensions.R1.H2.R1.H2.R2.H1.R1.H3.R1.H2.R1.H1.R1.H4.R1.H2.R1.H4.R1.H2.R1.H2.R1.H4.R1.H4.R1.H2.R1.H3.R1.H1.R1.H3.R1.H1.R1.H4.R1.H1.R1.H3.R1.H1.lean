import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s36556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072701) (lf 1044936279357980728) (lf 57349)) (node (lf 10478164980977407000588) (lf 107214464712756) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685041835) (lf 15033171996) (lf 12685041835) (lf 12685041835)) (node (lf 794719) (lf 122606553661476) (lf 794719) (lf 794719))) (node (node (lf 9740205143287027277830) (lf 3490079) (lf 9003056036550084984874) (lf 9740205143287027277830)) (node (lf 11342766215) (lf 1144037461594194016) (lf 11342766215) (lf 11342766215)) (node (lf 11953940565910645915652) (lf 9298167906335885885470) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 130856045215854) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480971) (lf 3440987) (lf 8781713142954398154832) (lf 10671480971)) (node (lf 8707709974640019669132) (lf 9371756716550672252944) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405532684431) (lf 1080987067414872160) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590573) (lf 8560172030501967134728) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004465157) (lf 1080971122617221136) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638579221) (lf 9297969744653746339864) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777863) (lf 123159127523406) (lf 1777863) (lf 1777863)) (node (lf 16577896691) (lf 8781695092272004923406) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597579) (lf 2089087) (lf 1071984265401319528) (lf 1597579)) (node (lf 8191210140627843104918) (lf 954870335466537012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980091053) (lf 810740302507048990) (lf 16980091053) (lf 16980091053)) (node (lf 8302034753247350751392) (lf 950357388916310052) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7379382255801213173892) (lf 3309867) (lf 8707800048277673082928) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 83572547584016) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165191) (lf 1008911880922333248) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1071986467847127148) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398541) (lf 3228009) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040583339) (lf 9298086833846011674640) (lf 16040583339) (lf 16040583339)) (node (lf 62128917192721) (lf 8855337974269622157364) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090831) (lf 738678309214519308) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954862087250813060) (lf 1135014318682636312) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322573477) (lf 9298086838244058185752) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288969) (lf 9298240000213807661152) (lf 6510288969) (lf 6510288969)) (node (lf 16443662549) (lf 846773496901402644) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000343173) (lf 3326211) (lf 7674647265562168016932) (lf 10000343173)) (node (lf 1008911880453079192) (lf 927847081589628992) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 140200686117023) (lf 1135001674701570078) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876163) (lf 1044957720505810986) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3408193) (lf 1098981675117740082) (lf 13624500363)) (node (lf 1342130965958639626) (lf 756691608480759824) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 119311039013061) (lf 1135030262674980960) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241481) (lf 720654014831771656) (lf 15638241481) (lf 15638241481))) (node (node (lf 97316510998665) (lf 3178869) (lf 97316510998665) (lf 97316510998665)) (node (lf 1369155863667154960) (lf 1143997876691763224) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 8855446076609906933904) (lf 109964048269376) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946281) (lf 96766418878476) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560988180) (lf 116561319460892) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9002857885867424645268) (lf 1134993975837704220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761883) (lf 14161084424) (lf 761883) (lf 761883)) (node (lf 8523800679) (lf 8560145015501272629268) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4765048839) (lf 3522833) (lf 114360215797796) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 15033983072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115288670369) (lf 9298023791147809767454) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258181) (lf 14161428530) (lf 7047258181) (lf 7047258181))) (node (node (lf 94567664820362) (lf 3359055) (lf 1044942878306795588) (lf 94567664820362)) (node (lf 103915460059277) (lf 1144006673993547792) (lf 103915460059277) (lf 103915460059277)) (node (lf 7181295691) (lf 1080973873275338824) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 6125057697579801018376) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422773267) (lf 3506559) (lf 3422773267) (lf 3422773267)) (node (lf 106114751766673) (lf 1080956279747117080) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406084) (lf 8265096213702441074752) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 10738581518) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7969714099905612644488) (lf 13087522846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953542169) (lf 131952938975260) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 1044957718626762766) (lf 2056403) (lf 2056403)) (node (lf 1108019664322756792) (lf 882798996190953514) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1711436586065756252) (lf 127555966599272) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 116559776604244) (lf 1302559) (lf 1302559)) (node (lf 12819259547) (lf 1008919572671741980) (lf 12819259547) (lf 12819259547)) (node (lf 1843423) (lf 116010423418930) (lf 1843423) (lf 1843423))) (node (node (lf 92919001325703) (lf 3227941) (lf 97868346441776) (lf 92919001325703)) (node (lf 97318121824421) (lf 1135039055815114819) (lf 97318121824421) (lf 97318121824421)) (node (lf 954873085387358340) (lf 9372080983420424912926) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 1540191) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706439) (lf 3440993) (lf 8781713156148537688168) (lf 13892706439)) (node (lf 11879669903) (lf 8265006115321614434320) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092566125265038) (lf 1144046258291196016) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063399415980) (lf 134149546344456) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 99516071190675) (lf 1144021517400522768) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987412501) (lf 7822284261949826400280) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 131955623329876) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 801728704534691860) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1089541) (lf 14093884494345342271550) (lf 15839002732) (lf 1089541)) (node (lf 88521357598865) (lf 1008913530995081268) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100905971885) (lf 927833892818894878) (lf 139100905971885) (lf 139100905971885)) (node (lf 843877) (lf 1071972720797663268) (lf 843877) (lf 843877))) (node (node (lf 7379454317793767399556) (lf 3244337) (lf 8781695110963702595632) (lf 7379454317793767399556)) (node (lf 128105521225897) (lf 9297843639466133225488) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259987013) (lf 13423149128) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551800420) (lf 15973638254) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10035389090457605750792) (lf 3195245) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16040386703) (lf 9372026932528314974224) (lf 16040386703) (lf 16040386703)) (node (lf 114912858284177) (lf 123157382692916) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735759) (lf 10738565132) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 253975) (lf 11275624476) (lf 253975) (lf 253975)) (node (lf 134702859493557) (lf 9371954879332323426328) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564368585) (lf 1004379691844468744) (lf 14564368585) (lf 14564368585)) (node (lf 16980549861) (lf 846774596413046804) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 7674674287159932289060) (lf 11074117765)) (node (lf 303139) (lf 1080969474624847936) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 98966650126366) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 1004410480854859824) (lf 1892547) (lf 1892547))) (node (node (lf 15944059559941) (lf 3547567) (lf 130853829984306) (lf 15944059559941)) (node (lf 11611234443) (lf 7379409277394614468624) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 1144052855092527228) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789159081) (lf 846754804398145544) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114910844559501) (lf 3187075) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953460909) (lf 7084261376612771282968) (lf 12953460909) (lf 12953460909)) (node (lf 1745107) (lf 8855337980866691924032) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 936852085981970444) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84122774184073) (lf 131954482479132) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228325399) (lf 109962437656604) (lf 4228325399) (lf 4228325399)) (node (lf 614427) (lf 1004399483322499084) (lf 614427) (lf 614427)) (node (lf 2023655) (lf 134150351650836) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13355786375) (lf 3408153) (lf 7674638259462424887334) (lf 13355786375)) (node (lf 125905692598437) (lf 17046986878) (lf 125905692598437) (lf 125905692598437)) (node (lf 869299194305052832) (lf 9371846796239801221150) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315693605) (lf 950367285863284792) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789811215) (lf 3211601) (lf 1071984267280367720) (lf 43432789811215)) (node (lf 97318390243469) (lf 927836090902626320) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246155) (lf 14228488276) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 846773496096096264) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 878285499884830736) (lf 12013707411) (lf 12013707411)) (node (lf 132503030800529) (lf 11543969816) (lf 132503030800529) (lf 132503030800529)) (node (lf 9003002017000365523092) (lf 9298167925027583557696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856689) (lf 8781388847497343172622) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7969822190145161560200) (lf 1080953531370700830) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101716973658265) (lf 1144013269854748700) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056347) (lf 950349691261059092) (lf 2056347) (lf 2056347)) (node (lf 8523849851) (lf 103365905481776) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1335429) (lf 139104664527037) (lf 12751994942) (lf 1335429)) (node (lf 10551960982613777367054) (lf 123156845822019) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004373065121946) (lf 1080980466318344220) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1843297) (lf 122608298491966) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325701) (lf 3211559) (lf 936852088397889584) (lf 92919001325701)) (node (lf 97318121824393) (lf 1144052854756982908) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 927840490559750196) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1099000917779185732) (lf 6912794663) (lf 6912794663))) (node (node (lf 9346855575561) (lf 3539297) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040468647) (lf 109960827043856) (lf 16040468647) (lf 16040468647)) (node (lf 62127843434569) (lf 7600923348458071916596) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574827) (lf 6493893502061884063756) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108257235077) (lf 107213659242520) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 9371810764144247308312) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023623) (lf 138553498501216) (lf 2023623) (lf 2023623)) (node (lf 68727329415221) (lf 10738630676) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4630585349) (lf 1148555359906676926) (lf 7674611236765148987428) (lf 4630585349)) (node (lf 123705863954577) (lf 1135006070465912884) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523358271) (lf 1144006674933071902) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 950357389050527782) (lf 942183) (lf 942183))) (node (node (lf 2885804043) (lf 3195187) (lf 130853695766576) (lf 2885804043)) (node (lf 8560118009301034123428) (lf 94567663894544) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259970569) (lf 16107503728) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 6051162634893771505672) (lf 16175145191) (lf 16175145191))) (node (node (lf 97316511015053) (lf 3162479) (lf 97316511015053) (lf 97316511015053)) (node (lf 1071953479747289230) (lf 94568200765464) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132506252353737) (lf 8265069185507607035956) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 8560027917512914272268) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546515) (lf 105564055535644) (lf 10671546515) (lf 10671546515)) (node (lf 103915996881045) (lf 92369580179484) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843417) (lf 1004396184519131144) (lf 1843417) (lf 1843417)) (node (lf 16443547829) (lf 846777894947979284) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221798021) (lf 3178765) (lf 1044938478649671716) (lf 13221798021)) (node (lf 1351843) (lf 1144019869408149568) (lf 1351843) (lf 1351843)) (node (lf 1441187619047669808) (lf 9297969747952281223198) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925283) (lf 950360688390766642) (lf 1925283) (lf 1925283))) (node (node (lf 1206980094371930122) (lf 3260741) (lf 104465953177656) (lf 1206980094371930122)) (node (lf 1400971) (lf 8855148803294062952464) (lf 1400971) (lf 1400971)) (node (lf 128107132035209) (lf 1008905284121002036) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 720657313366704136) (lf 7449976939) (lf 7449976939))) (node (node (lf 114910844690577) (lf 3416479) (lf 114910844690577) (lf 114910844690577)) (node (lf 11879653521) (lf 8855148807692109463576) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 123158187999296) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 7674728317161321299980) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88520954912905) (lf 139651063988252) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512784544570687510) (lf 138549740404764) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1810643) (lf 950340894765252622) (lf 1810643) (lf 1810643)) (node (lf 16577896633) (lf 828752502127525924) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 96768432144426) (lf 11208417415)) (node (lf 125906229502117) (lf 1080980471888609364) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 138549069316126) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 14161477688) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 3490133) (lf 15973449838) (lf 87420906365067)) (node (lf 103915460010125) (lf 1144008873016803344) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 17047060606) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930661) (lf 8560081958509419560968) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 15944596496403) (lf 107213659176976) (lf 15944596496403) (lf 15944596496403)) (node (lf 11289920812058490978322) (lf 1080958478770372632) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974931) (lf 9372081002112122585152) (lf 974931) (lf 974931)) (node (lf 1085498367919587504) (lf 7010555459613533536270) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1946378251) (lf 1144003926154002462) (lf 1946378251) (lf 1946378251)) (node (lf 12953526441) (lf 1008911876090232860) (lf 12953526441) (lf 12953526441)) (node (lf 6510321693) (lf 116011094409236) (lf 6510321693) (lf 6510321693)) (node (lf 16980599027) (lf 1071953479075741744) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1335431) (lf 1139548161054572732) (lf 1044949473497514064) (lf 1335431)) (node (lf 88521357582479) (lf 864790095440904244) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953559213) (lf 1144037459110920220) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 130856850292846) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187435657) (lf 3162411) (lf 7674728336952530599984) (lf 110511187435657)) (node (lf 128104447402121) (lf 756688309945827344) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 1144013272673927220) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 1071984268823871592) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898505) (lf 3309923) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819194023) (lf 123154966773776) (lf 12819194023) (lf 12819194023)) (node (lf 62127843434513) (lf 9298023803242437673012) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826438291535) (lf 8781289767206029213708) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954846693886673028) (lf 13087473688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702591025331) (lf 123155503644696) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 139654889193596) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798452) (lf 7231862348601457147924) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 2483200005) (lf 3227907) (lf 8781442902787499622436) (lf 2483200005)) (node (lf 123708011454617) (lf 12886237248) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 927836091842150430) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1062965521677123622) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3424567) (lf 9002839868166017318962) (lf 13624254603)) (node (lf 8560118009301034107016) (lf 927820693310242832) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147973) (lf 1080977171541786702) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257833) (lf 7231754255613330292744) (lf 15638257833) (lf 15638257833))) (node (node (lf 97317584773263) (lf 3375473) (lf 97317584773263) (lf 97317584773263)) (node (lf 62126769446929) (lf 954846689523630104) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080987069898670280) (lf 9371954894725486215220) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040911055) (lf 7010555458514021908492) (lf 16040911055) (lf 16040911055))) (node (node (lf 31337759285257) (lf 548892) (lf 31337759285257) (lf 31337759285257)) (node (lf 6936804533563976614036) (lf 10603446300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777817) (lf 116011094310920) (lf 1777817) (lf 1777817)) (node (lf 139104664330421) (lf 936852086518841364) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617319431) (lf 3326221) (lf 7674728330355460833316) (lf 2617319431)) (node (lf 1351717) (lf 1135017070347386952) (lf 1351717) (lf 1351717)) (node (lf 175926222979120) (lf 7600923336363444011038) (lf 175926222979120) (lf 175926222979120)) (node (lf 8929278100447367282850) (lf 1044951123972915250) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 3293511) (lf 127555697705016) (lf 95117487743109)) (node (lf 130304007577771) (lf 864783497096069136) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 12886310976) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 828750301493657608) (lf 7449960491) (lf 7449960491))) (node (node (lf 7674638256168252850312) (lf 3383707) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16174686353) (lf 864783497632940056) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206597) (lf 7822347334334842257472) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577312604388730732592) (lf 792721504877281294) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 119307280490633) (lf 810737553727979550) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515577) (lf 1409052) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 950360685974847502) (lf 1827019) (lf 1827019)) (node (lf 15638143161) (lf 11007164452) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 40133852274697) (lf 3359007) (lf 12617859114) (lf 40133852274697)) (node (lf 8412526037914533249156) (lf 1080987063388209219) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663171) (lf 9371873817837565493278) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 116011631607876) (lf 16443613413) (lf 16443613413))) (node (node (lf 113809185431687) (lf 3424599) (lf 130854635290686) (lf 113809185431687)) (node (lf 6936768500368374268044) (lf 7600869285471334072336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644899552838074382) (lf 1008922876307046484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639725) (lf 882808890184990728) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 29139004497941) (lf 864780748316999696) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308920467) (lf 7379508360984463310872) (lf 16308920467) (lf 16308920467)) (node (lf 974871) (lf 131954818023496) (lf 974871) (lf 974871)) (node (lf 1085497268139327664) (lf 1044938477173276686) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1302683) (lf 1597608) (lf 1302683) (lf 1302683)) (node (lf 12819341491) (lf 13422362652) (lf 12819341491) (lf 12819341491)) (node (lf 15101305045) (lf 1071972719723921428) (lf 15101305045) (lf 15101305045)) (node (lf 17114816747) (lf 11946688562) (lf 17114816747) (lf 17114816747)))))) (node (node (node (node (node (lf 90117) (lf 68727732084845) (lf 12349341752) (lf 90117)) (node (lf 1279072873654468628) (lf 109962706092067) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12685041819) (lf 16107044892) (lf 12685041819) (lf 12685041819)) (node (lf 778319) (lf 122606687879206) (lf 778319) (lf 778319))) (node (node (lf 9740205143287027277828) (lf 3522847) (lf 130853293113386) (lf 9740205143287027277828)) (node (lf 15503532199) (lf 1144037463741677664) (lf 15503532199) (lf 15503532199)) (node (lf 125908377215173) (lf 9371954882630858309662) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 134154580099188) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 3318163) (lf 129756331606096) (lf 113810124955787)) (node (lf 8707709976289488437388) (lf 7379562399781945344016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297862) (lf 1135030262943416416) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135039063399416036) (lf 8781587002582412951560) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 46731190509573) (lf 1134996725959720976) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864371) (lf 9371756720948718764056) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023641) (lf 131955220676686) (lf 2023641) (lf 2023641)) (node (lf 16846332147) (lf 738678309751390228) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1335443) (lf 14093884496544902529118) (lf 1099005863165591656) (lf 1335443)) (node (lf 8191210140627843104910) (lf 1008905279020367907) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557138605) (lf 864783498035593246) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976714764448) (lf 950360687451242532) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 7379454313395251101828) (lf 3326251) (lf 8781587024572645507120) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 7600743184681767469072) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486430125394151096454) (lf 1080969474960392256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 1099008065611399276) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44533509398537) (lf 3309929) (lf 44533509398537) (lf 44533509398537)) (node (lf 16040419471) (lf 8855446040869469945872) (lf 16040419471) (lf 16040419471)) (node (lf 12396716473473078722576) (lf 9298059832039456702516) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194347) (lf 792721504743063564) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 1144003925751349272) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 8265096191712208519192) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288921) (lf 9372026976508780085344) (lf 6510288921) (lf 6510288921)) (node (lf 16443662517) (lf 7674638249566820237332) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 9002812838871671652388) (lf 11074084997)) (node (lf 1008911880453079184) (lf 954868685058244672) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1564831) (lf 1144008873956327454) (lf 1564831) (lf 1564831)) (node (lf 1876131) (lf 14161362986) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 12617924658) (lf 7453250302387237781643)) (node (lf 1342130965958639626) (lf 774706006990241808) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 128107132035269) (lf 1144037461929738336) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241449) (lf 6051171642093026263048) (lf 15638241449) (lf 15638241449))) (node (node (lf 114908697043081) (lf 3277173) (lf 114908697043081) (lf 114908697043081)) (node (lf 1369155863667154960) (lf 756691609017630744) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1080987069898621072) (lf 7600959383852160712768) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129856946257) (lf 97865930522636) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028832560988168) (lf 123156241842204) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228325427) (lf 1144001175226662940) (lf 4228325427) (lf 4228325427)) (node (lf 1007699) (lf 14966390792) (lf 1007699) (lf 1007699)) (node (lf 1040503) (lf 104463537258516) (lf 1040503) (lf 1040503)))) (node (node (node (lf 9597689991) (lf 3391763) (lf 127554355527716) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 16107462768) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7121298999747529801888) (lf 9371810767442782191646) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7047258149) (lf 14966734898) (lf 7047258149) (lf 7047258149))) (node (node (lf 94567463469188) (lf 3440975) (lf 13154877508) (lf 94567463469188)) (node (lf 130304812884139) (lf 810742500590780432) (lf 130304812884139) (lf 130304812884139)) (node (lf 5302214667) (lf 1135017068803883080) (lf 5302214667) (lf 5302214667)) (node (lf 16846282987) (lf 7231862342004387381256) (lf 16846282987) (lf 16846282987))) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132504104607917) (lf 1134999475275661336) (lf 132504104607917) (lf 132504104607917)) (node (lf 8117540287063797563540) (lf 8855392024062220468288) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074417) (lf 6125057700878335901710) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969822190145161576596) (lf 1008895937332641822) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288703145) (lf 139649520484380) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728667) (lf 14161133582) (lf 1728667) (lf 1728667)) (node (lf 135255501242552) (lf 936842191719497770) (lf 135255501242552) (lf 135255501242552))))) (node (node (node (node (lf 1106053) (lf 1711436586065690716) (lf 130854501482606) (lf 1106053)) (node (lf 10551960965571011592206) (lf 116561320181844) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 855787295240175770) (lf 1135020364117164060) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827023) (lf 122607493185586) (lf 1827023) (lf 1827023))) (node (node (lf 110511187370119) (lf 3309861) (lf 7674674293757002055728) (lf 110511187370119)) (node (lf 101716168335525) (lf 1135039060579942512) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026930679425286276) (lf 1409192) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 1827004) (lf 7449927751) (lf 7449927751))) (node (node (lf 13892837519) (lf 3473761) (lf 129757942218856) (lf 13892837519)) (node (lf 16040468651) (lf 8855301925681393827856) (lf 16040468651) (lf 16040468651)) (node (lf 8781650092016033906830) (lf 1144052855360962684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135037413930598572) (lf 720654015100207116) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108257235091) (lf 89620398440472) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638464533) (lf 8265006119719660945432) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728663) (lf 138552693194836) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 828750302298963988) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 872488965) (lf 115457101795695841518534718) (lf 15973220462) (lf 872488965)) (node (lf 106113677910169) (lf 1080971125033140276) (lf 106113677910169) (lf 106113677910169)) (node (lf 1135012671898681516) (lf 1008898686111711262) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 876645) (lf 1098994318561935396) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3309873) (lf 127555160834096) (lf 1138699)) (node (lf 128104984289417) (lf 9371630615761105649680) (lf 128104984289417) (lf 128104984289417)) (node (lf 40136939708425) (lf 13825802318) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 15973736558) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10035389090457605734408) (lf 3244397) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16040583311) (lf 9372080975723843518480) (lf 16040583311) (lf 16040583311)) (node (lf 132506252353743) (lf 131953475846196) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114734831) (lf 6125057699778824273932) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268893331) (lf 11544059932) (lf 10268893331) (lf 10268893331)) (node (lf 101716973625493) (lf 9298239960631389061144) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777877) (lf 950340894362599432) (lf 1777877) (lf 1777877)) (node (lf 16980549845) (lf 7674647256766074994708) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 9002839860469435924516) (lf 13221601413)) (node (lf 319523) (lf 1080969471201927232) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 7600869293167915466782) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1044957720908464176) (lf 1892515) (lf 1892515))) (node (node (lf 9887580933094851559428) (lf 3178821) (lf 134152364916786) (lf 9887580933094851559428)) (node (lf 15772000427) (lf 86871082516496) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 12081004596) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638012073) (lf 7010402333927667777544) (lf 15638012073) (lf 15638012073))) (node (node (lf 97317584773257) (lf 3219847) (lf 97317584773257) (lf 97317584773257)) (node (lf 11879686289) (lf 7379409281792660979736) (lf 11879686289) (lf 11879686289)) (node (lf 1728707) (lf 9371846814931498893376) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 1044938477039058956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715094462613) (lf 138549404860444) (lf 101715094462613) (lf 101715094462613)) (node (lf 7986470969) (lf 1376284) (lf 7986470969) (lf 7986470969)) (node (lf 1007643) (lf 1004410478438940684) (lf 1007643) (lf 1007643)) (node (lf 17114783987) (lf 747687708834709540) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10134610055) (lf 3424537) (lf 12617826342) (lf 10134610055)) (node (lf 99517145063557) (lf 17047249022) (lf 99517145063557) (lf 99517145063557)) (node (lf 869299194036617376) (lf 116558836432926) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7852564549) (lf 1062965522885083192) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789794823) (lf 3375445) (lf 1099005865044639848) (lf 43432789794823)) (node (lf 130304007577765) (lf 954857688666898448) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053955576127045770) (lf 15033794656) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 7010555456314998652936) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 89619861569552) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 927836091439497240) (lf 132504104607889) (lf 132504104607889)) (node (lf 729159) (lf 9371954901322555981888) (lf 729159) (lf 729159)) (node (lf 132507057660081) (lf 846767998940528654) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 1080971123556745246) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 12885426204) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956932425629850) (lf 950350790772703252) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523833459) (lf 936845490254381104) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1597573) (lf 139104664395965) (lf 936856485370658884) (lf 1597573)) (node (lf 88521357615255) (lf 123158389948512) (lf 88521357615255) (lf 88521357615255)) (node (lf 1126003272882405530) (lf 1144030862041055260) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 12986944728738600517712) (lf 116012436684880) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370117) (lf 3227943) (lf 1044938479454978096) (lf 110511187370117)) (node (lf 128104984289447) (lf 1144052856904466556) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302198343) (lf 1008905283852566580) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 14161674320) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854093) (lf 3162467) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819243151) (lf 8855337954478412857360) (lf 12819243151) (lf 12819243151)) (node (lf 44535523123217) (lf 7822284277342989189172) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574823) (lf 846754804666581004) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136316053) (lf 107213927677976) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447603) (lf 9298059816646293913624) (lf 103916265447603) (lf 103916265447603)) (node (lf 1630359) (lf 139653010145376) (lf 1630359) (lf 1630359)) (node (lf 68727329300565) (lf 6567779561946705330196) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1409392645) (lf 1148553160883421374) (lf 93469494558756) (lf 1409392645)) (node (lf 123708011454623) (lf 1144013272338382900) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823350956063) (lf 810742501530304542) (lf 69823350956063) (lf 69823350956063)) (node (lf 843843) (lf 950360687585460262) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3227955) (lf 134152230699056) (lf 9597722763)) (node (lf 8560081976655523119240) (lf 864770297587531792) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874249) (lf 16912810108) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 6493884492663606050824) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114908697059469) (lf 3244399) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071961176731369614) (lf 810731499300290584) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085524113) (lf 9298086853637220974644) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040943823) (lf 8781388846397831544844) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671546503) (lf 109962102112284) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460773) (lf 94568603435036) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272217) (lf 1004399483054063624) (lf 15101272217) (lf 15101272217)) (node (lf 16443416757) (lf 7674674278363839266836) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 7231862348606289805445) (lf 3195149) (lf 1098981674178215972) (lf 7231862348606289805445)) (node (lf 1368227) (lf 1144021520621748288) (lf 1368227) (lf 1368227)) (node (lf 175926223028280) (lf 9371756724247253647390) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 116011094655026) (lf 1990851) (lf 1990851))) (node (node (lf 1206980094170578948) (lf 3293509) (lf 107764488110136) (lf 1206980094170578948)) (node (lf 1925291) (lf 9297870661063897497616) (lf 1925291) (lf 1925291)) (node (lf 8560262142083443769540) (lf 1080962878159061044) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742795) (lf 846758102933078024) (lf 7315742795) (lf 7315742795))) (node (node (lf 6493974569610265067656) (lf 3441021) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16174686377) (lf 9297870665461944008728) (lf 16174686377) (lf 16174686377)) (node (lf 64327135043605) (lf 131954281152576) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 114358605185036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715631349909) (lf 92369916772382) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437512781245633052694) (lf 139649252048924) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1810635) (lf 122606285078542) (lf 1810635) (lf 1810635)) (node (lf 16577798329) (lf 882795697656070180) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13356032135) (lf 3391773) (lf 97867943788586) (lf 13356032135)) (node (lf 6641602578041397330052) (lf 1144030866671910996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 139648580960286) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 14966784056) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 3539285) (lf 16376103028) (lf 9731956875)) (node (lf 130304812884133) (lf 7084360451406527102992) (lf 130304812884133) (lf 130304812884133)) (node (lf 100948774286038799349235726) (lf 954876382243618894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639371844329750628) (lf 8781442887394336833544) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 46730922074131) (lf 94568939913232) (lf 46730922074131) (lf 46730922074131)) (node (lf 12148170899) (lf 1135001674298916888) (lf 12148170899) (lf 12148170899)) (node (lf 778263) (lf 113263120072776) (lf 778263) (lf 778263)) (node (lf 8892402629997261095088) (lf 7674638246268285353998) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080595979) (lf 1144021518340046878) (lf 2080595979) (lf 2080595979)) (node (lf 12953526425) (lf 1080969471201902620) (lf 12953526425) (lf 12953526425)) (node (lf 8389369941) (lf 950363984912433172) (lf 8389369941) (lf 8389369941)) (node (lf 16980599019) (lf 11812470832) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1597575) (lf 1139548160517701820) (lf 1098992669026058320) (lf 1597575)) (node (lf 105014166282383) (lf 878307492533633076) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980123837) (lf 1135039055815114780) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457315920) (lf 134155385176180) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110512261177481) (lf 3195179) (lf 8560172052492199690288) (lf 110512261177481)) (node (lf 101716705222821) (lf 774702708455309328) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503794375) (lf 900825489865244736) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 1099005866588143720) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398543) (lf 3342691) (lf 44533509398543) (lf 44533509398543)) (node (lf 11476983951) (lf 131951059927056) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192777) (lf 9371810779537410097204) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573222) (lf 78074720927756) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 954862087250813074) (lf 1008895936929988632) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 103915996995749) (lf 131951596797976) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288981) (lf 8265096221399022469198) (lf 6510288981) (lf 6510288981)) (node (lf 13724904574675183108148) (lf 7674584206371291693076) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 96768029491236) (lf 4630683653)) (node (lf 123708011454609) (lf 12885450816) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114341567) (lf 954857689606422558) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 1098994318696153126) (lf 1892581) (lf 1892581))) (node (node (lf 10403045515) (lf 3506487) (lf 101167015591986) (lf 10403045515)) (node (lf 1400875) (lf 1008885487810871312) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1135020367070330958) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145189) (lf 8559919828922833928200) (lf 16175145189) (lf 16175145189))) (node (node (lf 114909770817679) (lf 3457393) (lf 114909770817679) (lf 114909770817679)) (node (lf 167130062790672) (lf 1008889885857382424) (lf 167130062790672) (lf 167130062790672)) (node (lf 1008921229322158224) (lf 9298239976024551850036) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114718415) (lf 7231916387398939181068) (lf 17114718415) (lf 17114718415))) (node (node (lf 48932092846089) (lf 1597468) (lf 48932092846089) (lf 48932092846089)) (node (lf 9002857885867424759972) (lf 927828389891653660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 1044957718224109576) (lf 761939) (lf 761939)) (node (lf 9298262528114529304756) (lf 1044938477575929876) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4764803079) (lf 3162383) (lf 8781532974780047196196) (lf 4764803079)) (node (lf 1315079680977813508) (lf 13826023502) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 106115691421857) (lf 7822284265248361283614) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 1062965522482430002) (lf 1876069) (lf 1876069))) (node (node (lf 774698310208405636) (lf 3342663) (lf 134152767569976) (lf 774698310208405636)) (node (lf 103915460059301) (lf 11275468816) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443769480) (lf 13423181896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 103364831543304) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674638256168252833928) (lf 3408255) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766697) (lf 11275534360) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510330671253) (lf 8265069192104676802624) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 103364831592462) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715631349897) (lf 878300893987373086) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 113261241024540) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 116011094360078) (lf 2056415) (lf 2056415)) (node (lf 135256306680024) (lf 103365234393126) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 9739988966106397196292) (lf 3408159) (lf 7674728333653995716650) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 1080987068958376032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 8265096195010743402526) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 116012436914256) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671497359) (lf 3490135) (lf 8707908152260916215888) (lf 10671497359)) (node (lf 8707709976289488486564) (lf 8264952072126085890064) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 1080980470345105492) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091621) (lf 936852085713534984) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190542357) (lf 13087408144) (lf 46731190542357) (lf 46731190542357)) (node (lf 1089970077883973778) (lf 98966247473176) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 103367511432038938879508502) (lf 138551887888456) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1990771) (lf 12617629710) (lf 1990771) (lf 1990771))) (node (node (lf 1269907) (lf 138549740724348) (lf 1269907) (lf 1269907)) (node (lf 12819341483) (lf 1080973869248479260) (lf 12819341483) (lf 12819341483)) (node (lf 16980386013) (lf 1098994317488193556) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 103366442352696) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 90119) (lf 14020088513050675347548) (lf 104466222415934) (lf 90119)) (node (lf 1279072873654468620) (lf 1409187) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 16845873331) (lf 16912449564) (lf 16845873331) (lf 16845873331)) (node (lf 1040479) (lf 122606956314666) (lf 1040479) (lf 1040479))) (node (node (lf 84122371432583) (lf 3178789) (lf 846774598292095024) (lf 84122371432583)) (node (lf 15503515783) (lf 1135039055815114787) (lf 15503515783) (lf 15503515783)) (node (lf 117111478853765) (lf 9298239963929923944478) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1540179) (lf 1892455) (lf 1892455))) (node (node (lf 13892706443) (lf 3375457) (lf 130855843250256) (lf 13892706443)) (node (lf 11879669927) (lf 105562780467216) (lf 11879669927) (lf 11879669927)) (node (lf 8191291231262545068174) (lf 1144037462198173792) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 114358336749576) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 46732801187861) (lf 1135014318145765392) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 105563317338136) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 139651802185806) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 747685509006147604) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597587) (lf 14093884496544902398014) (lf 15570567272) (lf 1597587)) (node (lf 8191210140627843072142) (lf 1008905283517022260) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472885) (lf 900812295054622750) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976714698912) (lf 116011094540324) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7379454317793297612932) (lf 3178801) (lf 114361021104176) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 8264825971336519286800) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 1135012670488936512) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 15839420524) (lf 1908841) (lf 1908841))) (node (node (lf 10035244958226898321416) (lf 3342697) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12819161231) (lf 9298167898639304491024) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573321) (lf 113261777895476) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735783) (lf 882793497290637324) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080579607) (lf 1144021517937393688) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447589) (lf 8855446045267516456984) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973286937) (lf 9372081019704308629600) (lf 5973286937) (lf 5973286937)) (node (lf 139104664576213) (lf 96766955749396) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 97867541135396) (lf 13221568645)) (node (lf 8265006124671624741008) (lf 1008911880586788928) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 2089151) (lf 7084360459103108497438) (lf 2089151) (lf 2089151)) (node (lf 1925351) (lf 14966669354) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3506497) (lf 104465550524466) (lf 1155085)) (node (lf 1342130965958639626) (lf 6641539514444890226704) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912455598217) (lf 1135039058768003184) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145161) (lf 6124958618387998687240) (lf 16175145161) (lf 16175145161))) (node (node (lf 97317584773261) (lf 3252619) (lf 97317584773261) (lf 97317584773261)) (node (lf 1369155863667154960) (lf 774706007527112728) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 696403) (lf 7822320312737077985344) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 101164465455116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330573028832560971784) (lf 123158389325852) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825623079) (lf 98967321215004) (lf 3825623079) (lf 3825623079)) (node (lf 679963) (lf 1004380791624548364) (lf 679963) (lf 679963)) (node (lf 2023667) (lf 114359142055956) (lf 2023667) (lf 2023667)))) (node (node (node (lf 10134560903) (lf 3227925) (lf 130852890460196) (lf 10134560903)) (node (lf 99517413531813) (lf 16107724912) (lf 99517413531813) (lf 99517413531813)) (node (lf 869299194305118384) (lf 8855337962174994251806) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852630117) (lf 116011094704184) (lf 7852630117) (lf 7852630117))) (node (node (lf 94567664820356) (lf 3457359) (lf 1044949475376562256) (lf 94567664820356)) (node (lf 130303739125901) (lf 900814493138354192) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772278987) (lf 1144024268058640456) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 8781388844198808289288) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 1597475) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 1144006674530418712) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406036) (lf 9371900858127027437632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507191877809) (lf 7231862345302922264590) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969822186296669536392) (lf 1008913529518686238) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703129) (lf 864790088797028380) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 14966439950) (lf 2056395) (lf 2056395)) (node (lf 134155989614776) (lf 1071950180540858410) (lf 134155989614776) (lf 134155989614776))))) (node (node (node (node (lf 1138821) (lf 1711436585663037532) (lf 1540256) (lf 1138821)) (node (lf 10551960982613777399830) (lf 123156845821987) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004373065187498) (lf 1144027563506122780) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2089183) (lf 122607895838776) (lf 2089183) (lf 2089183))) (node (node (lf 84122371432581) (lf 3326245) (lf 101166881374256) (lf 84122371432581)) (node (lf 92919941079177) (lf 1144046257687216240) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 864790095776448564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 14966833214) (lf 7449927719) (lf 7449927719))) (node (node (lf 7600770206283894702214) (lf 3490145) (lf 130857453863016) (lf 7600770206283894702214)) (node (lf 12819243175) (lf 9298023783451228373008) (lf 12819243175) (lf 12819243175)) (node (lf 1712209) (lf 7379562419573154644020) (lf 1712209) (lf 1712209)) (node (lf 1135039063399366828) (lf 6051171644292049518604) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 117110136283283) (lf 734173610880778264) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864357) (lf 8855301930079440338968) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023647) (lf 139652204838996) (lf 2023647) (lf 2023647)) (node (lf 2007157) (lf 855771900063236116) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1409359877) (lf 1148555360443678942) (lf 16375873652) (lf 1409359877)) (node (lf 123705863954585) (lf 1135006070465789987) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564735) (lf 1080956280149770270) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 14161313828) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3326257) (lf 8781713125362212110384) (lf 1006739467)) (node (lf 128105521160329) (lf 711647907975233552) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874309) (lf 14228455508) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621357445551800392) (lf 5239505895649074839560) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 79724190736521) (lf 3309933) (lf 79724190736521) (lf 79724190736521)) (node (lf 855780697633505422) (lf 711652306021744664) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085573265) (lf 138550545711156) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 7231862344203410636812) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671562903) (lf 13087637532) (lf 10671562903) (lf 10671562903)) (node (lf 134702591025317) (lf 9372026936926361485336) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368537) (lf 116009215262728) (lf 14564368537) (lf 14564368537)) (node (lf 16980549813) (lf 9002812830075578630164) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 11074183301) (lf 3293449) (lf 101166076067876) (lf 11074183301)) (node (lf 352291) (lf 1080971125838446656) (lf 352291) (lf 352291)) (node (lf 35738356228145) (lf 8264952079822667284510) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990891) (lf 14161412144) (lf 1990891) (lf 1990891))) (node (node (lf 9887580933094851559428) (lf 3195205) (lf 1098981675520393272) (lf 9887580933094851559428)) (node (lf 11611234443) (lf 7600770206279531741200) (lf 11611234443) (lf 11611234443)) (node (lf 128107668971721) (lf 927840490828185652) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 8781289765007005958152) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 114909770817673) (lf 3375485) (lf 114909770817673) (lf 114909770817673)) (node (lf 16174686381) (lf 86871619387416) (lf 16174686381) (lf 16174686381)) (node (lf 1990867) (lf 113262583201856) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 1071960074803331084) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715631349911) (lf 138551552344092) (lf 101715631349911) (lf 101715631349911)) (node (lf 7986421799) (lf 123156577386524) (lf 7986421799) (lf 7986421799)) (node (lf 104576584825608356753915930) (lf 1071979316256817164) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 765702107344224292) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208351879) (lf 3473689) (lf 129753513033766) (lf 11208351879)) (node (lf 125906229469349) (lf 1008922875703066708) (lf 125906229469349) (lf 125906229469349)) (node (lf 869298094524989600) (lf 123155906297886) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7852564517) (lf 1071972722139840568) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961376916589078724614) (lf 3391829) (lf 15570796648) (lf 9961376916589078724614)) (node (lf 130304812916909) (lf 1008900884195442704) (lf 130304812916909) (lf 130304812916909)) (node (lf 1695823) (lf 16107536496) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 7231916385199915925512) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 734173610343907344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827363070096) (lf 954857689203769368) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 974937) (lf 9298239982621621616704) (lf 974937) (lf 974937)) (node (lf 132506789224625) (lf 7231871352502177021966) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080612379) (lf 1134996726899245086) (lf 2080612379) (lf 2080612379)) (node (lf 12416622745) (lf 927847081589604380) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 950357387842568212) (lf 6510321749) (lf 6510321749)) (node (lf 8523833451) (lf 1044931881311469616) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1138823) (lf 1139548161054703836) (lf 1071964474192019524) (lf 1138823)) (node (lf 88521357615247) (lf 139649520787582) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126004372394033306) (lf 1080987063388209180) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 12986944728738600517712) (lf 122609506451536) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261111941) (lf 3309863) (lf 1071960077219250224) (lf 110512261111941)) (node (lf 101716168335497) (lf 684626310076760080) (lf 101716168335497) (lf 101716168335497)) (node (lf 4899528711) (lf 1080962877890625588) (lf 4899528711) (lf 4899528711)) (node (lf 16577798375) (lf 14966980688) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898509) (lf 3195235) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040583345) (lf 113259361976336) (lf 16040583345) (lf 16040583345)) (node (lf 62128917192783) (lf 8265006135112823734324) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 7010402336126691033100) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283269) (lf 810737553325326360) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740197) (lf 9371846792941266337816) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023575) (lf 138554572243056) (lf 2023575) (lf 2023575)) (node (lf 68727329300533) (lf 6789140490831622602772) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 2483134469) (lf 9408965512754617893054) (lf 846773497975144484) (lf 2483134469)) (node (lf 106113677861009) (lf 1144021519816441908) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341855) (lf 900814494077878302) (lf 8523341855) (lf 8523341855)) (node (lf 942187) (lf 116011094556710) (lf 942187) (lf 942187))) (node (node (lf 10403029131) (lf 3277107) (lf 846777896961245234) (lf 10403029131)) (node (lf 8560118005452542083208) (lf 900799095143366672) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877768) (lf 17047027838) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404841) (lf 846753704886501384) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 88520417992841) (lf 3285391) (lf 88520417992841) (lf 88520417992841)) (node (lf 1071961176731336846) (lf 864774695634042904) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132505178546321) (lf 8855446060660679245876) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773452495) (lf 846767998806310924) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 711652314142883974) (lf 286748) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 134702859460757) (lf 864777994168942620) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777865) (lf 950357387037261832) (lf 1777865) (lf 1777865)) (node (lf 139104664461525) (lf 9002839851673342902292) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1105927) (lf 3244301) (lf 12617809956) (lf 1105927)) (node (lf 1400995) (lf 13423370312) (lf 1400995) (lf 1400995)) (node (lf 175926223028272) (lf 7379562407478526738462) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990819) (lf 950363986925699122) (lf 1990819) (lf 1990819))) (node (node (lf 1206980094371930116) (lf 3342661) (lf 8560226100085774745656) (lf 1206980094371930116)) (node (lf 97318390292645) (lf 9371657637358869921808) (lf 97318390292645) (lf 97318390292645)) (node (lf 7969930299079227113608) (lf 1135006073687605300) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 738678308946083848) (lf 7315742763) (lf 7315742763))) (node (node (lf 7674638247921714299016) (lf 3506557) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12953460881) (lf 9371657641756916432920) (lf 12953460881) (lf 12953460881)) (node (lf 102762089264516544363790356) (lf 138551351017536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 81373390077966) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 119307817394325) (lf 94568940027934) (lf 119307817394325) (lf 119307817394325)) (node (lf 11437512784544570589206) (lf 98967589650460) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 2056413) (lf 1004399483456716814) (lf 2056413) (lf 2056413)) (node (lf 16443580633) (lf 936838893184614436) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1122313) (lf 3440925) (lf 7674674290458467172394) (lf 1122313)) (node (lf 8412526040113757855906) (lf 1080987063388209187) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 8855364983772758523934) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 116011228954686) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 3359063) (lf 107764890763326) (lf 87420906365063)) (node (lf 130303739076749) (lf 7379508356586416799760) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 1008919577772163150) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 96766150443016) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 29139004465171) (lf 107213927612432) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308936883) (lf 1144008873553674264) (lf 16308936883) (lf 16308936883)) (node (lf 974919) (lf 116561655005256) (lf 974919) (lf 974919)) (node (lf 1085498367919390896) (lf 96766553096206) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671579283) (lf 105564391891008) (lf 10671579283) (lf 10671579283)) (node (lf 12416524441) (lf 1135012667535654940) (lf 12416524441) (lf 12416524441)) (node (lf 6241820701) (lf 950367283447365652) (lf 6241820701) (lf 6241820701)) (node (lf 2072827) (lf 828760198708920370) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1204363) (lf 9335178535360133824700) (lf 13959954512) (lf 1204363)) (node (lf 105014031999119) (lf 13087703092) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 1144046255204073500) (lf 12685058221) (lf 12685058221)) (node (lf 123709890896033) (lf 1826976) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 110512261243017) (lf 3244331) (lf 107763951239216) (lf 110512261243017)) (node (lf 97318121808009) (lf 6641512492847125954576) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 12886278208) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 15570985064) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 3178857) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040419495) (lf 138548129792016) (lf 16040419495) (lf 16040419495)) (node (lf 53331750363153) (lf 7600959377255090946100) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503521126143666995278) (lf 6051198665889813790732) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7822230218758660702340) (lf 1008913529116033048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460787) (lf 138548666662936) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973385289) (lf 8855446078252865290324) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101521842143284) (lf 9002749779680795328532) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 6789203550022498926628) (lf 4630814725)) (node (lf 864779649745617040) (lf 13087801408) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953575583) (lf 1008900885134966814) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 14161330214) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3350935) (lf 936852088532107314) (lf 11476787339)) (node (lf 163830118498314) (lf 1134986279256293392) (lf 163830118498314) (lf 163830118498314)) (node (lf 128107132035271) (lf 1008922876038611028) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388489) (lf 8781280757807751200776) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114910844559503) (lf 3482023) (lf 114910844559503) (lf 114910844559503)) (node (lf 167133284139057) (lf 1080947480969052184) (lf 167133284139057) (lf 167133284139057)) (node (lf 1080978823360086160) (lf 9372026952319524274228) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9372026984762366017742) (lf 7674638245168773726220) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330428896601853558792) (lf 113260637044764) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9002857885867424759956) (lf 1008893184392282140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 1062965519663857672) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 1098981673104474132) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617368583) (lf 3293455) (lf 107763145932836) (lf 2617368583)) (node (lf 1315106070263537698) (lf 14228414548) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 106115691389089) (lf 8265006123018195828766) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315726437) (lf 1071972721737187378) (lf 7315726437) (lf 7315726437))) (node (node (lf 79174300680324) (lf 3424585) (lf 12752224318) (lf 79174300680324)) (node (lf 95119232770189) (lf 1008898685172187152) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443753096) (lf 954873083708735560) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 936836692550746120) (lf 16846266603) (lf 16846266603))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 97318390276241) (lf 954855490180513816) (lf 97318390276241) (lf 97318390276241)) (node (lf 134705007206549) (lf 8855365002464456196160) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107217) (lf 936836692953399310) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 119309428072601) (lf 864780749256523806) (lf 119309428072601) (lf 119309428072601)) (node (lf 3825639449) (lf 116559775957020) (lf 3825639449) (lf 3825639449)) (node (lf 1826971) (lf 122608164126734) (lf 1826971) (lf 1826971)) (node (lf 135256306679992) (lf 11141382182) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 9740205138888510980100) (lf 3440927) (lf 8560172049193664806954) (lf 9740205138888510980100)) (node (lf 1368103) (lf 1135030262339436640) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 9371900839435329765406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 127557510332520) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124972175) (lf 3539287) (lf 8781695128555888640080) (lf 113810124972175)) (node (lf 8707655931444491223180) (lf 8855247882485865283600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967695) (lf 1135023665873649748) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 1044938476770623496) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46730922074117) (lf 1008895936393117712) (lf 46730922074117) (lf 46730922074117)) (node (lf 1482805) (lf 8264952076524132401176) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 139651399532616) (lf 1777875) (lf 1777875)) (node (lf 7852679219) (lf 8781532962685419290638) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269899) (lf 139651064332414) (lf 1269899) (lf 1269899)) (node (lf 12819341467) (lf 13825064988) (lf 12819341467) (lf 12819341467)) (node (lf 16980353237) (lf 14161182740) (lf 16980353237) (lf 16980353237)) (node (lf 2056435) (lf 882806692772347960) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 155655) (lf 1711436586065756268) (lf 114361827065936) (lf 155655)) (node (lf 1279072873654419468) (lf 1597612) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12819259563) (lf 17046683676) (lf 12819259563) (lf 12819259563)) (node (lf 778271) (lf 122607358967856) (lf 778271) (lf 778271))) (node (node (lf 92918464454791) (lf 3195173) (lf 7674647272159237783600) (lf 92918464454791)) (node (lf 1035920284480454790) (lf 1135039058432458864) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1026937276696404162) (lf 9372026940224896368670) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449944167) (lf 1728700) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 3408225) (lf 134154378182736) (lf 10671480967)) (node (lf 12819243179) (lf 7600923328666862616592) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125297806) (lf 1135039059036438640) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152620) (lf 9003056017858387312648) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 83418980840614172431630340) (lf 1144003925214478352) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412517) (lf 7600923333064909127704) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 123159530176596) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 792721505279934484) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544365527102) (lf 1071986464424575084) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 1008905279020490804) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472877) (lf 11275583518) (lf 139101174472877) (lf 139101174472877)) (node (lf 1013431976446263456) (lf 950363985986175012) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7379454317793767399558) (lf 3211569) (lf 8707908134668730171440) (lf 7379454317793767399558)) (node (lf 101716705222793) (lf 8855121781696298680336) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453701) (lf 1144019869743693888) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960349040712) (lf 1099009165123027054) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10035389090457605750796) (lf 3178861) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16040583335) (lf 9371954874934276915216) (lf 16040583335) (lf 16040583335)) (node (lf 132505178595529) (lf 116560312827956) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 936836692819181580) (lf 16175194343) (lf 16175194343))) (node (node (lf 204823) (lf 89620801110044) (lf 204823) (lf 204823)) (node (lf 103916265447573) (lf 9298167903037351002136) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272277) (lf 9372081028500401651824) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576181) (lf 6789203541226405904404) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 846777896021721124) (lf 10000375941)) (node (lf 1008911880453030032) (lf 1080969471201902627) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 17114325151) (lf 7379508364282998194206) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 950367285326413872) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559947) (lf 3522881) (lf 114361155321906) (lf 15944059559947)) (node (lf 1417387) (lf 7084261372214724771856) (lf 1417387) (lf 1417387)) (node (lf 128107668906181) (lf 1144046258022760560) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145129) (lf 6493893499862860808200) (lf 16175145129) (lf 16175145129))) (node (node (lf 114909770817677) (lf 3449251) (lf 114909770817677) (lf 114909770817677)) (node (lf 11879686313) (lf 6641539518842936737816) (lf 11879686313) (lf 11879686313)) (node (lf 679955) (lf 8265042170506912530496) (lf 679955) (lf 679955)) (node (lf 62129856913489) (lf 882808890453426188) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954929301) (lf 131952334995484) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228325415) (lf 105564391079964) (lf 4228325415) (lf 4228325415)) (node (lf 1007691) (lf 122606285062156) (lf 1007691) (lf 1007691)) (node (lf 2089207) (lf 127553281785876) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11208302727) (lf 3375385) (lf 134151425392676) (lf 11208302727)) (node (lf 95119098552453) (lf 16913031292) (lf 95119098552453) (lf 95119098552453)) (node (lf 869299194305118368) (lf 9298059819944828796958) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 950363987328352312) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3539279) (lf 13960183888) (lf 1171471)) (node (lf 103915728511141) (lf 11543904272) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197963) (lf 13825835086) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 90169080578056) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403094675) (lf 734170311808974864) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607913) (lf 810742501127651352) (lf 132504104607913) (lf 132504104607913)) (node (lf 9002984002601856041108) (lf 8855446067257749012544) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 7674584203072756809742) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161576584) (lf 1080950779503992862) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526453) (lf 12080021532) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 122606285127700) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 11409817642) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204357) (lf 139105067245805) (lf 936853186835775550) (lf 1204357)) (node (lf 10551960982613777399822) (lf 123156846370912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004373065187482) (lf 1008922871206674460) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1826975) (lf 14966816928) (lf 1826975) (lf 1826975))) (node (node (lf 92918464454789) (lf 3162407) (lf 882808892869345328) (lf 92918464454789)) (node (lf 128104447402149) (lf 1144046259834699888) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026937276495052932) (lf 12080971828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798631) (lf 1062965523690389572) (lf 7986798631) (lf 7986798631))) (node (node (lf 1187857) (lf 3514795) (lf 130857722298476) (lf 1187857)) (node (lf 11879637135) (lf 9371810759746200797200) (lf 11879637135) (lf 11879637135)) (node (lf 53331750412361) (lf 105565196386356) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 6124958620587021942796) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 878288798956634136) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864341) (lf 9298023787849274884120) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826967) (lf 131956428636256) (lf 1826967) (lf 1826967)) (node (lf 68727329415253) (lf 936836693356052500) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 2483101701) (lf 1148555360443547838) (lf 7674593222366639472676) (lf 2483101701)) (node (lf 106113677910161) (lf 1135006073083625524) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592287) (lf 1134999475678314526) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 14966620196) (lf 876647) (lf 876647))) (node (node (lf 2885787659) (lf 3162419) (lf 129754184122416) (lf 2885787659)) (node (lf 6789194545579406164104) (lf 92368640638992) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120437257) (lf 15033761888) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621357445551784008) (lf 720652915320127496) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 88520417992845) (lf 3342701) (lf 88520417992845) (lf 88520417992845)) (node (lf 1071961176731369638) (lf 92369177509912) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132505178595473) (lf 139650057355316) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773485263) (lf 7674584201973245181964) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268893319) (lf 98966985670684) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025301) (lf 9372080980121890029592) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272265) (lf 950350789967396872) (lf 15101272265) (lf 15101272265)) (node (lf 16443547861) (lf 97866467393556) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221666949) (lf 3326217) (lf 936852087592583204) (lf 13221666949)) (node (lf 417827) (lf 1135012670153392192) (lf 417827) (lf 417827)) (node (lf 1441187619047669808) (lf 8855247890182446678046) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 14966718512) (lf 1925315) (lf 1925315))) (node (node (lf 1206973497100812292) (lf 3227973) (lf 12617973816) (lf 1206973497100812292)) (node (lf 15772000427) (lf 8264852992934283558928) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013001) (lf 954862088592457780) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 78074452492296) (lf 1925227) (lf 1925227))) (node (node (lf 114910844559497) (lf 3391869) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953460905) (lf 8264852997332330070040) (lf 12953460905) (lf 12953460905)) (node (lf 1728659) (lf 116561118134336) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 12617613324) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094462601) (lf 139648916504604) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228276263) (lf 131952670539804) (lf 4228276263) (lf 4228276263)) (node (lf 1827037) (lf 14966423564) (lf 1827037) (lf 1827037)) (node (lf 16577896681) (lf 801730904363253796) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 130853024677926) (lf 13355835527)) (node (lf 99517413499013) (lf 1008922877850550356) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 131951999451166) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1098994319904112696) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961593089371192508422) (lf 3424597) (lf 15839232108) (lf 9961593089371192508422)) (node (lf 130304007577741) (lf 1080958478233501712) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028331806735) (lf 16912842876) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930667) (lf 7674638242969750470664) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1220629) (lf 878288798419763216) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1008900884732313624) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 9372026958916594040896) (lf 729111) (lf 729111)) (node (lf 1085498367919587536) (lf 846773496498749454) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1946378259) (lf 1135014319085289502) (lf 1946378259) (lf 1946378259)) (node (lf 106115288604825) (lf 954868679756480540) (lf 106115288604825) (lf 106115288604825)) (node (lf 8389402717) (lf 950360686377500692) (lf 8389402717) (lf 8389402717)) (node (lf 17114833147) (lf 1062946279820984368) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1204359) (lf 1139548161054703804) (lf 13154648132) (lf 1204359)) (node (lf 105014166282395) (lf 139651064365182) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953559221) (lf 1135030259721961500) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348696) (lf 127558315409512) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92919001391241) (lf 3326247) (lf 12617908272) (lf 92919001391241)) (node (lf 128105521160359) (lf 5829855753602429288464) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217785703672605851654) (lf 1135006073419169844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 1062977070374420584) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854089) (lf 3228003) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040468623) (lf 116557896908816) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412305) (lf 8855301945472603127860) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438324303) (lf 7674485122781442850828) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 810731505810817156) (lf 810731500307120152) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 116558433779736) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002143725928598) (lf 139654083887216) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329169461) (lf 846766899831537684) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 7674638258362913259556) (lf 4630618117)) (node (lf 123705863905425) (lf 12885426211) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581247) (lf 11544018974) (lf 1581247) (lf 1581247)) (node (lf 942147) (lf 950367284655325222) (lf 942147) (lf 942147))) (node (node (lf 11476770955) (lf 3359031) (lf 7674674294856513683506) (lf 11476770955)) (node (lf 8560118009301034123400) (lf 9663905808) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614661) (lf 1008919577503727694) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 7010393326728413020168) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697059465) (lf 3342703) (lf 114908697059465) (lf 114908697059465)) (node (lf 1450033) (lf 10200776728) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 9298167918430513791028) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718439) (lf 846773496364531724) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253401) (lf 1335324) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 900806791724777500) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564270233) (lf 950360685572194312) (lf 14564270233) (lf 14564270233)) (node (lf 139104664461493) (lf 101165002326036) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1006706695) (lf 3293453) (lf 104464611000356) (lf 1006706695)) (node (lf 1466531) (lf 1008916278633300040) (lf 1466531) (lf 1466531)) (node (lf 1441187619047669808) (lf 105563719991326) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1597603) (lf 950367285460631602) (lf 1597603) (lf 1597603))) (node (node (lf 95117487743115) (lf 3162439) (lf 114361557975096) (lf 95117487743115)) (node (lf 97318390292621) (lf 810740301567524880) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 1144013272942362676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960523) (lf 792721504474628104) (lf 7449960523) (lf 7449960523))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174817457) (lf 810740302104395800) (lf 16174817457) (lf 16174817457)) (node (lf 102762974726248130400632852) (lf 139650862661696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488242360368) (lf 738678309348737038) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 101715094446217) (lf 107213927727134) (lf 101715094446217) (lf 101715094446217)) (node (lf 11437512784544167936022) (lf 109962706092060) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1810587) (lf 950357387439915022) (lf 1810587) (lf 1810587)) (node (lf 16443580601) (lf 1071946882005975076) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13745036271623) (lf 3522845) (lf 101166478721066) (lf 13745036271623)) (node (lf 8412490009117514285188) (lf 1080987066810892384) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 9298086841542593069086) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 122608298721342) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956871) (lf 3408215) (lf 127556100358206) (lf 9731956871)) (node (lf 130304812884109) (lf 98965710602256) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929432590) (lf 1144027566593523790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 97865662087176) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46731190509587) (lf 810737552788455440) (lf 46731190509587) (lf 46731190509587)) (node (lf 133602810945683) (lf 7084360455804573614104) (lf 133602810945683) (lf 133602810945683)) (node (lf 581655) (lf 123158724870216) (lf 581655) (lf 581655)) (node (lf 1085498367650955440) (lf 936852086116188174) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10671579275) (lf 109964250382408) (lf 10671579275) (lf 10671579275)) (node (lf 864792845361676440) (lf 1144019866924613660) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369885) (lf 1062965520469164052) (lf 8389369885) (lf 8389369885)) (node (lf 17114816755) (lf 936846589766008882) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1335435) (lf 1139544861982818492) (lf 1062977066146562152) (lf 1335435)) (node (lf 8191075032088930599054) (lf 927840490224205876) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980091061) (lf 1144052852273938460) (lf 16980091061) (lf 16980091061)) (node (lf 1013431976714764496) (lf 950350791846445092) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 6198790635083801870468) (lf 3260715) (lf 8560226095687728234544) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 7084234350616960499728) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503843527) (lf 927847087629516864) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 15571083368) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 3211625) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819193999) (lf 139647641436176) (lf 12819193999) (lf 12819193999)) (node (lf 62127843385361) (lf 8265042163909842763828) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735787) (lf 7231790286609372577804) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087049461892) (lf 1080971123154092056) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 139648178307096) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385241) (lf 9371954912317672259668) (lf 5973385241) (lf 5973385241)) (node (lf 16980549875) (lf 90169885884436) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 9463472261) (lf 3293443) (lf 846774597486788644) (lf 9463472261)) (node (lf 1008894837821472912) (lf 927847087293972544) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 17114341567) (lf 1080958479173025822) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 1004410480452206634) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3375425) (lf 1044938479589195826) (lf 13624270987)) (node (lf 163834346430498) (lf 1143993478645252112) (lf 163834346430498) (lf 163834346430498)) (node (lf 128106595147913) (lf 1080987067146436704) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 76974940848136) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 88520417976457) (lf 3506547) (lf 88520417976457) (lf 88520417976457)) (node (lf 167133284016144) (lf 1134990677302804504) (lf 167133284016144) (lf 167133284016144)) (node (lf 1080987069898670224) (lf 9372080995515052818484) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 8781442889593360089100) (lf 1974385) (lf 1974385))) (node (node (lf 10330573011789929414664) (lf 116559171977244) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9002839869819446395028) (lf 1080950779503951900) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1007709) (lf 1098994316682887176) (lf 1007709) (lf 1007709)) (node (lf 8523800691) (lf 12617678868) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2617434119) (lf 3375377) (lf 8781587017975575740452) (lf 2617434119)) (node (lf 1315106069256880132) (lf 14228676692) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115557171361) (lf 8855301933377975222302) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852597349) (lf 1098994319501459506) (lf 7852597349) (lf 7852597349))) (node (node (lf 774698310208405636) (lf 3457353) (lf 936856487249707076) (lf 774698310208405636)) (node (lf 130303739125925) (lf 1080956279210246160) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 1008916279237279816) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 10738532360) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833321) (lf 1008898685709058072) (lf 132503030833321) (lf 132503030833321)) (node (lf 134704470204565) (lf 9298086860234290741312) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 1071944681774759950) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6789122479188201341064) (lf 878307491057238046) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543129) (lf 123156845821980) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 950363984509779982) (lf 1728715) (lf 1728715)) (node (lf 135256306548920) (lf 103365502828586) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 9740205143286557491204) (lf 3473695) (lf 114360618450986) (lf 9740205143286557491204)) (node (lf 1324114368157466630) (lf 1135030264486920288) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 97926681115941660810297348) (lf 8855446048566051340318) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 129756533588076) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892722831) (lf 3391835) (lf 127557308317776) (lf 13892722831)) (node (lf 8707709976289488486540) (lf 9297969740255699828752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532717199) (lf 1144030865128407124) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 12617580552) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801155093) (lf 1008913528579162128) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 8855247886883911794712) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827033) (lf 116562057658446) (lf 1827033) (lf 1827033)) (node (lf 111830139851395719213236274) (lf 114358739402766) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1279038238836817932) (lf 98967590559796) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16845889725) (lf 14227767324) (lf 16845889725) (lf 16845889725)) (node (lf 138553499295956) (lf 14966489108) (lf 138553499295956) (lf 138553499295956)) (node (lf 2056427) (lf 936849888300892216) (lf 2056427) (lf 2056427)))))))
set_option maxRecDepth 524288 in
private def p36556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115430c875110154a162a48560a507243c48652818db61d6c8e8527f8b46492430b527d834e070293dc20324f321cc434527783da06948f3820ca4eb44bc0e05273885a1152938c60d08921cac41940a9836612742cb40a7814e002c054526f8ff61834224882ea4db17ec40c526b889220ca902c6bb240949a643c895924cf22fc22a51ad8d2619c48d652658ade185a931d0c320aa3efc1bf926183a6433a92fc7a10f5e497639887370cb1496e3d187b10cb14966395882c8e4b1f1c306879f0f521fbc392525782f648262a292088e4b20b438fc71f0e4a196292ac601223624144ac88792231494e2dc81e2a4231814908525192b22412908c617120a256443c8957242148663029218a49f17dc91252138bee484a916c609245949360fb80f1043d48562cf85452429492e88d924988a6243448788c4a46b17b491a52478b6a1b143f15245886e119a921c905248325644ab523f8fd2446c482923d92b2255c919523b8222080291cc7e9246f18143e18431104948d60bf9144a46718143e18435104948c61698658a42710cc909522f8b46185a916c5ab0bf2188a915c8252453255c4ac88bf08a5489e2198607243317bc8f59219129e15b44a889070c2d48963e184312431482e304920aa447126426d522192a2253a90fc95311de155a90ec8f1121e255440448ef928e23ba90dc5f5228b15142cd8557228a446a90cc6050fd247ac4129217929e25444ad52158aae0704476c8ed12a221a2909c6050fd247ac4a7895110f6256c908c20d0af22092907c7fb0f8e183421d882ea41b23b44a8887aa41716c48fe52098aae23bc4a388750405481e349882ca27f202430b913f129d48163e3860d0d6219643fc871f1059480e2a487af0dc61962900c78d101147fe3cf87a90cb12206487888090e7254443951fd8bf6188a8fdc5950fbd47e6217912723ef114c8fac87923e7256445f51f18ff647be22291ed8c1a1f1c41751eb8fd220228f4c1ed224e479e10191e590f2478e4ac8870a3c306b489151df89d217aa386c6090e1947763e391db8f6647662d587de84bf00f412f488f80fa223c4a48846a3af1a8434f85968fcb094c35087e4a3ab0b2c32c51d3816e036a8e8c6710e0d473e09880daa39b0cec8e5c92f110d039633c881881c3038400680e4a3931e1c2cb51c78b2a07928e2c6d90581097602e8249238a09fc314862f04ba46fc16051c58492223c44889491296221444d825d0c560b0605882c0a38717e42b251c18b6a1b2c3f0448188e212028dfd179110946f612b83990f0a0dea469c90311a546ee8b58884a373011c0cb51b7893a009a444c4710aa611fa131c24901620af444e89451112098a88ac257222946d60568113019546ce39f8702a36316a42cb51af809e157c0cf51ad8eb61b323f2c073050d1b9602786e48fbb1f742c187e49243251449051ab83fa07ec01351a9886e102a429c94b10a5469e44e883b22d120de41b8008a34b044c19d51a3911e25248d0c8a50675467e343919d8e921aa28cdd18b068522be238866b0aa61202437c251009a0ec413d4845929222ba40fc84510dd205e40b85d5103d46660378596891f11d4247494380e6165a49ac6930d9923464688935128520f649789288f371df4468883d12861e6a161c6d5049a0b0a44cc8991292232a497c94b114d210e421892ea2d7252444742c3815e45ac161492784a2014434182789127249c379483b9076224a8cbd1930daa228c48dc6391086246a8cac47700de140434d84a2a3271b5415f51918e06463e36e86df0bd5463619e918b911e25244525189815e0af28c3c2510f0a1a0413d800f06f5461644891839296226a45ac83d116946068bc8850a2ff11d40288683091545f623a80510d0612328bdc5ab0acd45e64a48898a2ef1b8438348b1929622c28bac92d10af240c42b517390aa233e4a288cea2e30944028868304ed24ae495916f928a22228b6c6690072098a48bc83b122e18e28b5c6f311322524493470d8bf2169c31047098e1218f43865169849a017413f516792b221e28b2c67b1029458e8b3916522c5459e8b18d790a3235ca8b2c51f0a26360a8b1cb15163614445885161a0a20e447dd515f80b21a2413f515d818217aa05dc57f0afa02ec8adc0bf0bd5237e49e88dea2b318242d785330c41455e30485b10c4545563059134a2a702dc16b80da9c93131c25c85969c8f39247238596a2a31b8c39e514f882645363ff87fd0cb1452e894822709bb07dc01344d789ba160426b46e588ea157c33f848e8dc71b9437185eaa29316dc0f251478b6e079a8a2c9070d5f254447646ad8d5e18a4356514383ee030a8a0c873227f2544483513d89ce142a15ac25104a60ad289dc3e9032607922b9c5790ae6209289cc2c7068e0cca89bc7f5058e1084208513589321422899c7fb106144c61918410a25f21e44ac8866a25b2094206c881121e25820f4c6e90bd5077e0f4858503bd102e20685e9081544ae34386d90e3944a60d881f5044d449e30381ed223d449637c87010cb1448e0fc8220a24316442c1809d09b1447e2179118a23b0fa40f2511b8c02166c2f68616a23306a410651178c0214842d1861a8c27168c30940b9816a02e42f5511582d20dea889c24904bd3ae68898035005e3ae2889cf2d00563b8a888c04701b9) (ReplayFast.packedGroup 6 0x23de4a5892891b7251c46d48bd92a223da0b1c95102c5210645e8840920322f449b48ff917a249246ac8bd11a9218e481886290bb240c42e484d9206213231cc9490c71125e4a48496906f252441b48fd929224c242dc94910b51dfe49f877e8c73244c31c48fb923218e247cc9150c71173648085cc91ef23fc2e6457b91fa15ea46dc8f90af5236647d857a91af23dc2bd449791ae125a431c8d9092d210646d849682c7218c0b140099082002241cc83900110836303820ca6df168c30ac6010c294db61cc878502d60dea9b5c1ad044120a63028828a23f181c88f52078c1a481a4acc52712b1478630791e0a3fb18348fe48af807622ba8e2c24d2389461e1d09186a2671834899513d8c1644f213dc25104f509e61288278890f11d4243448d88ea12323c5c54d0f1505b62a7816c84eb094413a427784a209da139c25104e50a1e12982868c4b182431246238c12188a310c6090c41187e304861e8ad315242b445638a92158a2b3c5490acd13ae23c84ea891311d4244448b88ea122a282c60b0a09189e3048626894711dc25145078c16141a281c60b0a05142630585088a17182c28548358c1a20d2416c60d105920c6306883086f7095c1bd42258c1e089210fc60f043d448e30791228443183c11042238c1e088a417c60d105d20ce3068832a51b1fbc8f647cb8f964a32894c60f22514da60d581e0a58b1f7c3ee93030f8a4b12113c60f044d4d9e24d8596a6cb082c2e484f2a6c7126429484da8c27168c30081c32556184a9b0c5b526bf1b143ed52078f9a481a9aec60b0932165a9adc1e303ce062c975524d8c1e493225fc4bf0b2d487e3cb921ea6b318242da85310c4d4d3e3cb934ea6af07b4951521f8a8a17dc90f535583da080a9a9c6770d994d463f485f7101144fe300913ea43f20240c2921ea40b1f7c3f187a3240948be300922ea69f17dc904534d835a4b3a30bc6010c2d4d2e93d81bc929f25444a78808a693181c0d2820ca68f09047f952bd84a24af29a2c7ad0fbd47ce0b7928888a347cc22853438fe61fc432c48dd928e2372988d3110fb94d0695581bca67f1b1429a83590ef21ddc37d86f50e4e4cee32c91ff0f8a1f6a464c6fb267521de4648876a67b17ec96e533b8dea196299cc1ed22312566396913492af2564302895710494cde30491fca4b3183492c48b3928a22ca99ac6db0e0d4846908856f0ada24ba999c7ad07da1f72998c229035a183c1ac80fb02b2087c042808d03ea1372966c5ad259944d6307810b226915562a28554a65f183c2fd85b3045a188a2b0c56109061c1a97ec179260e1162435d2fd10d54cb630486230c3e4cae29b823ca65305ec90a528b885e4a2c94d51f58c0e47d2993c49309694ade2d592b6a64b17f40e25323885e4c6a990c7e30d2e165a98fc7c70fbd4c760c28202a4130614904483f8012240c41f531b8be207b495ac60725694b363dc92cca63319c432c5317834a07022b2c5490bfa159298ac43308a54c4e9458904a6231d6c40b51198c0e10d488c530f8a8a05bc2ab530d9f4a074c84652fd928e4bf2478c90f11e12186464886091c3256447041c58fea107c3d68818837b07142b781bca52b18241169294a6171f6c9469204a613172c2df8202a60f0704982d2a911854ade2a492b6927b15bc2b683d4927724f449d51fb8b0a47ea981c7c90d621f6a980c5970fb61b1425151ef8fea47ba97fc7f5088e47b297ec8c308b14bee1f687ad102e4bec3ef52b78f564ada97cc60f2246499411352d18b3e4b42966c5490bfa4b32078c1ad0c1e08a410f81e703c603c497c52fb8df61bd495252f983124baa486c90d121e231422c51f78c0e47da97bc54925994bd62fb8179258649e40e0492f8c0a24ba915c60524554bce0ca818d004d4bc62fe881ca4871e9432c512d8c0217bc3f49242925f44b4106489b913624bc19d52d98c1a4b62977c5d50bae103a8fac20d23ea115a976d1f308a94bae0468085004d4ba61b5846c916f256445b52e78e624b8a972c49311eb256447a857aa5c71f2c3e68658a5c30dbc1e852df8b9648ca2b2c5ad0ac94b7630485310b5e187a463c8c9118d4b6e4af88e5927a239296cc7ef105d4b5e03c81c2a5ab1ee42fe8818a5a70ce422c52d182f60702951c607086a4a8a921c8252486185a967c60f088e448a966c1930ac94b2e2a685eaa5931a6436652c78fd248ca962c6bb257e196294fc41b253d4b0e0bc8202a58301e40df52bf8dea1fcc40a52bd8cee09d28f1c20323c6255a95cc60f25714a8e3f492a322314aee2d0851d0c294ae621c9122a56f17f42b2522f8be248ba932c0fb048d21e645f88c512b2243c43c890d24ca08328e1c54923854ad691781a512220834441c8c911054ace20f900ca56317a440c52af87a222e64a388b8a55b17c42d1922f03824aae48492a9928e21aa953c79724294a963e487c50cb14a8e2069232a5431fa4914529f8fea206294ec8bf118a25644878879121a08342e08616a3ef47dc1065229886248a491b51f3a3e6255a94dc8bf08a14a663078443224549fe30285f124fd4a5e307929588864782949c60d088208842f4882ea4a3494443c52918ff21fdc32c528f803a038a946c54d0fee1e2a8bdc54922f54a2e4ac8879224d49ae306926aa51315242b252878bde180445f8905129a)) (q (ReplayFast.packedGroup 6 0x4904411871519ea042c8fd822691f73364a2c8cd9241e00262fa817b245e241c43980090405210638888fa801307c40f785cb02f617d491789070d5e155423885570f1a24249548905248218042a281a7129206fc64583d900624fb4572807900ee339450180090f86208c47a87130e2a2102572caf128aa2b92a2cc5f502f648bc48386af0aae1e342aa8909255224143008545045e069c4a481bf07b2322c90793ed188630d4a2ac7c3095623d2303cbd919b2181c5b68cf9245e24148b392410412483ca27460797b250f466c860716de51645b9460799b2483ca2a81a502f634144a483d90c0d52060bd85f5245e51fe483887326a951560f692a3086a4c6c6814607834a05ec2fa85450c0e0824682931b245e25241e58905120e242464588f50d5e4aa42ab8555037e1e3425593ed28a951f6295872d0eed51ee1ee9214a8f30f9ca3bc41728c951d621287ad08ca51bea37881691bb1fbc39287c7251a20b422e845b262112d648389090d5e237495484b4a8e70f740e05471a7722412a37c7690fb951b621b840ea8d70114247546988f217aa21dc43b28cf1cac899546586ae518e21b8464a8c317b430a5251a4a2446aa2fc78d253d10362068828a8bb1fbc3e3928d105a117422d931f0fc6206c3d4879f0d265122a2dc6c30fb9516691f9457a41e2dd2a2acc3519c648fc67254538d264a42a28c82f10664c7c3f187f90fee1a4c3398658a5b34b7c5ba843b25b122ee45d88b91102257496f544f99fe4b7c61d544d85020abaa25c67928931b6c32c5447a2e611f29f8c0e927e213d2a22c6cb0fc5510e1698410a88303a410553ed80ea06e49f69364a87f0d3c232543da87a2db42d18cf8a87b167c2cd8b6ea13b23544464735a13a154c7d2472f8e6a1cbc32c543b83da0832a1cc4a30b2d50de0c28fbea86b07dc080821ea8671e5c0c28fbca86317ec0e2542f89b2157c3f0542da506185a962c5fd0f564b12a15c4990a05452e926914aa8534d0c40a5427920e4e4643992212721509604481af27f9508e3e2878aa843012c244541f8b720fd4a0c941d8b2a078aa0dc6c726654b162dc83f5258950662dc86c707ea1f8aa0bc6c707ea1f729cbd3970aad505636387dca827089ca08c101020e009aa07c7f5083e2072449c639112548163e39204a81b494430a540b87ea502604b81dea80f1fbca02c7c71059500e2c0859303c950063e19392a32f1c548cb53ff8d8619629fec5b907ea07929fdc6c90a6a0da426b82b9009e4fe6341848ea7ef16540f353f591ca242a9f9c1ad03cd4fc62e4820aa7df126429f53ed88f615529f5c7370e6247fa9f4c5910a154f9e025848aa7cb1e2488a48d98c0a069c3e188d912c2208a9f1c4f125b6208a471c1a501d206fc95488e2a7c302cc06f53df8b2a08829eec6c707d61f729bcd3790aad4f6e2f9817f0f2e155a9ecc7ab25094f5e2d487af09064a128b6d16d25a14f5636586c309154f4e03180a0a7a302849e7c017032d4f363d983eb0fbd4f2e3fd882ea79325740d388daa78f239443f530f8f1a4c3a25ac557037e1e342bb84b50fb94f163f48822896b1a9425a53c38b221f8a9e0c5c710454efe2e58824a77b0b4420853bb812a121426a53b9a2ce490496fd2df22314ede32c84e50e42140a9dac6d10cba1aac37988f7123d4ece0fc8226a76300740cb516d903e258a471c87d11c645b29d1c435274648ca8f9c78d23e513fe37184ff09d54ebe24c8504a75b4c0c9a18818a757124c27948f98d5223e448f53a9808a12229d3c0b301c54e962fd93a0a74725844408210a74316c430f539f81fe141a9cec0ff02b14e6e0d281ed04154e662f8861703da24148b3820aa6c7026c2da86cb26c54e5e35789070c2d4e560d88026a7271fa44125391a61220229b2c5b50d964d9426c4ffd89623ff29c7c95310114e3635287e0a71723fc35453898cfe122a9c3c5b10c4d472e88991cb06894e162e484f2a707198c8895381836205b29bfc56922fe0f029bec83f11f5218e43188faa6f719d4245537991da06fa9bbc8ab06754dce9b981c2a6eb0144341827aa6e74aa4484861aa6e31fbc41653658b221f829add28525120654245533f8d961f7297ec04f09154aee95d80cea5871b2c26b52bb90722152956c6c50932134a901c5ab24054a7602292778cf6122a92bc041008a158a034c0690b2d48262ea9284a40717e430f51978f86208a8c9c78d0dda20128c4c7a1240545b63019364a29716b49ad45618a9215828a2c3e125f944ee126919692a316d499f494b8bea48224a4c6012559251e300929c928b181c93b493f8bea495a43cc60110f11e6e1c1879a926f183c8a549318bda4512494c5f72585249630092ba84bf19bc12f40a98c1e02a2160c24b058124663338480922b09348c44913849a464a487c24922d9240e2d6913a841f181c107461b8c02186a1b8c24f06e109fe125827e857b093415e42bf849a0afa162c24d058911f6238847c88ff11c423f44f38c0613ca2abc5450aad18663008618904b1814412420b8c0e082a108c6070421209e302882690471814411482b8c0a20aa27cc60309f113de30184f689e3180c27844f58c0613d2130c24904c1096e124825a91b3243c46c4839928a20e2432c94510c9212e4a2884a91f3252c47c48cd92962332443c94b110d) (q (ReplayFast.packedGroup 6 0x5ec2cf81ed24e94f7e21b8468a5274f7c31185830b0a4a4a9efc5d70baa11049ef8441105d52260bc8f90a5cb180c97254878b5e14cc313548582f63e42994c5f5034e4ca2683c4191a0d4d260f69348a907042c1114f0b82fe3c2aa3fc64d0e0d51ee27585eaa42b17cc90a48e38926238a90ed21d0aad51ce3fc8834a8bb441c863838720c151668b78854a8ab1b2429a84d6a89f1614311543d82ca06d2a14c04d27eb1a0413d53558dfe0bea93ac1a524ea4d2296fc04f091d184e03c861291c701e447144cd8b7e185a25ec4cd097a165a34bc6970d2a165a957c5ed0aad28363398a0ca55b093412f5271a1e6430c1c39054856b1f0c15a8614a41b19f417a827aa40b03a450151d18f0e4452785c5f3289d342e05882bc9a0f10dc681c2c7082133f616382f899c70b1c2094ce18b5e188a66ac4b1202d31063e18c35a55e25725b9d183114d280e7858ec1023a3d624b9c5210c31254e2f8935492a310bc0d4894708a500260048ce8929351ac26948fb87ba4bd2475c179129123763db8816896b210c37944a78f8e49c203bc17928e500265b48cd900ee08cc11d8bd90012129c25a8233186e48342fd82330b624e8446e897310c61e3498188eb0fba4c7c35d8767142a285ca1448eb88ba117c94688171032285450b86fb268512d666c8cdf0b6223ac25a83e70f1a23ec62189d513ae481247dc86325bd23ae0bd85f511d63104a278c3291d705ec2fa81a5241e280c68544b58b620f9c98f8cf0894f08cc11d8aef187e218c3c684a71a0e17ec94f44a790c61e340f6859f269e334c2d883e7263e4a8c684407780ee2da215ac9571209068635887dc80ef01dca1e8bd911d60ad44a9419b8342003c0cd42b599d60ad466c436782f6252215ac4a711f608bc0d3817b0bea2b9c25a89510f1a155c9bc86af00ea241c645861506ce1b1c28682b50eee1de415b869d0db6281c8ff49518fba1b1466d48fb894e05ec2fa81a712a21e343d688fb242a0f7461949518fba24963638c8a894f0f64253822f034e05ec2fa92d110d24aa435789090aaa185423d850d15ce249428b8cdb19ce16d495644a787b205ec2fa8545047e069c968886710d24aa435789090aaa18548b386050f864ce447a89d513ae129c4a88c3492a723ac5ec8077287a002466c8d01034e05ec2fa8b7319aa4ce461f89530f1a1eb490a83dd19a533563e181a70c0a05ec2fa854507b2117422f921525a21e3443388692552205c47a86af121212442aa861508f6143425387f5253e33842eb85b50822134c16991d096e7069c0bd85f510f621f48b386af255224142aa855725a206fc30a878d07b212bc3ee8c8b0d963382479d3f509ed237662189d513ae237203bd43d17b2002466c8cfd00ee2dcc5b887e9243e51e45b34077a87a01dc4798cd4896b01e4492851d0969335668186050f86069c0bd85f519c606fc968807507b20f7466a8c8b06ce1b1c3ee82b90f1a0ecc47d846508723102671c54510ce21a495488f50d5e242424885550c2a11ec28684a719c64fb62da86c509a523cea1e88f327d9513e0d3879728f54fb63f4921f28f23342953c3d92477069c4a440779a02341c3f4921f19a60f9c0bd85f52236241c35785570f1a155448492a9120a18142a281a70f86252447a81bf00ee322a67eccd928ae23ae5ec943d001223ac66c4a0394064a9c66b48fb83da24fa475c8eb11f623ce0bd85f52236241c35785570f1a069c4a48c8b07b25052475d20f1a1121de2fa947f223501de25593ed19c100265ec8cd9001201dc5b688770bf608cc61d823b15d6282450593a112ea33fc99c87c3086a21f444092a912c220a40e28715199e33cc0bc83dd0a4a06f403c8cdc90ef08cc61d81ed19fa483c9518cfe80ef3364004807717b1218e0d281ed0b3e05ec2fa93790aae23ac479916710ee48ec105407780ee2da4119873f10c648340bd85fb0bea069c0e2929f18661e34a3d520d82f617d421a894490c708cc43189d513ae310c4bac5fb289d218e0d281ed0b3e05ec2fa8cf1251a218c216878d041a48342ab49738bf608ec4b9897515e2513e2d8945ca5bf483c57852d9a25e4ce203bc23300ee337e61b8ae583da4a8c6774077a41e33c2004cbd919b201dc0048cf90be22db4a1e873f0c2e24148b39241241e069ca278ae5199e05e41ee894895cb1eb41f3895392a61f72420c83f1081036e02480da817b02f40134a118f5a1f724a9c41b12a62836338881694070f7466b4863a51a117422d87dd102e19c440b87ef0f8e4cd4416400999b201dc5ec943d10c608bc6758b690012110494649538fea106c0fc8439082245dc40b48638bea218c5b78c3d02f607b48f3911911f7483c6824863986e446c48294812482459c96f92d90f8e2dd2402c10b0a1501de674807716d11dfe27e85408c0f1fa490f40778c0e50f45ec8cd911f630f4681822f15da069c5088a0d02f617d42a2943d241e07e421c8d050c0a1fa43e1921f19a20f9c5018ae50f1a155c9bc88eb11de23c403c8077248223d44a98825104620141e187130e221c54378877f10c5280ea1e8a0295cb322c57681a70a8a2b9443388eb037e01e49f68cde95cb1f0c302873f248223d441184910e1e1c5467a810b0a12089c2c285950fc21b2c2a14a0399a20f9c3e187e9034e070490a88670f1a) (ReplayFast.packedGroup 6 0x37746e98dc71c22383c706837d063e0cac1928e051c32380c36c953f113a45bcaae8e01078a0e6c7054e77a37e55726eec44b0c12183c6ee8e770272090a73bcdcf1bc937766ee956f1bce373c6f2844b0c12183c73b8135048539de22595b10c12163c307857f1d1a09040f283b12ba53776ab78de71b9e112cab38ddd2b7255b473b85dd0bb657641cf95e6abb356e4ad895d399160c9415755678896559cad895d2aadf373c6f38e1d2bb21824307844b048604e46f24de7aade57a46f38dc6abd355bc70755e7863e104aaf1c6d9057d577e3be83709b9f373cadfce1d2adf112cadf4dcf9c3a56c46458dcf2bc6043c745956f0896182430783fb0482577c72281b71b862454015805700f65796425889cabc7112cab355e1ab62163c2bf83b12bba0792aefc6090c1e564412155dd8cee5772ab6c6090b1e183c2bf956cabbb0a940218276ab530a64ad4556f9b9e55bcaedce8d2bb3393c2268e72ab23025c120556f8896559c087814b1d1655bc01a844b06fa370c02b959100f62124443955cab2318243079590aadf38bc22586090b1e183c2bf956eabaf01f4aeac84d1115574e1a88c8aaba31b34ae7c6450e0d386e42d80ee9bcf0df41d283a707260ea47008de71c16386c01a866d04c2057c3be95cd910a21141b855cb8bba176c68155c9865a1a7439e55c78d3a0a1aae2d5390665570e26880a2ab83176c2ec87230dd556fe1f6959eab7b074c12055bba8b20982adcc1352acd56de121813f03c956d634c8286ab67019c0318330ab63107474555af8c12183c1208e1cab5b22148bc91c4ab5746fc13042c38cce0b0aad4c6992b4f019c14355a58daa0b12ad1c6d10de55686277912aab3f18243078240ab3b044402b807aab37129429c55998d72565e14182b09a8b16846a25459a8b2032aacac5f10b4253a2ac9c857019556460db8240ab1f0164abc558d81620b12ac5c1170675562636c82c4ab0f1d24ac2c6870d55560e08780dcab03157c96f557f80ba55e2abec05d04fd5396a728884aaf71a4c305860d0db61d6c39e55798d1a09faabbc6d92a8d55d636c955eaae71cfca9c557180ba1a2413f556f876255b60f28240aad7186430d85bd0ad613caab4c7e30fbe1ac492d54618b365182ab3c6090c1e090aab2c7c30b3644b2ab1c84b1151558647f8896aabf02c4aa3d5470675557601a825aaab746fc16255598b66188aaabc1a9086a22ec1eb55558b721f8aa1ec43d216e542404f41c9839250f2066c03708fa45cc0665553805e444a495c92b0de552ee34394baaaa302bcaa454bb8cc652ecaa7c035222555368bf848b008a0ae2aa5c4c522fd552636c833f2a8f2dcc162554580ba1a248c5c33f231609faaa1c6290c5e1bcaaa0c07d11ab2354427553f815e0b1285bc43d216d5236249850f09e542de117948ca0930d5411a84629f671e141bd4fab9f563ecc8248385216d54f601f812d29e941066bc850f1b053eaea9e8fab07164102a9ec37f07023e6aa9dc5111aed35ce28a851b1ae554e636d8702aa6f140c2859535826e150aa99cf911fb20e2c80155319f8a41841c590d6a7b316ac2fe93d88207040c8a144cb899619d4022848caa5f19c433c87daaa5b168430d552b8a5e0d943b955298b5a02340c881e0aa4f1b0c3f055258fc20794a91c0450cea132c24550278dc219f416f87069fe3409c7f8874f2041548616e951f8092038aa8ec2df2a01546e49d890aaa3317f424755158b22160ca8a55178cf619fc40b551589b2134c0a6853eaa27003c06e40a580820292a1fc3e3287d5446010801301c5543e33e82769e3f00e401e80351e3d54361ad8464aa1745bc130550984560882a83c239266d54163408274aa07044c090940d041545962fe87b522ca4a1285cc86910e607fa821c3871f9140f61bf8fd89f5b0a741394fa7803a067a7c9cfa71f5a410c1c78f929f5b0e341c58fac9f4f42e47d383912079540633e8274840f011c0cf41ff83fe170410354ff954214845cd54fd8bfa1bec3da8814a9f713d42de8614a9f3012ca7a54f7822e3d82a7ac0b301b953ce05b80dca9e31de427e8770a9df0b1c13d54ed84a6094415954eb809a01442b154e9a8e2185aa73c24b049e0f4aa72d179057d538e163840b29b25372278c5c709e153869ab8c4ea9b74a14a6d9288a9bf449440d54dda5124a140b494db809e065aa6cc5d50bae1042a6bc2c705f5103621a840d2671535629a86c909b5534e14186a29103220499c54d18b2606cc28294cf89ce009aa66c5090a0e164c2f38226a9971b7c27554c98b52136aa63c0470096158aa62d34310354f9620893e50815530e33882b289bb52b4112822303661372a60d2e3106503ce07980f7004d023e0478087004d4836024920ca97f4a44973c82f25ce20c2a5ec53f2039184e28e8612a9771aaca5cc8ff111952de0d481ed086a494410654b583f2088aa59c5850b2613628ddc663222646ec13f545581365152a58c45d201952be3e1912ca95b07d40d88220a9571e5c49853978bda4e5aa54d09d08f94e060fa9380a94f06c495c54a5858e0bfaa51c6ab00fa52864268922a93f069c475549d89fa14faa4dc03f01b952660c28f90a42b05fc90a5497858e102aa4ac5e51061524e38a8828a92307ec1bd548f8f120dea9cac1b32729523607d8222a917)))) (q (q (ReplayFast.packedGroup 6 0x23044399308adbf4c4c88d56dd8f72470ab6dc44d1fd15b665f4817f18255b5e12b825508155b56a8b848ea5e31ee4978537f8bfa4dfab69c5d5105d5b46483887312a55b3e222913281f303e4b0656cd86665b2e0368286ad934da401356c78cf619e494256c5808e0662b61c8e71106082ab60c34b02a55afe16492f2ad7b0994163841d05f559b62c885830d9259b2b5dd60d05f15ae604b836902b55ade0798152a43b17cc90e56b5805e0982b05c1fb2c155ace2ea8414ad63107464556af8122063c0ef56ad885e47d60d491f48c7318e44a04085810a58340ab5175a2ea1bcab55c4452d1f1074b4756a9883a4032b53c8c708a95a96222969ead470dc43168260ad4302e4275569f883a525ab4ed4c701b95a6e2429257298e53ac0295269a4d20832b4cc5ef0c2d5a5e480888cad2b069410556938e5a1dc2b48c2c705f95a3e16394d8ad1b0994181568b835e46c2374c6e90bd53dd67a08ef502223dd2b44c2dd23a51ede33d84868f4f1edc3d38658ad0f099406282f8ad0b20ec42a515d8b5e149430f46e98ff6457420886e909d55a0e3878832a8cf1114a3351c38b4e470ab40c5af0932149426a51b788ee46da8bbc7f5082244dc8bb49498a4a12642d78949244559fe4298848acfb230c22b567b868e3362b3cc71f105959de296870ca43b05fc90e5675835247da458ce9100b2223a448c89111620dc2b39c83f112959c63da8701103959be2949154acdb026c26d566b8dfa1a0417e566980925882b33d047216a0e147d85665a3ae0a1ab1fc63b2c7d149e293810c9bff38bc6ff83851cc5598e9208828acc3131426182b927f301449fc565f8912121c8bf80450cea0ae2b2ec75d1059596e0538edeacb30eacb2bc04d04f159560b7965384ca0f02b28c60b0e7951fe2d391c3271255ba8d8c49d236118fe31f947eac9f094412a82f8ac9b03dc1408330ac97099417c537f8f724dfab23d6470cf617ac3ff8702a6f7130c9bd564982d20e5c1bd56478cf61b7c3815645869e118ab21c67d04f159063708702ac7f191438154f79dbe53dc7f9563d81d213cab1dc063013d58e617a87089bbb1a041748ddcac6f0bac3845635a0563fcc3a49024ac670bbc38456318c7e1934381562f81fe14229fdc09b27f558b633e827aa47b10d491e562b858e4f92b14c70f0669589e07f9154ac4b0b3420856238dda0bfab10c68104f1587e1638332ac3b0b1c197561b8212009ab0cc36308c9585e37b8658a7df13649f784d6a5bf19ec96f45078a0e142c24c8542a8e754e4a398702a2bb18343fd915d082158561a48464a6ff4a242d4937eac2709441dc45618b521582b08c26d0781488e2d78525244549d621991f70b9648aa91ec1a7038249d443385cb247933de6218cf701d22bc2b07c4770a96165ab06c0d701b2009a9b4c5ad03164da2b05c37302db06ac0b6541d8b0650729cec3590a5e4e7268ecd210e2a3472b04c55321e5581e26d84d50cea123a4e0c063007e028a041c9bf1382009a040c0810002020ab02c1052279580e22194b4a89f088c11285d7289d4ebe29493aeac031fbc41792e70b064592affc52d0c4216042c285050bce087aafec64b04a60954328873d065d56e62f894e8a42b1e5c90a4077834e01da9d1c1a9274554ee37095b8a08335cc82054758a2a54ea9e6c3e728e94eee2d493ba8a8f16ac9e641638a8e058a24bc473092d484e0f69212abe71834af955fb884a57b2a84c1ad2a11072603281c88207139c0815521816e54827d6c0431f594f6e2d8931e84bf167c9ed42498492097a48cc037123108ae0d6822aaadf169cab755078b66541a949c233252550a61db9428a99f0dd43e5497592ea482a278c71509e2209a43bc18510ed48463f484332421142628485070942533a95cc239245908ae11592b8a36315248d844ff8bd602fc27f55f9a69e172c90f55f783f2087aafac229035a079c92692eaabe7152c23b85b90f8e165aaf8c43f251957be07f8538abdb1eb440b55eb812e1b3290ec797243943f62d385f9250943ee23c84770a5a03fc2824fb5a1f6427c3a290fc9f3b3e4c7da837f1f3957a614e8276abcf52cc8a355e1904a576e2bc820c86c3109c1b0846cabb3296c2878a54a7db11d423b93ecaba70a7c6f355bf8b56158aadcc2d90e0d56de0c285f523d156c63d685b907da4c7aad7c41d04ca0eeaacfd5390e061b74416556f8bf2158a9ffc41d058e09c417c493f8d724ffa406c59f127d201e40385bf101955b604e86cb0571559ea38952caaaf1824307823eaa1f51c430c52b58b7e172c95a4e458cf20f02705c04b1c0b19ec2474087810e51326f2c7270e4619622bfc57f1d15373e19382b69b87095c12a841292071f0caab457f9b9e112c304860f1c16543cadf844b0afe5784ad7457fab7e373c22595b106fa18242c7860f1916559c1fd8e1d1c5e3914121959f027e04bc2bf89031b8637941da802f1c0a098aab3d5bf2bb5543eadf8dcf089656c4304860f1c3a090cacf813f0afe0ec415c8c8aaa171bac32c518b935a264c4eb931b1425457e02e918a9d23092c8af4e0b9c163872746d4b90d513866337950a9c230124a874e0d8b3653a2705c1450485381632d866f0cda3a44700c04b091d379e33b8ddd809209da2bfc6090b1e183c2bf95b703c5373e6f38dcf2ade) (ReplayFast.packedGroup 6 0x5fae2fc925728fd5fa63d897e78ce21f72b6dd0052db63feabf2c33d115220ecabf51a7a34e0b02ae6c62b0c6a573413057e389d21bac2f480c2aa17152c2a685df0bc2542a3cec66b0f39563636a958c91a312bc23e48898b66189a3cec553111223443ce57e18b0a5f6ab51c89d22de22ccb5157df8c8a1b32700c6751c015f7605795a4afb71f9414380710b2d5f6621b969ea1830e4448750538e8a40aa7dec015001a028a7d4c2df2bb93e5e7d48f9720a60e2481f4fa9a1823ea41c38fbca1830e441c290c0afaf3fcc7b081131e515f5600a800d013d5f4e3a295a2afa31d0cad155d58062575403e57cf81624714be6c0ef10ba228244bc89711465f2e13f8005058925162198944a4fb0f7c93e57c98a665f1e2d7861eaf8b08dcaac52d78b4a4b5ab2dc10f00f2596aa41c43d29054abe0b792aeaf8704dcbe0c1f5043d5efe11c95588b7b14b42de57bd84fa0cd207ac1af045203d410f57bbaf760e2c1c290baaf773edc1bf8faeaf733e441c28ff8af6f5ec49f78542a18741547df838521855ed677f84b121c55ece1d19114af6316d42d88542af5f13942854b138ea612cc58957ad8e921d3c8874463886e118abd5c9052f531c54bc657a78bda17c45ff57a583da4952aead5d504915e8e2fb8d90a2b308c48ac5201a402470abd0c6610962020446a847caf3f590c17f8272af3b010cbcdc67704f15e662a78549033d53f6a7e90ab0e8e4292a7ec74b0e9243fa921c5fd29fa490c40a5657876e595abcbc0570056044403e57958cba1a24259874d0d555e4e0ed809eaefb19bc44388cd2efa0982bc8c5172cd91ba622381f90ff61834374513183f21fec898926aa5ef16b497b569b8b525a6a866c23900113856860905306fe4332709ce131c2a17aabc7d72d1cc1255e3f4843303da49a422a857912ad5e36470924109e948561f09214ae431f243e2865923fe5c82bc5c6e10dba1042bc4c5b90fbd3e66adf87ba9e5b0eb4b104f1f815a033a78ecf1f1f323c7401d8f2c9f3300cc01b8f989f2b3e541c4904aaf0f475ca1c57858fde49b21eac7c307a95e0e1a697819bca1dc2bafc17912895cc6210973088c70d2420c8462abdb10a4af655ff8bfa1fbc40a4fc99f92436c1c59066a783059c0cb52db8a9215343dd457581f60d2c1138155225206ccb0644f589ee13d42ba93c08b7b03f4aff82310ba6175c2828593043d13e628b93f1120a5d7c2de42118422083c2bb85790b92172c27c92db10555dfe007800b06f6191c143577d82fe11fabbdc02b0cba5de6258847cac5b0b7cb164d47821e5c3c6a3851f1acd4a7e2fe87ab253d5dde21892ed24715dd621781a92ee707b493457718a6e4e1aafac3ed01e303c40fa95f4aedf0ce44868972aedb167490f576b885a4952bb4c17b12895d9e3f7873b28095d961ed844ead871b0435b9290a7e323848b393f0a9f721fca7d88e50ad613da2dec6190c3616f4b61566d8bde18629e3d385120a4f1aaffc2312bfd4abe2cd92aea9a314d4b3649c1825a2702980d303260148462f79210a7d306c4a6848fb834e23ea9bcc59f26f120ce9f48832aec71adc3ed576187425d463c287baa78716049e1572586ae5c7ab1ec1a92e494f1e07485172ea2186c2e085bd0ad6083c9e3963cad8715bcb61575f8b821862b61c0e92d8613d2baec7c72eb71cecba45759868e3262babc3db08a55a9eb538910aeab1aec3f057538a3a54b2ba8c5170c324e14482574f87b649d2ba6c5b50d8a1f6c3ee966d07ed5d2e2e288f492a30f6c4a85749888a20ca4a7d1f708a6172c4a788c0ae8f1b1c3f1495792ae22fa943d1672482209c41485cb2bb5251e92092868ae71a043dd44cd886622fc462894724824a0c2668572ae8b0f643f057438fd25d061ed9228ae7f0bfcb2182f8ae7b10dc86e573b8f921f8ab9cc9050c315cde49f82b8ae6b0a0c15b57338cf21eeab98c2c706960bfab97c7fd0ffe24fc8a687c90fc13dce3f4880a9e2f3c5c08e8f72ae5b153c2a6837a8c7318e43cc44f1905215d4278572b8f8e4c7cb94c7db0d8e0fdab93c5a307be2542b08c2d10185021e1a88086a56b0f8cb08492f8b46069421a87c329d24ad42e0892eae4b1f0c49757238d8a135ab90c6bb0fb94e16470916701d20844107857727095c7e1f38464ae330274b8c570b87d25c2ab8ec09d03c95c5e35e9716ae370124b4457198b6e52cc0f248ad915a0cfab8bc6b30cb151a62a59468ae2b148430d5663acc62412b89d16f2a9d350e58185171a855c3eb878b030a423522b88c51d0a1e2c1ab87c51d0a362c2ab86c5ef23d5584e12b9612ae1702748a4570980ea079224fc49f0d454dce28e807926e5586e082961aa7e303a49f8857709ed5c1e22292e6ae0b10dc8bb52cb8cb2453496554fb90fe459c472890529f55c0e3649170ae03051c0a28778ad6f0d44b5b56af87d25abaa6bc34b29ad5bfe19482b2adfb013c26a53f78b064fda9ded1ab277a009ab7dc1ab031207822abc17b0aad5be60088023032d594e214965291b7236c48445c38b86236ab7bd2890ad216a48bf457b8926170c2bd56f5a4565b86b708452ade70d747f956f1ac1a054ab77c51b0c355bb64808896add7158c9c49288add350b4462560b8312582ab73c34b2dcb0b1c1964cfd869633f2b71c15302b6039c28684f2adc3)) (q (ReplayFast.packedGroup 6 0x4b5a9fad4eb27e9633e1298251056147f62fd861f23fa1ee4c6792cd2dba0654942823d0a6649dabc3c4d3308a19fca3553b78b221f149db494392865e1ac6ec7dd032a4dea994c3df265110fe11c843f2da5636e0f6880ca8ff0044b7c947eb1b30094009819728fd479690191c321fa013c9bd420d83da254c8f2820cb1af13442a141e983d21052c6ad4190d8e0d4cb9086f50e461dc2c69c43708d55ece3c297b2b1a31f2435887e2a2931654890809d0dca4522a25c77928961ddac5ec5fd0a924f643d592b70fba476423a8675009e5be42c687c90f8a4f0432c9343317951be3d6946ea7a301049e8546fa8de11b2974c23525d15de60189778b19f1ee4aff58cd83ca025c121560f803600940da960eb19716ac3f158c9834e631e1ef967d25ad514e3e3913328a620baa28c7c728a1631611b9770b1834d6496e85f900115416c608bd4a75b4f643d585fd2a2e4eb2a80d5012a0a205ac61c17931855da62fa9768b18705ec667532ba45a4cac901471f8f421c7ac60c17f02f22f72955d2ab24f962fe676852b19cd62f68c788148e0b19c43ad8704b177015c258807d29421ab23afc6db0ebe1c1ac5cc67527cd5f3605884ef2f9a0b12ab0c6890d5655848b458b791fa1c72c5ac14301c162ce1e28f84b1635074aaa58ad91a662b2c57c14101c162b649186a6839f01940e7809eb07f1a2402e983ea5930a4c96458ab8d120164c1f58a9894a4f9aaefc15f2bbd629e3fa8814a39f02cc8e758a58d1260faaf4c0432bd1628e2c887dab143047c588589f8f8a0deac4ec64d0f75626e423916b1d2162667d98414b12f0a6c3ee589592422272c49c3b327e9624604b987e89e713cc6c2588f9b0a044c9d5588d88a6230c954927cb1170f844755287868e0be243fc433250d13d6441896310fe2394074871509e96226337847f213b42741245887848e090c0d693b2b10b10bc1ef948ab1074e542cb587f8b7261fac40c4930a2613da9dfd3bf28c161fe1fa81e6a6171f1c985587d8e8a1d3c74c482583da49a422a8579117e2304920887326122092c3dc17b0aa961e62fe92b70f564f6440a804f24ed61de219931ab0eb08bcc265663acc648ba9e5c7c7279561ce11d9156b09717e42d387b321fa612c9ad564583f217aa9c7c3e7263d23be3ed87df127e0fda2abc5f50aad172e47785cb271d52560bc83e1292a07fc43a8873255223040de812308b15256090811f260b116498281bca5e706549794833a92a20ca1f1c3e32c8961c601f80a130df005406e586d82de07fac35c5f502f60802c34c6cb3089189e2d882330c4d619e3e391c0b0b308cc99b52f3831a5042908d2f32511479e89d907e92af07b4908420f8bee10cc0f68957216a484cc2c8113071e479c10758658b6617ec30f87ab27b24adc0c8983926f61f72c31c237241561860fc81ad04520882c2fc5b907da0792afbc1ad045257dac2ec7bd2f11616e0d68443276557d62dc95f4b0b307b4219820510e2459c920943b0af24e4ac2bc35508d5615604881e4b0a71ecc97b585183f63ecabe1c1ad04524934be192eaae13116409483d92e1149ce073811324e6089aa28c43f07e616e4a28584f812e0792092c0e70249613607d9602acfb4aa4b3e584b8cea1f6ac24c7bb0fb5611e0d59252b08b16d426d56578d02595c20594d907421e144938f98b0871a04b2b56d38f8e5b4c8ab57798cc25de2c20c1f90ff6111c20857cb8d1a1b64be542c1a2d645e48b4862f058160fe13f95610d513e067c08f7d09623b3275cc0311d7160f637f97eeb07719c438148358892042c41a85e50bd2142c2c98226b07348b40e991c2b06f5cb488a87890bd5451e04e9146b06b06ac0c497f2b0670be466c5341a682185ac18c41b0fea112c00485fd0f562062924d249245d60be2d1922f121260b69548076b05704440df5829816a0372c13c6d5302a02bcaad582584ae095420a58238556077ac10cf2302223b5ac0fd17301a55ad60d78068ad435a842f555bb8cd256ea9bcc66d2d694c9e1298255066142d621981ed0fd248ac46fc57923ed21b624986030b4a15140bd85f526f206fc3c6886710da23d446f87bd264e1a943ed45bb834e01dc0bc886710d223d443985c50b76080a823c5ab091907de0fb821ea07f411c1c1838d207d411e823838721694af614f92bcac4b009c8d5962491bb1bec46e581d87b647e298ec5f526394d36114934cb03708b444454458b720fd4a2258198be247a2a11c659229a1e8c1ba9422b02f0a5cada41cd83ba07342cb4fad85ce3eb2c0ac6692a9d604e0d6822d2bed1c962fd8724a87f105c21b943eb02318ec34c980f8f761f82c06c5b107ce17ec21295fb0f5a5fa434a575f8bee5d7a97dc5b925f5602e1ef927eaffb07e4bfe55ed8dfe57b2c04d6e908a950b62b6942cb00f490491c58058f1a4d42c01c3eb04ca24fc1585801886611549dc88be8e4b1c949d257ff8fd25fc2bfec443226d5fee17f83b105f95fe61f081792fef1f0c21896f4acbb1f1c93747258fde1f1cb2e872510294fae3989404a6e31f1c9f59370afeb0fd48e057f387da494a9dfd78d1209251e4a39400899b22fc2668879248215b49df469590321f743ef869526855fc61ef9228afdf1fd4210881a907f20fc45057ed8b4601da8fac3db23e944762c5857d2239) (q (ReplayFast.packedGroup 6 0x18441234f9d94ca3e745354a018bde296c4bd8517270a08ac30c890524820d8c51e425f84be28f452d897b0bde145c2538619120a49041b149ad8b6a13621b1d23914d5097e1158a5b12f6266421c85ef0a2e4dbc48386af135a297c12f8a1d140e10641b1971e935b17bc28b936f12124aa421c822b28f211d40098653004a065c1bd95bf25de10644d697ed14014f3632980250fea106c9e6837b081d634e1f88286b18f0d5cc695725882e5c92c5fc7c327893e161e38f84b0f31654a0c446b846a0fcc235585787be0d9ac18c5a325553e560bc8f9514695e7619c9774a69f1fec9a7844703f2194c012968f058e0dec20a53ad8bfa11d40098025275a158abb3c6ff0ee14eb69d69284aec311d400980252ade43f49d6c7b9032d26464fb89909eab05ec7aa49f780f227da7ceca5b0c9e192439f87150e7a14fc8824f9588ea05bc0bd93ad14e53e4e7ce8f9307060e1c7ca574787ce11aa81fc11d2aa1385681f8e14a81b5034a1d4ff587163fd24e2c5ed138a17dc2fa8a6e8bdb17bc2f6482f862a20ba2f4c5e91029542621e9508ae0f28f411d897aac2f033c8c095a4ac031e5c91249cd94ce29942fb922524521e341ec941513f117b62f885ed13994fb629893ecaa0b14d49f64cd599aa4092a37c47514e64f645494a6f88ea29fc9ec8a6e939b11d400980250042006c04193d9139951a623a8013004a55bc87e87b3032d49ee0f6927b262d509e2fd941b8fea4d3a90ec59f24394efe0bd927ca75b16acc715385835a57ca9bcc431295d412e3d9904aa69f183c0fc9468a09716b4ba34f9d9f263e741c08385209549d6152979ca4cf0f9c21e822f30ad47f60bd8fbe8b3b16749a751658bc2176c2cb5011828e03827d2c6fd2c2d3abe2fd861e99ff0e349bc4cfb8b621f6a679d22f02f2509a676c6812ec1339e18f846499bb0a847964cdb806e034a667c1131d5d332e1d9962095df2bbc23a93d897b70f9ca374bd5ad3215b49c94aef8b564eb2575c24b0d1a246a574c5150e2a4efa505c3690d8e1de2504ccef135615ec502c231241521b6118984c903f110c808457b99de26ac905823319b208b42bd933d274a14945b485fb103e2bbc57492ff15e21f0c21887151052258c4638bd4903f336440f92ff19e1207e1ef8ce7253633b22bdd20b0466336411685fb0af62cc4645872516da207c1ec83eb16ce061497f97f716e9207e5b68b3119b207145b3819b07b606147db457b8af61c963fa98788af7482c1198cd907be08b45028c8b0af642341f5950503363e922bdd20b274a08cc66c83df034e2f644368aeb1416282466e83390b4a4b5c67d8867103e1c94295924119fe33cc30287c30af648da436c1a7241608cc66c83df0bf605ec9688869255221cc461886d17aa04740ff4bd5a5fe07145788ae308625d5a436cae7241608cc66c81a7274a0ce466d850d0b6221b4c5f4a05834e482c1198cd9066e28145588bd7318e10b4218928d17c528169058233066e069c66c85fb19b616948a281c5199526ae67798e91356541cc1849ab986e63a46778cd91356043c11e81a9085e333c19c97730b6617ec30f850d067210bc5028bdb24ce4ee4bb38be2940b0ce42178a05270a2f8c45f95b108ae0f6c5ea4ccf99b216cc2fd861f317e322c2d985fb0c3e333c99e8cec999f13b4087853d17b26074a0d8cca935733bcc748c371356333c66c85fb303a45940e28ae2a2cb30dc66c98e919de26ac6678237303a50c45b34ccf966208dc55849ab99de63a461b8bd9135633642fd981d310a071466749ab99b20f7c4d591f907be06945f187c324e926ae2d381b7047a33642fd87ef23fa5f248b298d92e0e26acb005707b03a27fcb835601888a5802c75c5fb31d54a6e19c843109e24a6ac75c5b1265963a69058ceea60b05e498258e78aae61ec31cc66b0c7163960bc8952b1c71ecc2b358e187d250440c79854b1830f6cbb75141a28207faba3c1930acd5b4e0d682292531514628a93130c3122ee0d488bb07a94cfe2d89746940b146499f48278f66470a278d24111c21c5428c84f0876b0ed44138bd92da6281c502945119e15b4eb69822b186d5b4ea838ae4904f336c1da96d3104e2f649058ae4904f209c0fc8c36904f482ca439359318214945738cef19b21fa461b8ced19ce06b411083390e2a10b441358c1a6b2521c2d986210ba617ec6778ae70fd2336461b8ced035a088419c842d104e1c3c38a942b19cd5b4e67884452da5601e19c8be0a67f10cc1085337835a03ec10f42118e2a13d40748210876b0ed466d47118e261c448d352ed8216580a1dac3b516d125367b998071299337e38a87c31051209e9768826876b338499b8cdf07694a3e023928f03310ed666c8bd90e7e17ec2fc9487201a10ac6748ae702f60ce47c88ff3074e0ed499f836ca71f10cca455337a6b233b266fccdb271e33b45ec8cdf252616bc99b8b6919de33c43f48627245a14946748ce70b3e487c38a8ccb20560f9c21e944f062e11aa9c7c44b3181337e5ec8b6919be30dcc7098e303da16bc9168cf119d2167c431934f0f1a4e3c66558e38b5e4cdc67758e1a90e2b9a66fc5af266e337ac6fc19b1f21630e1189770aa0b630ca8251e5a3ca1f72bc3c3e102fe4c5a923c5b125ba14c436292470bf21f742c89786a5831694960512fa25e) (ReplayFast.packedGroup 6 0x16949b949f9807a27e27fac02b2b390d8e2cd83629fe317dc7b9445f8b4a117a7f7c03d31113fb62cf987a9f2b169cbf548d18cce2342240c66f090133ee3e38cfa87130e24aef47058db61c1275cc0751d713d5609994f88aaf167c2ab4f038be25e8a768d0fb014133760218cdc9c230ba4ae94cf385ea38425ccc0a1260129ce29a974c94e35984b2f4a678b425bba532c09b29a929861d8804d032d120601e848094b71f2434c955494b318ec32387c90d72632c3dd4a558be25032515c3392d5a115c2e088c5250625ca510d2b702de08360d4820c943b00fc9f04a01970605ec5f449f98cde52a41244273809a0eac13949f78096382ca64927691371b6444d82be93c319a488949cd890a17fa4e4c3850712419a39ac735216526ae31e989c9333410c7cf4991a9fe2e624c2c6692aa526067f889810e8a1d2480f49819fde1d047f6497b870a3fd24b8d2cf0b2a49aa4b2c3472d7920d639d883491c7025c9fe483388921cec085883281d702b407592ba90c7166c90f464f84ca0fa4157464987d2613a2f6c5f119e5117e28988e288bb1c5420643b7a50a0edc2b1436382f64e5a13dc5fd2835097e1bd90c28143097c4f08363014209ec8f88a5284f7483c53580a186c6259452d864f0c92190441085ed0baa175c2fc8985133225ec4d589cd0472187422e827b0e7a25c44c8943f0d9a1f743c680a10e2a2724538898110c6267a050c0130036028422f8f029323194c012837b28d925c620c8a0684f717b44c289cd08ba259411c85f90bf609eca32445f932225c213dc013004a066432986410832105c13d87bb06f63e4c50e445d8ca600941f3845d08be0dec97749cd92ca004c01089ab01ba006c12f810d12f6261432493870a7a273421b98c706ae0fc41438334939b296c009801b0eca631c1f983f1014248144b849ab92ca26144108a5b0c9e192411d97710e7a2734815497b92ca26144bd823b290d25ee4b285ed0c9e4fb441086490e7a261412f8a5b0042006c08689ab12f6273638a8a6492f73d7c074897a935716c423a801308ee006c11c861d135526662d88475002611dc00d850d270e08ec11c89991357134c50084d493335c1c2898a548bdb17b44c2c363147917b64b297bf28d2297c4dd896522ae0d8cb83801312ca5efc01294690332006c12f802130e6043452d80e91eaa2662108c51904210d8e8f8896504be296c4dd91271106258c1b185ed130a2a4ca3785fb038a56dc51a4985a24e220c4b1842f08ea1f0c4c293d90bf60714a498a712b6e28aa4c2d4931515180e2fd983c8bdb299c2fd983d1355170e2f9960088df4ce443d88732639097e12f8a610b86296c2f6846f0c062614b2e8a8e930b129c5354603845a26644dd946907be069c3018a7125a2219c9209239284e2a2a301d46927da297c0d383df0f86180c2a2859f25a2219c92088f52472124ca138a5888df17b411685c308de296c32786490e7e597439e89850e2a10c422190f8930b51a44c489d114e6269419c8f9512d3167c435c3df10d649f22f6c5c308de17b44b48a5b252e26144cc89c587be4a6a4c2d20b14ce1fa490589cd137525a69058985252e25a4b2e97ff1311170e2378965147a271432782330c924a4c39e84390b86281a4e2ca3d137608cc91693ed0026009400d822b087202840cc8357318e27e41f88999138a05e40bd8a20938b25ec4fb8ed092cb097c53045c38c92006c1a4846331a65872237c25f309a08c4530425f84be170c237487faf1a5ce22e1c5c314b61454aec950514c9170e2e185ed94d64d3c50345c383f2296c2f68a652a0a29542e190b71479170e2d084930c0654b448486112da626640d389c50f8610c42e182b48bdb296c38a9875147a5b4c4cc89bb0f8610c4b31446f94b611bc4f08a650a2a21fc53594710bda186243fca5b14ca145490791ef147a299cb36890522ce449c4dd44f981321362237c9e104be11bcb678a6b04be541452a95052bb2559a237c9e12a0a29542d0870f2bb2184487b846f147a0d6421b846b13f227144dd8999143a1854483887331c911bea96887f1209097e52d8021003625ec12f810d08de43d44b2870f14b613e44f0496594ce259487bd1f114d525964b287e92746275c1a682c7066610b4a00896125065e4287ac46f00360084086897b0c22296c23a847721ea14ec2da86c509b201d44b290f6a70b10dc1f88464a6df1084a5250f793c211d49ec851714be5184482891127e221843878129066e5d9c50350f58a2e27840748f5d0c22090c11f841b1f3b0fcca32446f94b625ec23787c70a2e27849e384f9085a5a0a4b2c0e913c111be3088a5b0a2e3e7212fc25f08de259453387f503f210e420d840f0ca6009432091772bf60dea4b2c25f12ca299a4fcc4172e3d259621c81f9279911be2378a3c91f3621cb01446fa6de296c4bd851708ea23e49ec97a708de29ac30c890514ca10c4278446f91f24dbc23797fd142d11be47c847527b25e9c4bd8a5b0a2e1864482924108de1f0c218882888df23e452d87170e3211d49ec97a712f6145c30c8905248210c491b87eb12ca1cfc4fc84430d8e11ba47cc25f14cd11be23a846f21ea43dc33088f8a6df097c97f8a6694031b2c04f425f84be184429f8a5b12f6145c80e861104be296c4bd85171402483c7ce4a019402))))) (q (q (q (ReplayFast.packedGroup 6 0x3994056811300ba0b8c12d8e6b110a221c87c885b114e03b48fc91a4871318dc1d8839b000e390c1ce82e30e360e4c1d4831d1c3e38ec7188e390712430238dc31d1c6518de1cd8e710c6b0fac6454389910a21141c4462d8642377a1d8c0071c860c841d883a5072a001c721831d0c5918c6b4295708c5b394c73a83cf1c690ec60038e4307360ec47338e6508020c7472883cf1c650ec600383211c850e6e0038e430642001c721839b078a0f1c73a84011ca90e7618e8e3487370c7471e4055883a3362003c05506fa3a1c1cd80071c5a557444291792fba3a920afc035006637a2003c0551d0e0e4c1ce8257000e16242be815e87430d1415dc8a912421aa202ac0551cc1061e3ae9538800f0154057837d0a92162c316863505760e6c1d283b31cba37b47188e511cbe1b64ac480330d1a22748c291a7107621946da8dd7078e55e472a80071c12116c09a821b047a06dc0c385531cae45f4265970b0c62322a15dc0551ca618d431683a1072a02bc15d85491c6a3a047418637230a39f46dc83b1099639e2342ce6f0aa639a231ac62d00aa0df438d86851c4a0df431a471b815e397438d8e208d0b0df41c986351c46387c1e383f91c4d18d601a8635110a096a31ac0af113d18b602a80af06fa18b46f88ded1bf20e6cac48e771bd118b602a80af06fa00cc31a862d072a0e641c98e811c4a3a0cac4866d2b5518b602a80330c6a02bc1be862d0d0a1e6c1ce8ea70e3638aa3cdc0af1d02389438dce772b111a161d0839b1d0518b602a80330c6a0aec2a486850e360e6c73e83b10c591c6e34280af06fa1c6cac4889d22de0df4aae8e2c8e37094c057854d0a9638a474c955d0d3222148bc82c50d9e1b5432c86711d411a163c685890afa4e3232fc62f058918de32f8e812b1262548cf4635815e0aec1be8e5d1ca6562444e916f124218d4aae8e210766397c31b8e590d0e197c8ce46378766397c1298699051e19dc1d8950b1cae0bcc8b8463586fa0e941d48e211cbe19b4130463184e21c3c12882bb0b0e16243518e8705e6542a316d3f91cf1096636c95890e921a1c45189010e35057e9f687e080ab02bc02a815f04b218b46f78e6507661e6c737462d874a0eb46f8879b1d0509667118e251bd20ea415e8e2b113a22cc1c4415f80aa02bc1be8259006a18c40af862d1bdd18c6ae696a3058918b6057837d1be237a41d480351bf619b413085df913e221202ac0af05760934062837d0bc6177c2a5854f0c5a227c442955d115e00cc0af868507120dc431b8635078a0f0c162889d1072015431882530d3a0ca414380c3064e009c1358e26915f18b41e283c31bd60c9c6f9489fa2f20af2316c62d015e0df46fc8e8102be227c714955d110a45e442282c50c6a0dc244fc0af07663a9c3cdc3890d0b22d444f82bc8c6338d471d83b31c3d18b66fe80af2b12227449088b322de09341be803302be0e241b883c50c5a18dc3188261107201548ce8e2d0d0a39f41d98e9a8d0b1a14147826504d638d4c498e3a8d0b322cada826f1c6a332c71d43b1915e19dc2a483370d0a0ec4465879b04ee33a402685531b551e6e0628e43015e0bfcbfd839b1b561e6c6da48cb818a390c19b85490b1615f408e8c8b05fe5fec1cd81e511962bac6fb855303722d72575c037015e585a465c0af1bde39443cdc5530f350ec63428e43115e00dc057867704ca232c08e83b12c2e39aa48cd181019d0ec633b88af04ca232c2a4858b0afa0ec40b78553037207945b643b19c8619dc1478265119619ac01b847104a215342a583b10d26196436789191bd621bc71a4919823a02bc02c953f2a8e227442583df00f5232e2a48ce90aa636ac4378db88d0b390c457866b08e202bc12885490b1615f49f68685051e099446583b102de154c0f28b6d037236b41ef800887630a3c72180af12320ec46fc8dab230a37aa48cc28f1c8602bc74086d92b12228c48c8dab1b5e0e7c575877d1b69246605791851c69232e6db8e6d230a38ca342c8af1c86232c48c8c8b006e1a12465c553119624661798c8a919705bc2be858b03ca152473293cd16b922be721825129aa24649f6952d015e22bc46591792b123a02a96c9192bba535415280371c861a16057825127da19ac2388677049a15342a58df11d020e7c36c8e53058a1df444e88cf122e11f434284a51f4a1b3248cd4d51c8624647328df1073e394cad483c51c69246673f8553015e24644659505a2f25692a6ac2a50a920ec41cd94d51bda154c65654d5ab5253542a98def078a37aaa6ac2a50a9232b2a64c3c51c711e6e33588af11961e6c8bc95a51cd552a666e87e2a94b010c1509792a8e30e943f0546f8e7e58e29bbc84d26ed51b609a963aa8cb0a8cbcd54498d021f82702c0451c0950fe33186890d55509e0a7814305f9506e25280a6a81b1d84a4e53ed8d264fb29f8c44308294fb62a6854b0ce251229f0c057022e01f2980c81126014f366f881b91b714f1e346957f2dda1c729cbc22902ad4dce8bf984325094d3eba98d74a60319e496d52bb8a3a14846bc4d77962214846bb529b895e6282949c4a524ed461636c958f230a0b12902c02b023e01f2898c16903311e763b2949c899b10cc266403b80761e7287dc5952fc143e601a95ba9627048c58950f7888e44c287ac0312f41410e01c977ca03f) (ReplayFast.packedGroup 6 0xe447c84e319c6241341c390da8df71bec9ec92a5009e4d8493b48cb80b21a24a51481ba33655c2139c27306d6206c71e88cb0f561f7271ec44b001211b41f88c8a9037206c8c382cb2351379e3fa841293ff00c4c5d481b99160fc413987dc8d6b11e44ff445b8ba6175c0614275896222c2139c36b1cce116c6f3822f04a228342258801141200242fe87a504e61194216918b1d0209d471e86b51192206a740c27304a2283496a937f032a4d0c35a827684e717f4151950104e645c41d685689bcf57742368de702b5116e22d8c8a95df1a64b6548cb87ce232c577445b87e2116a73fce69065d116e165836b10022824225810f08da11941178009085a462c2fe87a5191639fc09a95a90896116c39f8345114a45e47bd9079238a5634160906f0eb641b273fca0d0d6a0abc12988c9298939f6077885d115539e623b84790a0602826f3c2a31bcd399e3b3881706d6399c3eb846c9ccf1d9c40b844b0f56002271ec2511cce09d2165c41b1c7a0b2c12a844b15de002273bc7270d661dda73ad2a526c139c62c098a294230f9c5084e6d8f4a196271ec36b27bd1ea665e8c2b179a522c5af42cb86d60b2c21386ff102e09543eb879f0f5239a43b842cb884e1bfc40b825506d6119419082cb0eea1dc429780a11c7939ae0a397010d261dd23d2c5fd0fe21e9440c4e618db25f324ffc4771cc20282465c257119627fa734c72d014237920ccc01100460664b0941a18f5a0682733c6b5268539960aa83230ee9398629785049cbb0044011819e9cb716e4c6891ff2e425e2272cc0170016067a26ed41109b9395e0cd9484902350544088cb09b6b5eec6da8f9e9cab4ee44384e53801a3e9a710c3831c41390e02081969c7b1ac48ff4e3b9f9238ec1c6838f1f3d38ee7db8391209932c63cf87a90d8e5e0249cc3f105711f3619b8123022e3c5a39bc7370f9a5d2245ec01d2a251d5649c87548f83102ca4784108f7f2b6c2908cb08f173f547ff837f1fed1b4e3fa841f277915c61ba878a8a9710cc9c987bf0f8215c43f486050bee07b4909854b10f6488445e8ff10da6224e33288928a9707b42a54e39a612202a15ac431056938de1fa93fd03be06b41214e3588525952719c7fb08292f5622a88bf118a49049418bd49c630dfc1c1906689f316442c184f89c5b0fa4c2a4e298b6a1f1c9af4e278b121b8c9524e258bee4e4270fd0fd25fa470a704c22d035a5fca6fec5b907da4d126fdc7412b4537e6333803708f937de3a093b49beb37d408d81231d8137d676b81191eb137ce7f58edd023a3c9a6f8c4fd0a7937be02c807c9bdb18ecae74deb815e46126f4c79f0f1522c601588b09bbf1f6c3f183eb25b5376e33a8e49208e165a6ecc5ab0b2d375e33b829f0d99374605094bf0e79223e02c8e91096600b4447486f8cfa0bcc4374dbf822e56345b9cb73067d1fe6a9e8efe8fef1fdc3fc925d2981116e7f9845b212d36f62d394da9b73094c12a832e9b6f002c9e74db5a09a0e048224865b08621925c4c18502f22e226d7c00d276136ae6d58e149b5b16ac33987af0fb536ae0e98f9697df05fc5f746738cea19cc9424ccb88ea57cc0e395be96db167c98e982d10e92d76116955895d7090480648f78f8e16c49ed86730fc523ae3d791c291975be486148b5835a08b411048b3834623aa457c32920d522b62fb87e70baa21cc910820323e6202244fd7c90479219649386811f311e6e026979a8e370be467746858cfa530a31bc26901ba0be2316c09706a20ae21d9d1f119e20ecc3c68bd9249e28221d9c3b31915152e21995db27250ece2a583f507665054316980707ea0f3c558462d8a960fd49ed8be3252a152cc008bb28a970fd41d983cf252a4f6ca0a8a090a965dd4bbb8c428a97152c0f692a31a120ce4578454b987e0ce456143cf846e50221d9c16f17b24a5450485f723d230da1d8c44328250e6e229922b285a23121c9c19b286d0e2610d813b0485057e1f59526800f3a1c1cd815f07620e240038e430a960f3c1c982e3083e1c221c9cea906fa096c44688ff07260ecc74e43938d6a0e4a1e7c38906fa0e6c0af83b104b6223442183ce8a970df41cd815f0762096c44688430712001c7218c8b05c60f3e7548ea50cd25f4a1d9c663233d0ec61cd8e2c875313149d443a5a2ea03521cdc3b307520e941c480071c86161c2c4839b07610ece1d483a50712001c7218c8b05be0ec673f8e811cfa61f4343865d0d52247c47b97d28737534c1cd43a98afa0e941d9858928e10e961c480071c86162c2be83b1073a3a1c16d840107660e94aee81e50a96322c147862d1bf236ac6fa87450da20f3c1d4462d8c5a395c73483c51c6d18b62a48ce916d2154c34281b91b7d152e2be858b03ca0e742a48df71b7a3a3c72d8ea31cd6154c0dc8b5d051e53221e7c11d108622b21d8c677000e390c12a854d0a961b841cd82df1f520ec435a97170ece45c4385841f1b7239e473d84af19510ec600390271c850ea633386f2872709542a6854b07250e762a493f8873709542a6854b0dc219f432c43938dc24c621c4c3b102be0e246f483931ba20df412d888b10ae033a1c9c0070646390a1c4c0071c860c8c1d8815f0736001c721837d0c6e0e241ce8e2d06fa096c4458857019e376c1c98dd7079e18b2067c0ad0226033a1cece231bb2)) (q (ReplayFast.packedGroup 6 0x6aca1c539185f659a417f538d87b62df29bfc5510336112c120937f168e06141ed8f8aa6ff05ec1ef8f8aa6fb166c2cf8b4ea6e705ec85d4a6394c6497639d80a124b94d869489404a6bf0f6c6495359868e33ba9aac07530bd4d3e49f834730061f84141925aa69b0ce456e53458c2e24144889167118e449cbab8c4e843f175c10f5319885e06a493452fb830a0f6c3cb84591c4a2302974c18529554b660bd859f24fd436ec4290daa5570f7c801527f867221aa93ec5b50fb547ce1a5960d27fd46a60bd859f2555467620e968c9c7305ec2cf85f524fa21a443992211c71462e2ff84fea2fb21dc5bf5175b03a2df287cc42f24a9436e63f90c1834e615a85dc3df311922d65ae85d711694276400860314110fa613283e9046e0f3c04b80872d5e0624b0696b6a0df0b1c1a8960b07d210747524ce1888e23e244fc89f19c141b61ef91f8a0cf0b1c66c504980b24df2272c4e50dd5411e20c96189f930fcc21b90489f4f53cc17d41e7835e079a35ec6fd0d7a1de27acc00b30dd3b5e3e3952f2b3d3b061f395fb2e3e5fa4a9d4ea98a0e14fa753c2c706e63a9221fc36f087e0f4a752c265010e5aea751c5d30bca2062750c23f20193a763ee87c50f753a6e2f285e71a0d39ee34987e29c6f048430c4d8d8be225ca6c5c09d1c6d362632880269b0f0264af54d7f8e321b44449446b886e11aa6bac3392d4e25ca6a7c7191125349ebd5861899d302441574cad8dda2592635c3db08b124f645f88c5116e4a0c49e861697ff19dca244bd58e1e58725cbc50b0141297e062962288d70d542354a5d8a2a5e32502c5950b0a0fac36387e0938b042c4bac50b11ef164c9d9489188725c923b7c41d058e6102374c10b066513d61ef84f48c4f1fac448958e89eb10c42d1845309ea5fc2220c441279513d62df96e88847108c6a7843709e9117e163843729b2102c3fa881930a244da21fc27d0659108e2118d870dd22ffa211c76f172e117c6c5843f1a9e108c63597ff2cba363221fc42318d6189c21f842318d608cc21e944f01f6042c29e8ce10baa175c6838ce88edf108c6358b5d0bae54242118c6b045a2d742eb81ad043e03ec21f8d891a9e108c6358b5d0bae08b40d68221043e2c5c19c83131fe510fe2118c6b087e630c58b443f884631ac22f8d8b087e08cc1168d4f172e5ffc6c68423094e31aa21fcbff26b235d4087843f172e596c03c8edf30e24ea480b848119d23f641af804327a65f5a21fc42318d62d742eb88b5087e353c3b784491b191dbe22f8d8b0bee1fa491292290f1a0f64a0a8cac887f108ca848c6a884723dc6a78423172e117c6c5843f1b1a4d5c5ff442397fe23dc6a7845f1b16108c693975f085a13d665683f1069e33a420c8464884723dc6a783e719d2108c1a4946288bf297c52e8975172e271463588f71a9e13d46c4933d04e635d458b93a5301a14ac5ff8d271afe05e422f44f5938a31ac47b8d4f0bf613d4c398b1689eb271463588f71a9e25d45cb81a50ede363452f8a5d09ea35d4c068bff1a4e05e496c92c089eb25d45cb89c518d606943b78d8d0bf616bc8ae8eaf17fe35fc28681ed09ea51024e2c975172e1dbc6c685fb0b622814c2c8b171a9e10c45ea8d89138a0ce46bf98c922ba35d25eac76f1b1a1f0c4ba8b9717fe4e94302933d0a5635d46bf85a5092616ec69395ed19d125d6a838d4f1d364cbc635476f94be29744ba8d4f1d364bfc63546e98c22361c2f88e9b18d61ba469383db1d3a2c5cbb78d89094e363421887c32e86362cbab88bf118a49049418829269e18643878ce90d8a143437f876e8dd31ba46c68bd51b1633a474d97fd18d52f566c387c3086252bc5ea87e92ffe168419b922b172e35d46748cad07b21b2c132809d05711ba674d8c6b03f2361c307844b0ff6111c3e392ff094e49ac6c585ff1b121ba458b88f90a42527427f8ea11cf53a763748d8b1d3631ac74e92ff1b193a765ff83db1b0e3a6c635843124fe5b4c5cb46e98dd23a746c646e99b0e3a6c63586e91a4e2ffc751922f269a2e5a751cbff1d3631ac48489112552231cbf69757172e10b4c3046e990023a6c635844701f620cc9d985ff0b161ba4750c41d19d13a76ba18d271d3631ac52f8a5d2ffe57d45cb490d8672243274dcbff1d36362447b8d8723e236344ab8d8b30ee2e5c52f8a5d303a349c20f92fa9d3723dc6c391f11b1a17c43e193b92b72103465689050b421c544b98d751afe4d8c58b48f79d3623dc6c64e9b97fe07b4c0e92a31a4e50c46c548f797fe1f1c2d88a5f14ba60746938cad07d64f6c3f188f70f461ae494893eb127d152e4b1854a9d330f7c2284e83876e3a0a747c30305f25b1cb2043b7a2fe0eda11dc23b24593a0ea7593732c425bda240d09d09013a06011801103a6065a735c25504ae46a2733c60f06f65cb43c4964497df0124bcd4b579c622d5a5c4cb8917de2cd25e2d1ff102d2d5e64c8b57191a2f14c058c929c630f6c1ee8b5894171fd49f8436b8bae104a139c27308360fcc97443619c6242ec822838d21950b2eae3832c84e70dac139842705964d5412886ff05fe036440b8361028e39ac09787750d6a282cb1087230f4d282e139836b084e0b2c37f82ff06c2051c505436186d609cc21382cb26aa1bfc40b82ff01b20d841f88f2c84e7106c1394e3da05a) (q (ReplayFast.packedGroup 6 0x166c15a87e7142918e649886390aa928560fc84431a050fa619c83ed0896285412183e91901285653e8a7f2c1616e40fc81ad24d233024c4cb250b36446cadc84310f862414569924129262c844c3c10b30b525fe8f8808d0c6a031c2fa8da51b4e2cac4bf98c11a7d25fe8f88da7011a2cac6d28521223624148b391271912244431a886106722a4c5488127ac1606b40fc985b0762039c0c793550251031e06381272e8648e44ad896124424a0c7f8911b0dda34d465f89651a01049e09383cb291e24ee2e18afa824f049c1e5948f12174d5c56741278b72049c1e5c3392eed0f261849078824f523c0d6960b12fe25f4c2d94111c5a2b72063c5b9018e368c5478a8d0a964ba4a618d3d035a582cc2d94111c5a331a063c5b90bea031c48592e9160235d4216812714f2478462941279216446c48285450c02166c97485f516025dbc6ba83cb079223d424883c32f1e3264216891110c2231c29083390896090c30781ad024e10ac47c80e7068e5c2484491d10b2d242e5938d390eaf0ce497d4127824e4ba45808339212e5d6466b41279a7206141ed92611f7d031e063900d083a4a5c093911b120a459c37783392eea310a377d12715a9049e593979d1905031eb0585b90bea112c12181ad018e10746828af11aea10b450a8a1711f2638464540c78896090c0d683ed0b7217d493c859b2236241c488890b10e61abc91088c710c224ec4c383391aea148484b842d11f2039cb848129024e05bc06480c71c4a4c2410185550f1a1e3c3c9880b03de11c43ee86ef0d4a0c3c3ab906b04961a348244987835a582c4c3898915c238b4a08985aa4f3112c12181ad03f2582c2dc8a831502330c934ce2d0761445e123900c9da3321c5d694811b4528060c28a008c6b02348f88635222e3b4490ac43129aa07b4c429255174d445e31a911721b62e945a889571759445e88b91a9affe4d5c9be9378a22f530456a8b5526fa05ec93f481f8896091c40f4ed1975e36946d38b2b2352445a31ac44b048e403490a841d0c6a112c1238ed1103f10c440f52158aa2066ca4c94be9da3112c123900d200633261ef83db170632ee20e8b7493f7094c12882ae93db07b42cf927890132e7c90a8d2e87d310cc0f6882524d205bc0d19252811b2024a8591f12992332476885f513da56dc0468a871a760ecc1f48cc4811b1f0c206870f0e2a08dc8f491f902de0f641e781df24a627ec65d808d035614b4b1749ed90da27b4a89cc512a03061470649ed90da27b4a808c2eaa1747c440494c91992542c40453bf8b3e4efaa85c86d29aa62145ce54d588624dcc5a94cc99da253545d78a9110da3224adb8d3f07660fa466454d5b10a21b464454c9901247c443694c90b8656dc63954c9901253249ab94d4aa0341bc1d954d5a9aa21b4624886d0bea48e44ad92211ee61bb46138965076553569ab886d29aa53cebff8b46a9ab21b42fa97ff2472256c9108b431ee61bb44b28b44a99320248f894c929aa47e41ec85f523d205bc1e78cb4a9ab21b463954c990da47c47688c7323e217d4c4289a32eea47a48fc833702de0f645b28b7517060b1c20e82651d4a0dcc1dc4809a3e220228f9c7ed31cd27be1a582c703f203ecb69844311e244a41968411066606cc8f9869d229920264f788089c1b0f6cbfb49efab6e27bc0c28e0d298b446c4828907223f49044398fc3a61248da706c9ef1c1a5b4cba18c809c1b06141be85510896066c7c88241088610c47e149ef889627bc9748c892da623c41ed88b3175d27be6418da52da63c2c5d4480993de202453cc1ed14ea10cc92a92a31a6d29d687c8d388a9707b4217911f24aa220c6d18da114f229d42a5480993de20242fa94c529aa38340f692a314fa29fca648cc0a9ab07b487c94d395022a0c661906f1a0953162fa844b0482403420e94c108665da47068b6ea98307b487c842f2ed22ea24f7d4c1101227bc6298c4d291e3142a61cc7f190e523c64249efa98610c4a62859b295e27bc4f68c2f299341bc67754c593ca278c615906f1879530e4f989f1186241bc62154c19012112c120900d089609049be855126f205eca6098dea6f32d3c5aa937916a553060bd8f91074e4aaa404c8092da652fe22588f10346528ea458b8317022df4a47c4312ac9522e1ef937306ce25562188d3890135b4c22580fb088623c40d9948b1012446c482924112aa2ebc21890dd25a310746774955a4722e7a404d48b12aa2e9c404878d25a1522e0d183df26520d9c3c6895525a14dce0bd859f2175255640189550b3e2e9a4aac8031b4a2e9c218937290071fa45d48e3910064ca2478c1f908864be2404c5f5244a20244aa928311e2446c2ab8ba8a5a316540d185850fb647ecc0b83d907d648a4a38845911862314954928325a2446c5d45471866e5b946455319883a1fec1638445082207ac893931910f60cdc43994708b07160c2ca8648a8e31fec2228737083a5a9416396d706ea10440f58205018a4ffc17c925d04ca513eb66961ca893437422690cea873166cc044e2d831e38b293cd78724f24c724b4c17b12d150de33d84d6a85b44944b254098bea4b44476c8ed1fd94fae894837aa7bf112411294ad01421372112c449106a042c2ca8224a79f1074c2053cd888e07e420a4fbd807e3ef406e53b585f62fbc17f53b1802e) (ReplayFast.packedGroup 6 0x68c422911b12124aa49df8b752a022d9a422c551033621145d4950116f921160bd859f228a25547c6480da3e2031c4228339024a17d44c497751019211604680c708bb043c22582472c064a640fc97fd0886042c2c285950142080464540c7811a47c4063845d28624cbcc31883f2a022bda41fcb012b6e2b5238dcd392b6e320a22ed1f1011a031c38d845d23e21bbc41f81ed08664954adb8d28907f54046244799aa023132377c6ef03da56dc53a46ef98a6320c1ed911b2496241c2168873263a07ac89b8c4288bb47c404680c70e3617d41f687ad08ba1bbc3cc859b22362414483924110e656e491b8ac1261238d45614799959e5dd48f4934d02de594c57646ef964e4944377445d811a031c8f8871b23e21e643d683ed08ba20fc2cd95b92236241c4398905248248dc984816f2ca6309a41fc83f0bea47a40b79653195d20fe4f189e520de30aa22ec3ed0f5a47c43cc845d0fea16e42fa8845223624144839167248221cc41f843312a650ec0b78c8b0346192241fc0ff0f5a1fd441f485f8fea1f141ba8de8907f0fb42dc87c3086248dc414930919161c3c4eb89d502de20fa422c0ff187a0fb42dc87c323d21034645816f0e1e283c509883f812e160ca0185710fc25ebc49f445dac16107c050845d0b36446c4829241107e0b1c42295b90f8610c4a498c28907f4904adc87c30862524c61c445d8142582c22e82c7108a30ac3e1840d0e2a32da22ecc3d19ea1f0c22e4799a9a6446c4838873120a459c3d6960b07da107c3cc82c7107e594c422816f12a627ca422c34b012e27ec752483fa24e30c23ccd12718851c6eb6997fd30b6039c08581830e365404578471b95f62c045748af88307616c08580a1020e1fd422181f9304a06b420f83ed2c161eb4369818f0782010cc2f40c7811a47c406341778e1e5ef2063c44b018e482c9d294310e3608f40a3814d027615440cd8801141210841638fbf1ef63d3c77f9079030a05ec0c181771a16015c056824d132e20fa38dc0c70b97200443683d7affa15ea063c0c707ae172c38d844b048e110c21889892a02401420f8a9c8b97112c2e582410f3225a42fa880d08662dbc2668454901b4df45a7843130111e66210834b1fd1172e2fa97fd12d22dbc218943887af0f5c2e5871b8e362a94a5b8a968e3717d40bd894509ea2b3a2e5d7fd153613d457643d787ae0cdc40695010862172c5a394b716f9172e2fa841f0f5a172c0f691f923d249541ec816f16de594c5af45cb931a263c5a18b4507d63a9cad743d7889607e4bfe844311e2322c2c28595101a264ca80820116cd0ad621890ba84031fd4c12841f0f5a15c41f584110fc20b4c49f40c7818e0496a608c8321822d52063c44b2ffa23c46828b750346615a046c0c723e20ad42e5808d024a34ec94a95b7190904966d39295190a582c5438a8b0bea4ce443d887d10e622e4677841d058e33140d487c3086607b41f68265068e1c6c062820102de50941dc836f07ae09f42068ce90e1e009c0598330811b172c8f88d99011a04923abc433030a2092092d5011a5902368f8808d018e0ad42e58d99163a4a5465983ed067217d43e1857b083a0b1c132834705f2031463881ed2772103442f88710e1e08040b783b906de240c13e82af066201d409247558a321c5427887548b9b4c3c1dc45cb856a031c8f885cb0b9a1d5c94a85c329c11d5e8f880c7056a172c2e6929524724d5c4ad9221185a30fc6568ff08b9b173469e92952b6e321a2e6c5f5252a321c0f6912710f6459c43988bf040a3424062841d190e10bc1638455066e592c66345cb856a031c04685cb079617d42e6929526ae170c56245cda52a17349ab8ac08b9b0ecc4b286ed1299172e15a80c7011a47c42e583390b9a4a54bba875718a5173604680c7056a47c42e5929506721734bba8c308efb107486745cd867247c4bba85cc8daf107413282c7250d173619c8c43083a0d1c84b45cb8b962c04adb929515a9172e2fa929515aa1bbc0f6977510f60cdc4398ae115e208142abc2c7083a5a1a1b8c5f50aad0ad6063808d23e2151415a85cb1b4e2eac5448a850c0a05ec2cf84310f864efc0d3988507be4ca443388692552502464288b7248223d443986af118619ac1e883d50af609f4348816126125d9441583370e1e110cb0e41618efa167c30285f50a8a639c3cc87ed128220ac42286d706e205842e6497f8c0a15140d3859f0f864efc43388f508620f7c45b83d50d224ca41e8877d10d21abc92085f52a0247cc91b45cb856a2e7404682b523e2172c96c897e931310c49df83df2cf918d6b4f837507d618d24bfcaa9101b10c49b945cb975e4b6459542b5a3e20ad46cb97ff0b8648e45bf895b24423fc45b086ed12ca2dc215ac08d056a0f2cbff85c324722a744ad92211fe21bb454d896515310ad604691f112fe0ad22abc80d0b96155a4bfd1f125b22e7a31ac41d12ca5e2c9a7454b80ea61a215acaab1e1638e458086ed15e2259457040c78c6a16e48f8808d018e25fc15a8a8b150e152ca8094c31a7607e40d6960b24d2331231cd11b120e1abc2cd8638856b02348f88635018e25fc4c482b507d229fe2fa8a7d886235d21f4d5011a6d0ad631a897f23e20234063844b13120ce41f48521056a090c7f985f52a1e4d6461742b5931217d42908cef083a)))) (q (q (ReplayFast.packedGroup 6 0x23427083e88d5b1b1c8a446399cd211e440280a089c313841fa97fd191516ee218924a89c307e43fa84432ffa261cc1280a131aa322a1f4c08d252a16ec046800723e2202440683e9291e0234c2d898701ce446c482924111c202340d685b90bea1f0c2189501246e20a45188d33145a171c3f687eb192e1c64a4683f50c72348c0b7971c87d320ac1f484e108621ab2270d85b130e0d4c07383f50d8e16e439f85f50aa25d0c9129239144634c4513878d0f1e256c4af87e1244223942c88ff109c2347c04e912114e26112270c513275662042708d4e905724ec592480d9b2636649748d2e90130234003898701420fb42dc86ef1916616c08384432c1606b4307841d2d3e0d341638a152dae0dd42f094112cca063c13783bd1c8a39fa401c0a12d32241c9108c8b088610741a68a152dae1f9ca08880b0dda0ef2377d60b07da07e40d685b90d8e38b41a998cf07611ab6950956526bd16eeb69808c83071ab4a508080811b001c0c1808d1002630c2bdc6030af512a625486ee84d71fa4bb6408d811a001c13585bb0ddf2e742e18b7a8b772d6c254c5f527ba1e349128b9c84d702348f88b9e811b2034003818323e2154437788090336001c13585b110061b1ca0a87db07b21ef4302859f02f65ffc0d38431011a50246bd85bb0952110c7e04809800e4f74401408d8c0a167c2a29329034e4efc1ef87c3086250244338869255223d4238866b116e490435783d529ce02341e84803affe32ca377cd990dde069c40446efa7ba32d2135c17b0b6217d492385310d8a0f643ed8591308a134c03a847b11da06f20c1c00704d647c437781831006446c4829241120e21cc41594c5030a5ff45b3482b83f21fd42a887ad083e23746e188170dea43cc7e1855321c611d473a848690075ff45b74183a18209ac8f880070dde200c2a8819b02f6112c69483e1034e4efc3e1843110ce21a495488b7248221cc46188f108860f5498481831f1a09f44158337043258a2406c78d2651200e2c180068ddf1bbc5cf4711834623c2377c58308964ca43c688f10b0a1654b9491fa8b0757b43d693dd1915103638b8719123509ae13591f1081a54042c18a31145a25fc5c04583881a540421887c32ffe528c5be856f225910362068baf1b4a34fc22dc3e1293d103620692e92946069c5c1440d9a722ea4401921c84d747c400384430896116c47881f9081a112c12396a904d5116e221844b11e2183c07d83590d6a05842c1878d08b617d49128cee8b0716542c58585140a4c0c3ed90fb0d760cb419a82551bca45342b8445d87b247ea22dc44b01f61ad40b0826b11e11036225824703461f0c218840d069a0b1cb4f841d06de1044b6d87e707b230d491b440d8bea33bc492840687af0d8c1eb8366880f16542c2922525420f5e3c6974484d7068c1358a050f1a4ca45ba43bd858e107413782fa84d70804682836716e908061ef8b6482c3110cb4f841d04ae27ba078c0fd2bed031e3e1840c811b1a440b04007811a001c06391f101e24cbca1882012a0234aa100cc872b6e34f2078c08d000e031c8f882010b9603c4a808b7f310a313a100c08d2862001a0c1c4312ec903c65d68c8713da34f2003c0c7011a47c400380f103060ef46d18c8710ee34f20c1c0f103065ff4a808cd283075ff468440f1830603c41f6843110be17d46c7859b29d260244f489eb185a0cdc61f942d04ca5662078cda32dbe321a003c0c723e2001c07887111da103c6377844b1b462eb469e88f107c2068c1b34007800e031c04691f108ba0f5c7684007818e02348f8820101e2001c13583bd8bea0ef42cd843126890ef6a808d3484d7001c07896d32a022bf2003c0f10f5a1fd420f818310be17d4003859b29d22b444f489eb185a41bc61f4007ac160fb42bf85b918fe2c8c53d8a7703da4ee48f4977510e205bc1028cbf077a0f0406280070b06509413587e101e64ef401391ab127e101c22d91de8403031c8f880f104021c462a8819b08961bbc1209485174a45f45a846ef889623c40d1950129162dfa100c0c723e20234078820107af436c2188ba52f4a2d42100c44b11e207e422185850b2a10c49b9899f04022d82078cda316520f5c88d890522ce03c469e88772da6321a078c5b9151a2a3c1f680f1224e321a1ebcda32236242495493bf1759049640086ee818f031c04691f1024a0f5ca188711265e0ce4a80977518911c463fa833928624cbc2fd920b100213c40c286ef08425fbc40c90971f7e0bac3cf911524c51bbe087857a89e35dd462943d787ae0494063808d23e21bbc2788a7f06725dd43cc44f18bea616c0858a7d067210c4a8084551a6213c445f46ef8dde0ce4bfe8d052236244466b88c718d50f5e092808d018e47c40c183d70896043c121841f08620ce47f49005060e0c5418683131fbe402c7ed87111eb50f5e0c183ed06720f5a3abcc432dbe34121ebc44b021e090c20f87f51ff6582c2fa9775190627c44f98c310b366024b57842d078e4ef41408fda824b031c087808d08960494905823d021e20041eb4125818e0ce48f8880d108a25043ab859b0aa2066c087844b048e0ce42fa9809024a10cc5a38b43030a3e1c1a38b448eaf47c45a781250eae2df24a0c845018e47c419c8989024921168f8808d018e2034087844b048e0ce494c97fd0886) (q (ReplayFast.packedGroup 6 0x68c781949d02ee527422582470f8e16ac41a93df062e028492f83d51736264419c8fea87ab0f7c80f844f2ede35e40b781c3890a159a0bbc7c724d6363c19c8835062e360428c8fea824b1f1c935870f0896338407385ab0a92183c09281ad0b2e12442808f0316362c6458a851511e61862092c44b048e2c64223912303462a84573988b0ede2bda060c86d024a001c40a80c082c322fc88f88c08183108c0b08177256e4f6402785490bfa09ec0c580c082ef058495b93d9009e1eac2d5844b0bfa09ec3fa81f901f6110c4789129304a06cc36994da82c305840e1844b01f6110cb6988f1089610c40bb83f707aa2e041ed90d087ab10c4410844b16ae4a820bbc4310f86068c1a8840717020f6cbab88bf116e49041ea81771051101e21885f12e8652bc20385a10d962de20b0c6f50f66112c478845d08964a844d081608387070cb698627974e4e3495041c388961bd45af883f11e1021e1a5818d07d6099475280872d7d05c691789092552241492088b70b461f0c21883df034e113c1ea92372cc60f440e181710c4d22ce0b7880d88620f7c4064815824a13d440a40a984f602a2422c13b0ee520fe2ca8546902b001c09288151056108a406d6e1101920ae3e1843107be5ffcb7a816f02f24adc69b4815800e0494211844b0f8610c41ef97ff2dea29bc0b792b702c30584677480da456114c2bc856d260d1fb611493368f331524b639190824b21b409240f1a56e1eac2fe85490c1e07e43fa872510322054210918f0df61582060c1ad0452493430781f90fea03c407a85eb1b1213aa054c7f503f2107c6e1860f0bfa07e42a487f50bd64adc9ec804f0f5616ac20f885f281e063493b918f2d8e4a9432c80a90d6e009c3f080c1072e379a38dcd2f08b62e7a092d65d000e108c38d8799089634bcc268229173e0f840924799ada634140fc8a81150616ac22580fb088623c4163834b225206cc199832d0d3a571c3ab87af1f66453420a47578b2a47ec14b87da8e37001cb2e84230e36112c37a87b30b5623c42ca81b323f6151c3ed95b507b21d5c4d2816116e91d5e22180fb245e2444463947108b11c6eb2e844b1506058468246f5835a08a40c997f28d2f141405044838906159a2e6c7f3256e1eac2d5854929b65be40b29343254a1a5c3ed455784a60954196444fb06248ba1f4c5f1245e185c2d08b9480e7165c03982ae843f087c31043b3814203ca101c16f23d106862ab81fe824b22cc478408d8b9a0eea003c007011a04941d981a1040656dc84e8203224e220c4b192391a59080e84e8c490b8631c20d0c12523e2001c04681a107660fa4b6f83e92b6e1bd41f4843303da449c43d916710e622fc2fa844b040608140b780c50e364d7c2278cd1066e1bfc9b7471b8b720fd4a0c941f0b2a633237ac3e92b6e29e22bdc0990a6a61121f4c3e92a2615eca808c208af7154422583f5283250543c6857b048650740b78e5d24362794c6a457b87ea50543c694190b2a16e43638369012e633c15c81e502de50a490d86ff13ca32c21f4d48f0f310ece0d08125011a001c1d9857b09c24d5c1f48cb28af7309c1f4c3ed0fd90ece0928007011a06841d984e126ae52dc6c843b3886213841f6844b0766320488d8907185e1abc3ab43b387da17d41d9859b243244b43c6985c87671384225843119025004912895b2eee1e34615887324420cdc50283e91ee605bc37681ff018a467461e4125a3e2001c04681a1076613842bd871b30c6180c092883e8af715ec1ec83b309c231cc2cd85f52b6e07b42179127035221ec8b38873117e081422780c52a06335c58086ff2e6115ee1d988010dea618c2bd46f58766138438d8c7303da166c27086f52b6e326237ac6c7282a0d4c3c698cf129628d4c6a44e18fea1eb41f68dfd2666107c0e286bb2622205c2eb86f50ece370c73c92a487670ecc1f684e118e50ece63983b309c356dc69743b398e613843f685b903da17d489391e910f605bc4398205018a0ecc20e82c7069a584c17f93ff0dee27f4404d2a52ad11fb62dc933f282a1ec43e286c731a20d4cc67947d1cd202843b8925b0dee0eca270cc7303da138487c8da48eaf5064a0a85950f1a4abc1f444e198e61384661859b26265a62270c1ed0bea112c89391e910f605bc4399221040a03141f48a050f1a201cbba86ed066e46743ab43e98b72192412197f286e31f243e28fa483430684003808d23e20dc41f487ed1012112cc7584e1089663ac12092b290130f6422598eb0b762d3a3f6c17b000e02341b8844b31d609042a892b331bd0fa61f48b552b6e160c5c143e9b10a31ca1b8c1a1000e02348f8844b06e22e7c3f683e90b624cb42ea85d707b242d421981a92b6e1f0c8938b8110fa22e41e88a0906de107467143e9811a0fa23f6c3d925422d4a1b8c1a107b202348f88371271e167c0d0808d0fda0fac638860729e52016bff8c8086e3167c0bd83d90bea49ec63941a1800e02348f8844b06e20684c758241256615440cd844b04824dfca4284e1a96e56dc5be41a198e662144d189a52b6e2e0c3d681a1083e217c464881686e347c4046837109c21fb4c42935716c51fb6a6a97ff1685138663984a983da10bc100967486e347c400384a9282a1e346cc8371173d12a600394150f1a4ca425443e9a3e246a490a408d800e) (ReplayFast.packedGroup 6 0x23149209283292620a430c8a6718ee1c3c286962718cd2306ba18c68917331ccba18c488e6f102ca4884108deb1f1cba4873b01421cdc222860d0b56152404b83f506a227ec92f97f52a4e4ec407985670a724f9c37a832902a903ce04b835113f602842a4819101e622e44a182af29de0cb245cc44b038e06bc0a996db2c1a10aa415c0a902c220ac43588b38f966074456d3571a7121ae6268c812e86320a415c0a9018205840ff8c6d0e631cc43e5d81d1a6d1cc6c0e85f70f8e5d2439d80a10e6216ac512925f2eea47e48f4833707b24d7c0b78cd10fc25fd42b382c7317260ec3e541ff82c202a4225824123e220ac0ff881f90d6207cc3b81a5311634fa435c9572e4e1726c0e8b8283ff07fc2bccb5309ea32220ffc1ff168e5d0c5aa41ff8be2168c9178905120e24444708873118e15e4627817907c2622c494934103fe11642bb85c900ea031419b81532dc603fc63a4579a45e24444638907244221cc482924111c2168c2f8886b02f20f84c45892926824c240ff84590aee15e42e480751016031419b874502b6054cb71902b278a13f463c486ba9e6314a415c815100b2d3c4028c82903f60745c04815a0da45d2279c7a10f5e06320b0c0c10f6613cc0b046f5afea45fc157416182c217c4054844b04821bd43be880326462ebc5d580c72a1e1d2c67796f316c5200e4ab900d2e4e32ea3bec37d0e362d4c0b8c17119111c6e2258241201a10745a2871b07d64aaa38dd7ff18611bd60548161018218d4377c5f10afe19ce0af93191915057e1f5815e8c6b18d41f58c268c6b15fc613815f8b561f1c3d987e12e921cec39887372c1e533c2a4815f30ce24fc33980190022008c94281b50946376a0b0c0c10f6602a40b084f30c6919ce2eb85d5088a60940d046358896090421781ed201a10745b781a507be47da313d06d174d172e8368ba48b8f41b44cd416181821ecc0b084f387da0f2e8fd86ee8343533c0c6d25d2e9105860548b4f089609041ef816107d630aa0b0cffb083a30f2060c007084502a605485cb0181049e95b932f2ec250c4b7c80f08183001c06080a9252a108c0b081a1024e2e74bfc8d2c824f51a42fc81f90f66470c0ca818d0c4e1ecc8e1816f07962eac5548339024d0f2e3d988b3238506862118161034251a41e5844b088613cc3c6924e89e717e496e85b1238643f46de8e1f27a245fc89486732d8e1f741fb83532dfe1dc21e5c5f925ba07e42d887b33096470c9ad8595032a06342e341a182c2108c31a81a109e60f2cba18b7e8c6b5ffc0b041a189e61ecc8e1816f2ffe48e4bbb895b066e0ce44398b6103422dc2279c4f32ffe5d0c54e44f3a8d216c43d991c3032a06340fc97ff1532259c54d84430762165431a44558886042c47b850482c34a54b2e8b9f084611540b0965d09e6366437a81791a5d1bd62fc93a10a56143496e8d7d034e0f7c2fb80790b4a4b5c9a5886b10ce21a42e488e110e6623c0ff44f3acba36640fc965d0c1e34bc0bc86f51b2e52540bc83df0bf216c419c845924fe4c1445f88c10ad632d403a88e110e6101c36581ff2446044427946f59b2e49fc2d28d7c8c4f4b74c258e1f0b2a171e32183b088ab59745cf83df196a0fac3be8cf082c3597458f41258b561ecc90840a9800e049405481ad0fea108c13d92b70316064422e41278862058422a40a98896108c13d92b727b202a4b7c8daf009e049a092c1250182001c211862710061bd421887c30be207e4221898730b61c6c58e85c72e820f6cbab87e7117e231445b928319de185c163856f25c210522e3c0e70142112c5178d3309c6145c30c890511c2490491b85c7192e4eac6c58d228deb10c43e185f124724894ba1912d12c21e342d092830896261cc2d80a10dea2054bc88d24902b2b5c4bb8af509c6362a37ac987014206b40c9904b2c164bdc37a985e9007030440f81248c4f108c313871b1b22261c050985b0b56112c2fb92392eee4a84912974312b60cdc9af878d144a334491084e3058e3fc42b38d8b0dda53e43e5d17f05f91c6e0d687b30326412cb0592f730be11d437ac5d5008a11760fc844308b9189e21186f51056189a37ac44b048e10c4225844311e2401441f96b08ddf1ecc0c9904b07da617ca9187dc8da71f2c92e44df8b561ecc0c9904b07da54920bbd5230fc10496003842302ee049222ed825282505de13d92ff14d203c2093d39511e1049600380c1024a108c0938177094e11746cc85ab30b6039c2538a6b14d206b44c38d852f2224144888cf111c2231c1638cb50dde1b1c1fa8d2f07b6116426f809d03ca138e0c581912821137e6c285171afa14eca46988121aa41d4271825888bb17c4253844b048e36645cf871b07be168c924842d11e2580c08594ad107e200a0bbc4a7163d049e2538d92824b001c0608423024a05dc58f8d930be2365c5348a6b067225cc290976f12220f6c43081271a5d101e2a485c909be22b42f543d59c4e454434d859682ef112c123900d163e364c6cb85f119925dba092c5ab0a92183c22587c719c249ac073870f065204940bb81ad0b2e124428083231e0652741ea8407067235d4290976f078e0c5c83444079b2a360cbc8851711e50f566c08d8f0a3213dc47388c719d64b4c9e783db1a5105de092844703f21fecc1287c724d6112c67082472246))) (q (ReplayFast.packedGroup 6 0x72c72491ac810f021c0af84230402083c95b816f259a05dc1f487c311865bd21f4d2cd256e05bc218817685a31be495242018402083e95b816f3031080695b816f07d64f640ca92cd0b564eb42fe87ad089e263442f940f27aa1f843e49125168905de2278b5482bf1f1c3f78423256e476c1d392d4810f2004537815f02ee080421792b702de4b342e5820f104a0ce416880870dea47e2168c80d1549021e96685c7256e41b45b7841f010d083e8368ba884034b3495b816f190620345a7417782be20045378d9d18f629b46cf80c70e1e1c5442f8d9b197a33e4a1687c905061ae424f415f8fde057c95b92d5074e47720afd5b117460f7c22595b104824a3421687a919f20fac2148ffa81e703cc054815f02ee083c100946705a26074580895715fd083e10087cb28ce2114456820f121508066389467117105de00380a901e6057c0bb820107d20b442f8844b224e60748f4916715fa2b5c0b789051b16299c57a43e9815203cc0af82011166057c05480f3000e05dc2118731040331b48f888c90be208046ba976f067210c41ed84f084032b545699743158905de0bb842307d220542f881ed0896207c9e58201085a4c6c43c9757132908062d5860d0f8e5b3cb95960f04010fa6211817708b6519c1f4445b8b56112c40289e313ca1f1cb67972b04030e6c38f41ff885e28aa0bbc17703fe0804168c5f103da449c43d8873040a459c4828e372ee90806217981d26362a720ffc81502ef31b40bb85f103fe2d44c608b4683ff17c41ef844f2ede05e46274177952e116c562415f8152112c0798243000e057c0bb81ff04020b444ab987717390b464108626840307fc410880504025ffc5a641ff85a2108c27485f103fe41b45cf41ff8f6616ac2a4857f0f8e583c1cd930303fe006401181b517321ca4a0285d504064a22274cd930f6616ac2bf87c71c52583c1cd854726061bd40ff897d1336295c0d2912f224d0b461688c730f6616ac2bf87c72c1e0e6c2a3930313a607fa168d1f118f9057e054844b01e6090c003815f02ee112c12184e905a24b4480644e990421df4402415f8152112c0798243000e057c0bbc42302e30fb42dc87b30326412c0ef941d02ed057e05480f3000e057c0b8420d872e1f820afc423041a0b440af9323175d057e2bf815f11b90b46211820d0896090c40184230dde08361068b25174e368419c83df251508362fb857f0ce6189a0b8c0a9000e108c0b88635191105c631a871a82c317dc8f440f382c203cc05481710c9213a4168820d086607b443585f112ae21e4472420d8b2a238c0b78433041a1ef421981ed0f9617dc8f1939285a303cc2748161015203040b8864908960b4421988c10be2255c26688e5aeae325a460c44b05a221ae9af90b50f9513a6079816102e221ac46080a902c2519c0b880f30c9213a42ca85f10406238a460c0a9018205840b8864901e621aca33844b05a213a62f881ed085e21e422983db19310b461ac85ab0a92025c1fa86c7057227ec15b82d10fc20a0414187a11cd223048a6865905a623941338fa52b821dcca9586eb0a6a13a49d8802691cb10ac8c3836b27e92306050852f1cf121aea338845b03a34e21cdc5ab0f5e1aec3ed42d18b561ebcbaa40f3815205c406081610c92519c43582d1118203cc6179743184103ce2d5809706d20fd4363940b073661fc9fb82b90b1e164c3f08bff0af61e340799219108903ce04b93f726d210b49ce80f2918302a441f439b836e1cfc2d5810f012e0fd4363940b27ee3b6480087e10306157c7fe42d185a220fc4608c2f0be230843f483db07352306218883f91723222415c2c7289d0b462f885ab012e0da41fa86c7056e09f41688431105620fc422c3db18a120fe36392190f1a1f843de94d1225a16844608c46905724f422942d18d8e0da41fa8097056e09f42f88c5307b60b4449e975685a327cc363836907ea025c15b82b913f6112c216828305a21e843d78e69229a19641698737066610ac179884485a31b1c1b483f5012e0adc14082b913f616ac3f085950f8a53440f2818b0322445401391ab05a245fc90484148c93519c324881f903e2052324c80507d30fa41008579ae8653ca1f4cb5508b6314a0b8c0c10f6605840b8819307da412c1f484a922fe5ac41e044a981321b14a01857a87970fb43d983ca87d3064c2d5883f0c9105c606080a902c2519c415817107d215e425488dda6462d8a254c957095115e6a68854687d30fa49918baf2b2a2e4a1f4c95726260fa20b8d46702e215e2100c4f516a505c60b8946704022374461c3df168508060b8946711861134bbb82009187519c3d985ab085a10c45aa923b02de4a24b478c4282e30df4a33854729a223940b894670a8e534447288c307be2372472cb4b0b424de246ed24925422d52461c44b28ce0fac1b48241085a5b6c20e8431188520ae054816128ce189c40246f587be2d7a313c62703da47e41ef92a3175107fe948925882c302a40b0882b118607fc37a981d1a7a255c69d46f58dea239cc0e8d3f11ca10cc9b188dc8deb255cc0e8d2e83ff02a40b0882b118607fc37a48e7b03a325a37ad81d191d07fe06081610dea07fa472c5f128a234ca46ecd230352168428d8a54918747c446188c9989e321cba18c84918717c445c8c8918a21f0c2189757117e) (q (ReplayFast.packedGroup 6 0x49048cb40c984d6217c00380c918ad07c60b294da8193001c0648d0e83df001c68740c9819206f440587e9243a108a064c0c9037b001c6aa40c9901617e400380c9037a07bc0f89159160907c60038d41000e07c42de8b0483e3001c6a685a50fd21c5424988d90b8a23ea0f7c00710da2c2a0dec605000e630c9d092dd0a562c0c0d387c3160e169424980770b8e23ea064c80b0fd217e40bc85b10c12001c2fb81f1146e28ec3e183dd03f203246a081ef1a9a149424c83b71046257495481bd0a9632721dbc70f226907be3e187e903dd03263e181a70fd218140bc85a5019107c60038d5283df465c38a851912b6257420392a927c615ac03b40c980ee23ec43388690b8a07bc0f8924111ea38941db88230d1612543c88795019221022fbc5f90e7e4e8496e852b0fd205e40038d41146e28ec6a685a50f8617dc03b482d8b3e57e2405c0071aad1a6e7df93d11dfd17de2fb886710d249049108e251046202c3c88d7e84d709ac34d88bb116620b422fc42708bd22ee0038b8b16fa2dbc45cc42710f122ce135869b000e3364456d7fd18b91a6e40080070c1228242fd85b124161a6ca83932f188a277c4ee986518b6220e0c287f508425fbc40c8e871f7e1c0437c81d3038e4a9499091fe8d3716c434d842730b22d1c43cd29f072521ae0fd91bc8d37001cbfe8b4884d7001c34d8cd904d62dbc416c22b187909ae34d8cef000e336441692b92f7e08e42eb83b52a1230cc621826b187520b60038cd916ea2d145b38233245a0ed413584228d3720b442f8c6d058e10dc20c840b2e5a5364ae58e6b1d360d240fc822b142a399cc1b899d174e2df43ff87fd03621a6c211943319da1eec33c82fa8d3716aca6e87af25964a948eb85970d36587242fc0071aa120fe13e8bd4905b20b441f8845869210dc20c823908d120fe94a800718ad20b6163882506923a6c21b841929b2102c416846507e22d0a416c233294e399a412c00717090e4e1c98422903f345c3cb8d6283eb06c40fa92f881f30d4412140858a5e5ae407c8084876307e41d84815ad3e0dd4163834d1cfe1bf41de480daa525b2206dc6fb0166036c157464f86be193a402c71514b90216042815890073e9437e87f7850639fa04ac09529651f2e8ea84108f5310d445d479d8d1a1c72284ce790a111df610793308eaf16143ab47318cba37ea09ec13d0f391ca63a395a08e4b162c87d420f88ee083a38fc7fb27991c6e01793828ae31ff42b846fb825a287237ac5f51fd91bbe01888d08ce7198caa7465380964dea324c64730211906b6b93bc8c7f27ecb9b46398f924eda31ac63f102d189e3438df68b97280cc108117199d172605c969c8b8f5d2c433457fa3ae39fa2bcc34d2c39151e27793c689e3044c76744e9a12e43bc24fc74f21d9116e1cf96f6889f11240b04429883a28521f4c79122750f3e1a69690876f17dc439922130da48021d3c721059e13921cdd4c729d60bf2107c6410ca618e2101c47708f22e5a100c7f508b9072e21887e9128d05863fb92e681831eac0e540a98f8e0e6c3d08202810f0d74b784007800e02a404380c102c2108c1db87ab0f1a083c1d39213040232ca1d3c20f10420edc3d583cb117231c2107c20128ce32d2100d41907ea1b1c1db87af0f42480c29580a10bf24b741e5922d0b620d4caa698cf040255ba101c7c70ff659e2100cde503a21dc415c837127e90586225932b084503ce8a681e90cb1030604380c1015203cc101820102c261946ca41618402449c44189630bf2614c91c8161303a34f20b0c20102c205bc8e187a111d61f1c3fd8a63105908061d3820130ca083a1dbd83923c9083e2fc9853041e6074bce8afe841f449c4418963085e083cc0e8d3f19be34ca100c3a703da17e4c2987c702be1fec8ab8ccb040220b4be283cf085e47d41db43cf8672260c92f43b7945e497a1d3d1271106258c0d4842f0bf2614c0b09773247260748fc816f06720f648f88c99079e2c02101c20330ca31c2107c2372ced080e8f885f930a622e2100d83927b503ce04380c10bf202a4225820101e6083c10183a7303a41b45c043a7a6ae41b42e44203a8d217e422587c70ff636b444f882d28fe080a100c087018217e4054844b0402083e44f8724840303cc060808728d217e4054844b113e51fc100883f0f8e1fec6d6882d0407497c70f42018af22d4cbfc8c5081e7030404380a90f66470c0ca90fd0bf216c4225922d2406227c11e814702a24dec1db92770fba0fac1d383031915021e05480f3010e030410085f104064adc0b787ab041e4b34a0b815f18420f6c16897f713e10b469ec87ab08ea072e2d593030bfa4afc0e592b684034adc0b787ab041e4b34a0b815f26be0b4421782011b250b4610787ab282e30aa107d3d908ea16ac3d593030bfa4afc95b93252df2072e37d87f5248505de1c08ff8810f02a40798007010e108c0bb820f0395080e10192b68397072c95b816f1c1a276421887c30fea4f6402784750f5617f42d596f507b23084619842127aa20743f096c705a1072e0af8c7282ef057c95b816f039605da100c1ed11be5bd20e5c15f108a10bc95b816f03da47a42df963c82ef31347068c8282bf4f6423a92b70f5617f42d585490c1a1f1c94694070fde57fc98f8dad0fb6206436d920707f237a432c96f907ea) (ReplayFast.packedGroup 6 0x3efc82a82fb03f25ff48c787031fde19e4b04480382ba425c45d873f10063dec08b82c720f22dcc68548039176057484b88b90a56028405980dd00160044024810d058e2854221929505f61ff4401807891772adc0ae90971172045c7bd80b329f237c406e90e321e2012482a8249110a45e416395e320f122e6873859d156d222677f815d212e04740158839858e116e83c80af057a4604065415d82ba2f621e4c3c91ef505761a6815d18010c567bd830d861e41aa130c7d7219d05765ec845b05b20bbc17590791e9e415412680af006a0c5477f88890baa175c2fd85f929b2104cb188e05061a0c4c871906b1ef611c433782bd00ba227441c916f02ba09841be837a91130c5477f88890b5e116c1778f4f05d6415416c9079015e187c26282bd21c622743379712862b116c1778f4f05b241e445c94d9062a0c3445d48b9911216bc22d82ef1e9e0bac82a82d920f202bc30f82bd113a45bc38d90ed09862322444c45b05de3d3c1759055006a0b6483c80af068e22e44448eff155e227c08890e71ef637c4460c30f117743c46f5906a80f32abc5978079179122e616c907929b20c348358315062643c47bd86d90d1a469a444c0a72ab2076c0e890cf1f7e3e541c587b7057a438c70c889c88b70d1c16388b9094a222477f845b05d2415483c88bb21dd116e83c90ef1e9e0c04057802b2b4a227445088cf10ae37e445690e31ef64fe449385f9264a0c4c205965708b52226252907921de2304a9e82e9007e3dec82a80dd01625f54ad2889d22de230c44484c51193092487148c383b607448678fbf0716243a460d07921de3d3c18080af2b4a22744678df921c64fe4aa5920291730b1c83c90ef068e22e47a782e91f7a415477f88bb805e244c44e916f13c122e683c90ef018a02bc18095a522fe2284871885719b522ce1918f7a855743bc83c86d505560a7414890ed060241aca9e8689234e3dea456c0ad0222032a44fc11f156d220e8b591791a160af415f8f7b000a18bc36c827f115e43c2420c84121d921e68bf90e290eb3dec160906a90e33a4477f486da1e241ac36893c690d3129429d48458d22018413f4841aae241aa416c3091ef5202e08d811721ce3bfc04e85428f975ed48764795a8ea36022cec1210236048c2ce469b849241522fbc0572f9d173655980e917d917268b1853d21cd16767bd87f91e9d152e813867d20f254e405790f101964604ac4443f86320c8483590f10d1a1d148af440f8e9e1974c524407828a40321dac55d231d0b2e5a3860716a508ee74083608193032416583b50476101c0f68cd12546282211dc00719b206940f682091a0a335c5048179105a24a4211887110ea17e411d916725522bc49cd92c119ee457467243b581920ed42ce840e884f1064a71440f876a103c20c8349086e11941f88c98881f0ed406482cb036e103c45c8da501920b2c1da81ed125221c48b3939b01ce22dcbaf842d034a0d241ee88fb083215b4163843f0815103e0f6840f16da108a207c1790bf2169c0db841907ba17242168419058e152a1dac0c905960ed40039357084e05bc0bc817b1a324adc689440782f2109a1dac2cb036e03240038d6b1a3605e41da8d710bf6101a1dac3dd034a06dc0f68209000e20b497a8d650b4a17e444f8d4a8597103c1da85cd19a234140649357084e33bc0c2929f08450b2616482cb0665173620783b50192364c20c8349086e0b1c205836f018e20fc48145c9a19e52c486e440f876a0324003840f1a2a35840c285c8881f103c95b816f000e17266b5842783da171c9dc88712611103e0038d6926ae35aa1dac0c9076a2004504840f2a0e109c43c8b7a8b8f10d4b1e440f9002103c50444958a921722207c40f000e343c2fd87f5084220643d58e550929103e0038b910b66001c5298a511a3617ec304920b30ca220c6b243b58192103c1da446f83da11ba207c40f15ca167621a84192e790ed6064840f076a2e0c4228cd6876b03242078b9f2572108c11c81ed108a33bc2ce83b4892b07b498e8422881f001c135c80b26ae3552093c70f0af1032613580c9024e17dc2078c4d19a2109c3078a29036e171c2fe93d90f56545c2e68818881f09ac06481270bee103c24a8c3c881f09ac064812702f206dc3fa841b087207e420783931f7e1e9488a45f790022824213929f0b8f06dc2494495884e06dc43c4127819209ac0038cd9092a34546228007036e049c0cd8d1302f610847df4495800e3364064826b115a001c24a8cd88b7b2b6403c8c9a892b17ec0bc81b7080f1fd421088191f7e0d6e3d5819a819309ac064835b080e313424a83f1192515ae8a687ca892b1254668843d2a1a324a24ac41919a1101e13580c906b6101c6778c81092a0fc4660449582f21252203c26b02f203241ad81b7080e30f464187e9243a108c2d58419086e0b1ca6c854b88165374bd98fbe880f101c675449583f210e420c83dd0929101e0bc843903f2101a24ad62b1f61101e20c962b1f7d0d6e203835b1891124e211819b23f90d6e2038c71080e31cc3f4921d084608ec5658c370fd24874211823b0bf205e42d881b70926457420c8fbf1b5e36dcb4e810d1e9e3dec08881131dfe425c020835b013d124e3f4921d084608ec0bc81b708321a6c03c8c2506b64e12203c1b7046648b472b8422876f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243c06a862b0cc2214487691791f5254fc83c48eb894a199c6fc88eb11a6243c23e8113125a439c0578f7b11ee41e2494c67d05d657a2492cdf911a624b433380ab0c2211f439880ad21e204f47bd49239bf2234c496866708fa5f4405780ad21e222cc83c491b8ce6222c446885711fe46d4ac38f7b21e204dc489c75d2939243e01b8121288e0352485c6d92ab6092247dc13d06223dec83582c1110a092223ec037303e11f247bc4d1064643b439890f091db2484425958700fa4f848788059115f22bc7bd47a7894a3bfc08e88eb21de19f4128803708f6135c06a885510a2233c8bc847d0c5619ac879953f20f21b8481382df0e161acc3648a070f4e5472475c0371bf245cc06a48e99e9e425c08e803720aa0924aea888b000a564a473c2eb07923bfc23d84a521ce135c0668769257a19acb1b87ad21e5239619190f091830f240558611118243b438d8885111645e442b88ad1ef604f418490f12b1241e2460c76b079202ac30886712a7641e446080cb10aa237e8b795529183043c088853f1ef613f446040cd823e033246ec9f920a9236609b80a2911f00dc447885510a2233c8bc88d921da1984256847c91b31d6c7d490f120f202bcac448d19072150a291c0af006e0484447852310a243b48bc87631197562487848bb9e9e00dc84b80ab0c224154124888b10ae46d47bd888f2a6a439a447c12101a921668778667212e00dc05586110a7622247bd91b510b2210cbe9872d21e12226021806329e20a940514839829a40323b1c693054a4d4a35fd0e70056047405586110cce035442a885110b2233c42d88432ef25f4c87690f10ec214e427684fd1ef6015c05680ee8d7b001490246b58daa41e22e4c11d2aa241e401584b10cc2561c465892320d62134bcb854b86363dea291c4ad0a45053e0a785428a47198406643a58e7e3bfc055861106b2439c3b6876521e20e94276853b06ca0da464543a58da243b43438eff074a438c8bf9055130a62dc44243a58d0e197425898ad2ef50d6608f83a506b22c421d2c11f0e7e00ac25984af21da438c3b1917f21e24154368866907490f2605780ad079113fe308854321ce047c274cb1b0a362c42055c0ab1801116ea9190e284b319ec9f3415d896612bc87698b921c5052e7bd812f201905160a5900c81a31da487640ab8156043c0ae873f0a6e631490190e704b25f24a4380d1028a04fc09790971dfe3dec02b845b251e3efc274907929b23984878832720d6223c6df90ed0eb643ba274c0ab04b2521c068813f1dfe057429b9203318a116c9478fbf005a04bc7bd8145212e129405b952101c6415402590e328aa4f8459790431091116e12c80ab290e0344097815d0d6a04fc77f8145212e5f242ea85d71b8616bc29b92030d7a036406b848f2c0e438ca2a84d7093646dc16385c9229e0dcc9da40d181560964a4384a502ba14dc873873f021e3d3c22d81351ef6148c05688e910a6034222dcf4f015609640ae933d0a6e043c77f802b09d213fc0aa845b06461dd43bb82d30ce21c2a274c4e91e9d0966055854b1dfe09345ec80ab02ba14dc901854b1dfe4ea48718f4f006e0962312d0e3095e2fe22e4c53721ce12bc018873f021e0b9417a907920aa230caea8f7b000a0164097954920d61894878832729b1152e055815d0a6e439c9018bcb17f212cc25790ed21c61afc24344ff81560d640aecbd909fe02ac0ae8f4f049b04fc806415d89fe093484b80ab021e05748738603180643bc3a9874b21da172487844ff849a425c0558eff09fe12942d797c9290e14cc75785d50bae17e411b8bd90a9604bc06c8f7b058e41e42098d0b226222747df884b005a4f822a5d0e71dfe425c055810f1e9e00ac30190ef1006152c16782f890071c0cc1d94368c071d4460144ff9dfe13fc7a780ab049a425c30187eb828e4032301d20321ce508487184af17f61d4c3a5875121da43c487785c98ce21b6c9d2870289ff2f64274ceff005602ac12cc10f10710936055834b17b108e60a8900c815730045ec80ab156d057616380c510720be401b954b21c502ae301815d212e167487380ab0a6214ac11c8f4f2a7a61c47bd9813177203a45fe423982ba425c2ce90e7015614c430180c5022640347bd861d058e41e417f82f9049a02bc3b3875d0086552c87690f127a6438c33086d92b121a1c12c8b5d08e2227448b87eb27462ee2055c15d212e167487386030472131426890e321da13fc7a7953d007e3dec06e80ab059a41e415e889d22de20ecab8906b09d20bd434d44e985f613a41468bce89ff180c0ae90970b3a439c11c84c521c6134487686610a4a02842528e871d160314089964f201a3dec30e8063058e41e417f82f9015e0af433e8043113a46ac49091912b0e1fd427f90f08473057484b86030b923d3cc38900d04722fac19c8c028b931724276815d212e16748738603018a044c7bd80631be243c4163907905f202bcac480431146028c48082a521da1d24895460382ba425c77f860301c23d3c08e8ab08c073bfc0ae909711123d3c40188bb0c064b7429885d50bae439c2ce8abd28ce341c55f8ab30fd248a41ec924691773bfc4448f4f11762ada461d3e12bca342a45dc803094a057484b8e871d16167408b90e7201a3dec292861d016653e406e90e3058e002c0238049021a) (ReplayFast.packedGroup 6 0x4f6308886d111243b209cc3150272051487782ab1e9e04f4873831502720b5414e804301562adc28e811512463dec80690e328da4fe41e5892685ab04e418a814505563d3c09e90e717b20c0418a8ab7022a20b209cd0ef05563d3c09e90e7062a3bfc44f83590c0604e487684d70e9a300c1b4836522e104e677f83590c06129409e90e705563d3c08f90ef113e00ac18a829f0272438c8b882d501aa41e442880af2a0904e633380cd015a3dec09c900c86b343bc1558f4f027a439c18a80ab06b22fe428d8c02827b0c5409e83a520aa0a745e543a58156184418a813d099e43b41558f4f21de0e9425284c5124a438a1d2c611099e43b40a7873f0eca43c4343865d1d1a605209ec31504720aac7a78eff027a3dec0888ab6827b0e9425290ef09fe43b432e83150156184409e90f112ae247447e86870e821b4435f853f09da1c7235fc3150d7e0d4c64546bf869a0c521d2c31505563d3c87780ab0c220e942a144ff89fe0c5414f8bca89ff0aac7a78eff062a43bc0558603074a08e427f460385563d3c87784a512762374871431585563d3c87780ab212e1afc87386030eea1de418a952321c6199c487850f0e5a2ff218ac2ab1e9e43bc84b86bf21ce2f6418186030ef219dc18a810f1dfe00ac06a8855119e2f2c37782670d92122c87146bf862a1afc41c8efe8ec71d843b146bf8a1a0c541558f4f212e216435f84a5115b1ad44a38f7a8d7f0aac7a790ef0d7e21e242ccf4f005643bc82a98150f7f222c42b88ad1ef61ad609d900c862b425c45c83151dfe425c1558f4f21de02ac3088bd90606552c87188eb10b2150a18ac2ab1e9e425c16bc11d156d0aae87780ab0f7e0aac0a481310282439c7bd8eff062a54841748e1120f243b432e874d09665584835828922e2135c5fc42ab8f7e43bc05580e105ae0c341558bca861b0384174905505ae41e43088eff062a439c4c2888522f21ad407082e920aa2614442917922d60b5c83c813d21e25f2c18647bf91a609343df46f38cca1bca3dfc8d3007e02ac07080dd016e1efc17d48d3a1de425c77f88d32a4241e4024895b0fd6439c3a8810f1b7e3dec4ae832920d601644b1833f094a22a4452884b22f201f400195a492bb43bc84b90e70ea21dd4601495b81ba02cc7bd8117156d234e77f90ef20aa00bc4c2888b11a621344ae87eb212e256c252814ba7c2052a4aeceff21de425c82a8985111a23fc445884d11a600bc055861101c20bec05b80dd0096438c37790e712ba43c44cd90ed0e9e5ed4a1f93e1115d26761948f7a93371d84a0685431ef612949f0495d9dfe261444388a7110a45ac3a2895c8003198c344943f123a247c8b5888704fe00048894997ab12000c889476d85ca41e4a9190e30eda43c43ad84e913231294a9189908edb1db4956888522d645e4be591c520d63dec14c89c0932b415484b803f0c22050c4ca91d320f2263c878875d266a150c3849517094a26424cac61102860b9483c898f21e21d742a184a5098a26464fc90e2931f26348768663131e1294262958721c6247c44392ac931f263487687490a764a7427690e322565a5c956498d8ece635a4c4ceff21c65ed44bf49838eba4cd24bfc0310cc24f84a50958692fb575402b814a92ef415477f805721c65ed4aea4973a0aa19c43b386530e0e4cd487186e121e219bc83c95ad2aa525a6331802f1116223442688ff27c2561c7bd891321e1222682a8663212e150c3ae90f104b2438cbda9587123e221c124486da0aa194c87186110ece150c3b6c4a513f1133e3b684d1029d073e0e780a3099e59923dfd0ef212e184406f90e70ea200fcb4490790daa21b4252888921da1de432e895f0f7e0a348354889a1ce0a943df877515b6145c3968caa90db184406f90e709d21de41528ca90a3a2b6a06fd097007e43bc0a1954b21c6199cb44907910da129426880df21da3dec3a7958d2ac222748bc906b12422294033900d2b0e0cf4a5290f1064e5122436c14321de150c29d84ed11123decb49873f054a259c3b0806710d9259e01f81432b8513a695d84e892c745fc0ae90e30062550437740dfa1de43b432e90970e9e0124059813301be0b7483c86d512be41ac19490f10ee2561c343853f123a13b4c5b495f8d121aac47f88968f3b563cb76879c92bb563c835854b022e0cfa4add09721de439c0ae86ef27c2438c7bd98b9201a43b43bc812f1625255e3a095848d6b56347bd4315a0aa255c871804b0cd23bfc017898511162234426884311fe1ad418a867521da12cc3a697950d5641ac3438954862b3bfc9f384a500fa015c02c83148d6b043c29091530d6a1bca4abd0551dfe12bc4fc4955862243c24a5c33f115222944909179058a18ac31786aa8d7b00ac42b884d0d7a032a4a3c02b115a59fc9f04945a0aa3d3c77f802b094a251408f90e71182130c33190ec928b3d3c1e4802b0196215442589451ef60c3c6f7906a928b5e5c7a7493b9dfe00ac25290551276425c08e89851116215c4a0c84d019624f6002807c9277415477f802b094a02ac308893b21ce130c876871b1116215c4568f7b027a43c43a094ba927741543348eff0056047c06a8855125b45bc88946a7a0f202bc4968f7b026e244c87887490d0e562444e89210d4d24b601b91b510a245e468548f7a12e3d3c8738121006e)) (q (ReplayFast.packedGroup 6 0xc9c6e840d1878e433a055d0972892119466c405f878e0cac86e403b827200ec02f8929027a439c05584a520aa04e401d805f01aa3d3c01a83c901a621548b780d121c6548c33990ec81a319bc23e40ab827200ec02f80ab253a438c5fc851b095a0344601413da0aa2f6401d80ab0c22017c09c876b029e131487180d51e9e0f2416c907911f6242c87840d585de62ba02fc03b0272425c06a867d0086017c873859d02ba04f413b809b156d04f606a814b00be04e40ae84a51e9e425c09e90ed21ce1d4c2ce82df20f202bc4a5415d80be439c09e90ed01aa45fc14e414b80be04f406a803b02720bd467982d70136038202fc13d21da00ec06a8043027219f484b80ab1d0a3a24286954b21c619840a58f4f006e0574252824d130609dc878828d05421d2434386ab20d6433c48e891f22d62334abc884508fe017c1e6859b11b65182126c15d094a00ec06a954b21c604e40a58f4f027a43b433090970156184416f86a682bb2f6401d80ab0c22234409c803b01aa052c7a782df20f202bcaa590e3006e04f487680ab0c221cfc3ae90f12b122284451885712020574895810f09da14ea0a5c2f5316904f606a9097007604e47d495dd2a4641e417a90e31e9e04f487388f7094a223c291413d8272035401d95dd05ea3d3ca9190e3006e02ac308898d09a2043c0a540d5a12e00ec09c9055027a439c1268f4f006a03548719523253a43b425287530ce652ec445888d21e2215c47f91b5287e22ba06ad055006a167406a885522de1a6a126d097027a439c2ce9055007604e4a9e8f7b049a43b4331875305ae129418a80e101362f2a18ac2e520f202c419f88a9114a24848bc865f0d550b5e87390ed007604e494e829da1c612b45fc424d807604f48739055027202ac126876d01c104f682a9097007604e40558611132a3d3c01a813d094a13448768663123504f682a80ab007604e44ca8f4f006a425c308929d21c61a6c45d888b110e1cfc3ae8857114e43c48da8f7b026e263c83c900d063e0cf42259449019b076c123403b82723bfc09e80cd05d6097c7a7803b21ce047c14e84a511ce438c8b8829f051243b4458906a807704e409e80cd0cfa0bac3b596370e0e1b7416b823900750b5e9fc92d526e900ee09e81390ed6033433e82eb01561844b1b8ded2f6e200414f8dd7257a09dc8b884a506fa1eb402690e321e600ec7df425f8cfa0bac3af90f12a4201246798e1104c241e48e7828921da439c36c8f7b20d61d1c2a340cd827a3bfc09c80ab20aa0b5c873825f1e9e0f241ac90ed062a12944a290e30cde03321acceff05ae439c12f8f4f023e04f41e482d520a90c563b48671259254ec274906b20f237ac878928106ba46b212fc2d721ce3bfc82a802f027a04e417780e1021e04c47bd805704be129418a90ed09ae01f4025867b108e038c3af88fd016e43c43949078862b3dec8738139250243c48aa84ef17f9097e12f82d79dfe4154017813d027209847a782d7128a438c33788c085af04f409c876b0156184411c854285ab00bca2c871a84c305240a2c2ef01c104f677f9097027a05147a7826121ce0b5c8768753053a129408e86bd05a90b5e13090e7212e04e416b928121e21d2c77f813d028a3d3c14e87a717c25c0c87142d79dfe04f40a28f4f04c2439c14e9097023a00ac09c867d04a20b7c0ae87a720f2214487180af22f211d49fc958921e21d6c34995390f4a449214ed17f0c49098677f9097028a3d3c13084a5115a0a72155c6e51f7d0a7677f9097027a05147a7811d04c21294558811d005604e4055861105be05744a3907910a23dec05791791226232a130ceff212e05147a7811d005604e409e867d22fe438c0a590ed2f6a1984476885502ba260c87887490b91057616f80cb015e41e20a5cf4f027202ac3088767204e14e483c80af019621448bc958921e246b427e828f10e9051609e90971dfe04e4a9082f50092483467990792a224e9c7bd81450296439c0ae84d713ee4fe424d82610db61b743bb92d52c71098633e82511cda1c2a0aed281051e43c4835874b0db213bc3ce414b827a04e417a87eb01c1051609e813905ea038477f87eb02ba439a09eceff20aa04f40878145094a0a74873814b1e9e23a435e90e3111619ccaa7955d04c243b20a5ceff027a05142529055212e0aac876802f02961c6a155d097094a415401782ab21c6052caa9825b04c319b487986e51f7e0e2c130414b911621340a542ab821e25f214ec4a5021e425c82a802f053a3d3c47490e3098643b4331867311da222c42a8940853b425c82a802f02663dec9f08849110e0a7438d90ec853b415432988c8828b04f40878eff20aa0514873829d1e9e0aac87684b30ce61af444542ab85562fe216ac8ab067d0aae055851b17961b1c601429d828a097e8738eff02bb05745fc4145827a3bfc82a802f027202ac30881451e9e097c87687bf0ce5097e0558611027204f40a28f4f1dfe415401786710f7e553c124825b0cda438c1be90f30f6e49dc97e87a1001e097a0a2c10f1dfe09640998f7b028a25dc876414580ae096487190550ece25cc29c82e509da092483c88850162386a09eceff212e04f416b8f4e827b425c77f8139015604f425288b920aa425c308886d21da25a438d413da12e3bfc09c80ab027a439c2ce815d1569) (q (ReplayFast.packedGroup 6 0x684b803b000e41ac87780ab21da1d3c06d8f7b00025c6c09683230d523bfa000d0ed20d6415415982b1025a00fc1f78001094a4f4a06dc03b000e20ba055c0b7212e43bc06d87450ea243c487383231ef604e415180aa8273425c32990e30076001c82a8249110e229c806833b028e045ca4d8efe81b7425c09c8f7b078e3bfc1568ce6818b037c84b803b000e43bc01690790daa03147a780af2a7e609caa3917920aa04744528eff067a0a9424f40c581be425c01d800720d643bc06d90ed0e9e03144178eff2a7a3dea06dc0df01b60bec835909700be00ec00390ef005a0a941518eff08ca01ec09e8f7b065643c206dc0df212e00ec003906b21de036c876874f018a20bc1268efe81b7037c84b805f20d643bc016829d0ea2439c32990e305823dec09983f101b50b0683c807b05823bfc44282a50d350a7601d8007067a04e44548f7b22de1bec0598eff130a547c82a40df80be0d3c016405f8076001c83590ef005a017c87686890cba1bbc84b874f01be3d3c0ae8cd91ef60c0c17f814b0542433c1d0812121ce40341c4829c829705747bd803b000e3bfc0e788e481bf017c87690ef0dde425c3a7803b000e41ac06f845b02960b74b8d86fb021e206c7bd414ba1de425c3a7865d0d12052c83c445b81be017c87690ef0dde425c3a7803b000e41ac01682b1105e3dec096876281bf017c87690ef0dde425c3a7865d20d662ac77f40c5a1de425c3a7803b000e12fa053c03b000e59ea02fc03b000e43bc01686ef212e017c3a290f1018a3d3c66c830305fe0a941918eff1ef6029c015833b114e214c78f40c5a1de1bbc84b805f0ea2439c3a290f1005a1b2c3638761054a3bfca90807b1ef604cc3bf407ba12e00ec00390ef20f21b5418a405f8dde425c01686c30d721b1c01d800720d629343b28a4900be3d3c66c830305fe099415282a31a2e3bfc02c811d0056073c1a290f11152180c373884b1ada24fc952807b0a46207c2f6405f80761b1c84b906b21de031409c845b01be3dec15290cf1dfe425c01d8007039e017c87847618ca6438c84b803b000e00b482a824919b2221c17d88a706463dec19d900d021e202c123445ba1de41ac84b81391ef600ec0038cd905f61fe41e3c03b000e04f447241398076001c22d9055054a0a8c77f90cf1b7e045c83c8343115220ecac790f1078e04e222dc03b000e19a419e88a922de554c124845b1dfd1bbe01d80072cf600b2313c2a119cd12d609f949a887f466cac742998582468206fc00707ea0fac5c68d172fda05e485c4069894a150a031c85b108d00b63df90ef20d6425c034802d21da1d3c21f84b50086322c06f8f4f05fe0a640ae8f7b0646018c87884a50c4d0a6684b8f4f21de1d3c87381212a8a2b7c14c8f7a81bf425c8768c8b21de1d3c21f84b50cba037c16e90e720f21bbc36a84a512bd12d684b90ef0e9e00ec003905519160c0c000833d094a22a44e0883b2ae23dea21fd0971dfe016420790ee805b1efc8358069212e43bc01d8007191600b477f84b524ea1d8465183e708ca20b47a782ff19ce3dec089843e905b322c16e84d120f11d863a8874521ce053c87844d1a12e001c19e8883114912d60168eff21de425c6459055060612d487384d102863ef225ac9910ddd00b6034803b212e43bc0038761005a439c09e90f10cee129426190e3105a3d3c08e84b511aa37e2416c02d21ce001c09e90f119160b7483c86d5062a3dec27e81330a7d0c5608b955e805b01640038751024632fc0e7834521e222a433b884b062a129403e8081005a45049174761a1de425c01d8c8b000e415417d8985110a221c8b588a72b1e43c4191958b1ef51aa6878813d8e8a073a034d0ef0e7e01a487687790ee21a2432e983f0d523dec48e916b22f221c441c832301be41e4bee8f4e80d3425c877803b000e1b1464580691dfe20b43b090e7107a0bfc09e88b2907b439c84b90ef0ddf270409e8f7a80d31b1439f81cf21e21d848738123068a22a48b788cf130a1bbc43c905480cb01940344839a12e00ec0038c8b05f60c8c7bd882fa31a55c2416d09719161cfc01d80070eea43c426897e51ef6018c4e08043060512fe8c68e9081471f3c3ea84bf014505b60b692ea8f7f322c1a4803b000e327225ac05909691e9e0e682468f3b249c3dc93f88edb1f1c41794048ed32e245bb4407800e2cf21b6c40706d91d966b3800718291d8e066900c8e3b0d3401d86bf800e336233bc67712691af628f8d768d574f0cc3446a78d4e43842598ef88d4f12b42578efc8ccf212c499465f8d12198c35494b92a9d18962a48dd88a7b0a34145853c8c0709543738bc48a471e848ec449b8a46126a2e4ca590fb9167630798828a8f4e54113453d9b9e1192291c123023a3d2227fc10d08fe466225ac02b00f9126e75a81211e09029e08b811d1e25028e05180a70b725ad223fc06b0219073e8c6958e80cf019c01f8143039d11f6252853c879b19a44958984874b12942454369896225fa1acc31908c90c5625288cf109637e490290e30986439a177d18305890b5e02b811901dd0a761e390dc853304d48064277864641e2126c6fb1ef50576089954481570b7419080aa80c7018c46c414f89a21d8a0a5c6d5096a225a09ec7510236457c19f883d2a8504e619090dc81ab019c14c896681a7) (ReplayFast.packedGroup 6 0x468218ad09721da00ec003853d039f41548e6871a8037034434c90971dfe006c0e790e702460c54b65830d861a034218ad09721e2439c3a580010ce21a647bd84ef026232e48aa86cc839f1a640e78f7b2d960c3614b832508c9073e00d90f1000219c434c90970076001c08b813106b21b32098c29708ca0c6406fd0970076001caba90788037000406f801a81a303441ab80d10e7e41ac77f803b000e425c09881cf21e104c68358eff01a2425c09890ed0d12016401d800700021d74873812304fd04c601d800700021d6c3b390f105d2439a068d06b1dfe0004186831501a243b41e390f1078a3dec1849079079204c47a743c9879246121e2c0592afe0f1444a90e7109a046425983a0878f0c5c77f80591ef60f1c87381190966626c1d043c7800209847a783c91dfe044402c8e9111622254252885d01de0cf6276853881a30c5483580d106790516000813182620512068c31321ba403423080d0867b0004338831520d63bfc7bd833d21e20f1487384ef02320164000958f112a217407780b12a7641e21e2c00104c23d3c08883c900b2563c44a884d10ba5e5c07784a509da40340a88540867b0004338831506921d7a18ac30d20d63bfc01d8007212e0c5419e90f10d1a563c174889521ce21341e290ed0e92073a1e2d09700b200ec003827f021e01fa19ed06b061a0c5477f909700b200ec003833d21da1a241e290e702461d4c1a2c4b3068a558c1d043c580b200ec003827f021e527213fd1a304fd0cf684b80590076001c000833d235a439c252812326ee0e86000920500fa3d3c0178cf320a90c5677f90970076001c7bd8117074243b418a90f12346563a1d0d0971dfe045c01d8007234655c218ac0010db63dec84b8eff0ce246b4349836d062a0b0609e85b50db6126428293352a72135475182c10f56382cb27436d822e00ec0038359a6ee0b72174c12305d101fe29f85430216129426190e3006201fc0db8ea0867b1b6c27e8693062b483c39e430d869e4e12055c0ab0e110ba63a5843e85bb129426193e10062438a14cc03b000e0a6483c42c5864a11a2125c6a7049501ee89280e0803756d400d86990ce21b342da82530db64fb4abd807a858347fc751405d8db619c4160860b0d3a094c8d6805d0e4a0b1202ec529275e16d409e85d300b90b168d693ed0fa61f649ae40d38d3a094c39d80d28297052c4e142c38e760cac6e842c18db660ea15dd0411b1d0a7612081568527584c92d42918f8e49f2144c6db04a219f46e8424d8b6a4f4a125d0e51df612c486f41bb9ae61e520dcc04304f1058e331802f2395053e2d587a10fb5052e0038a44829306c4be0413d88ee11e434b413989363ba479b811f212103962c581e481b70044011819c81573aa405585d30bca039206ac79f0c6902ae38386df1d51017e33c97e680bb47fc34a402d8ce259bcae84001800200b418e805d0002017c016830505160d6402e800100be0a3c87690f121de1b4401683050ee2197484b874f0a9600ec0038a471496293414790ed21e21a1c1468eff060a425c129811713120d0c34182831152245c3bd923080f74a94bed405d805a000418e807b00be4154877805d212e00b400090f10e8a425c01d800706320cf423288a9052a45bc4c28efe80f700ec0038cd9058e00b202fc02d058e322a02ec02d060a0002016c03b000e43bc00090790daa00b402e805f212e1d443a7874521ce43b4878814f06523bfc18a8f7a80bf0174016907921de00044aa873f0daa1d043a190ed21ce1a641878e111bae3dec7a784a5098602c487182c5113237e202ec02d0076001c877800100ba425c17d874f0e8a336487690f101be322a02ec00100ba43bc14990ed005a1d044aa405d80ba43bc016803b000e000466c8301194225543a0874321da439c06a8149061900b6000802d00be02ac144828d05163bfc232807b064a3dea055c05f005a43bc83c86d50076001c00090550cd202ac84b80ed01b643c206fc29701bd03b619e88a9114a45bc8bc899681b7036c14a80df864e119206dceff00f62672062c8df115102ae14883cd1dfd017e83c805f09a200ea02fc02d00bb0d24645402d800200b402e8289051e0a3477f807b1ef60ca487790ed0cba425c01d800721e21a1c15d833c80bb00b4877803b000e000466c830105f60a441af835d061a359a016d0790076001c877800100ba425c01683291ef656348bc88a5067900b6016805d0076001c66c82ff20f200ec0038ca30092425c87780010ee21dd406a8eff1b7e1faca7a8f7a80bb0004188802d21de41e436a8001061e3dec02e871d00be3d3c161958d21c6228c02888431e5a1bcc879405f85d20db202ec001061e3dec878802d20f200ec00390ef0e3a01747a78cd92b1a0d2c4518b0b1086044408a87311dfe439c26790ec80bb38446ee87dc805b00ec0038cd905f600ec0038cd9069a328a015ce5928490006016803b21de41ac003805f01be425c06280011e9e00ac876874f105e3dec02e8627029500ae87790971e9e00ac7bd805d0546339a02ed0ef212e3d3c01d800720aa6054191888721e2229c3a2833c8057092c01d80071d0a3a2402e8113015a469445488a522de20ec425885b302a55f442280ed20aa18cc34781ed03520a941518eff219e00ac7fa83c5106e06ec0dc816311ad)))) (q (q (ReplayFast.packedGroup 6 0x3a62062c0fb2d8102c62228e3281571464bd440a786f2105203fcb91171e4d5c5a440638c0a1f0c9e4923880bb046c0908eac8077047c788402d805e12ccaeb871a80030174000830920f23bfc187906b005a43c40a28deb1e9d00b602e83170003017400d8eff0076001c7bd80b121ce000487684b3005a43c42778747014d00b60558311061641ac03f9078800302c48738eff00ba3dec055801b0076001c06290f109de00045848b0722aa5c3a000c0b121ce3dec06290f109de000402e8063003600ec003834b005a3532062ceff00ba3dec0558063003600ec003800125020d2c56c40b19dfe017401d8f7b0156018c00d800715b208e402e40ab81be0002053cd4922aa357203fc4b30d12015c0009169116222547a7825f109a4154017807c80c7017400d80a680bb006c77f909700ba043c08b8123018a3dea02ec01b0076001c0318ad91942328c02e807f21ce145407f8c9e80ff00ec00386b515b10176031909700363bfc01d800700023dec02b807f00ba43b4651874921e21b6c18e869d015619f467980d31e9e1cf427683c680bb02c4873807f00c6425c00d803b000e00046518ca115b21d2c28a90f100ba327a058c063000219c403f86990d9a3dec03190971dfe00ec003800105ba03844268cf3115646947a7407f9dfe3dec02b90970076001c835807f01da43b203fceff212e41ac00d803b000e018c7bd89f5000219c406886db0d2646b4058832106da0b046e84063a12e006c77f806300fe043c09180c5a1ce4034121810b0a7d01fe062807f21ce425c07790ed0ea63bfc01d800702620a2c0b19054826303bc03f90e7212e43b43a9801b0076001c77f84b30d563522077c0c5051e0a5c8679055212e3bfc01d8007239a00bc124825b19fe438c1c582ab21e5031603f90e700c6425c00d8eff0076001c83582e921e2336413b80590076001c000833b04fe22a445286290c5e45bc8bc95532a7e415417a8f4e80ff018c84b801b0076001c062832921e201fc87687490d6a2c2a03fc063018a0c6c062828f00c60ca4878909700363bfc01d800720f260ccabb833b02660014454884b00fd031684b8eff20d6016406290ed0d1200ec003827e818b3bfc835805900021a140319097003600ec00380ef018a43c2077c6db0d2613f4191873d06560b0c1448979026660ca031c06321da425c77f8f7b022e00ec00380ef21e21d241a188a9114a45bc8bc83c5238a41e2077c0ef1dfe3dec18e869d00021b6c84b811700ae02ac33e835909da034c39e40ef80c643b484b8eff1ef6045c02b803b000e41ac076c68904fd018e7bd8eff000219c403180d1051e02ac37082c70e0d038600080ab0dc219c407082e50e0d038684b811700ae00ec0038f4f234a0f1c45484ed10960b7429c40d1a12e3dec8788eff022e015c01d800720d60316346827e80c73bfc7bd806320d60a3c18e80aba0aa425c08b803b000e41e4aaf833b0c560312031c69300021b6c33890971dfe3dec08b805700c604f405882550156196406a870481630a6484b4063a12e000477f811700ae0db40319281015700ec003800105ca0b7c13f833b1e9e415431497131151018e19e83588037006c1ab801b01a20c3c00d8eff00023dec06f80d100360c1483c8eff01a2006c0708f7b01da43c403190ed00ae02ac87384b30e52199c1d040ab80360d2407683550155018e02b80010ce24b24252830520f202c407790e709de0e8403182d681df02c4252800104c23d3cbcb88490db20bba076c01b06220342070c34f0035037e08c811121ce09847a740ab8156000200dc13100361cfc84b80d11dfe00ec003800101be3dec19490f101de043c08e81231e9e439c67980e10ece415417290ed0cc603b483c40ef858a0ca4577877702762b6a06fc13100361cfc84b8eff0076001c0008117039e43c406f8343115222948b7884b10b603bc8768989079a0b7c8b840ef80ae0004338876721ce13bc1d080ef094a12bc05690e327ce3d3a0e7c11700ae1cfc01d800700021d743ad90e7068a43b2098c01b0e7e425c77f803b000e000409881cf21e208bc087811d02463d3c8738f5501c21d9c87182e505ea43b4330907901da4152117c0d10262006c39f8eff061a116c87641cf82620ca4068413180361cfc84b80d11dfe00ec00380011ef6045c09890ed039e43c43bb89890686037c454916f109608bc82a802f0ce64f847a784a504b108be370867b0516014416f93f922fe11b4232962d0e164b3429a843d047d073e7bd9097022e0c54098c0010eb604c4878401ba12e034477f803b003643b41e481cf01ce0ca416290f10e9232fc1178adf023a048c7a790e70a863d54bd893ee845f08bc11a8c2d16c206942d19398839f0f2484b8eff003643b4068803b000e3dec08b81cf087e43c21e2c3ef0001073e84b811700ae00ec003869d063a0c9c83c80b1039e425c01d8007000233cc1448f4f09da0f121e4c0d10792425c77f801b21da1184087811d1e9e02cc06e80491271118684b832921e21d2422dd0970076001c192834308ca22a4145916f07990f2677f801b21da3dec1e490f1212e045c01d8007087f1d241a188a922de000406f83efa04e0f3638d90548793425c77f8f7b022e006c18a80d0878f02b41e2ce7d23490d6684b803b000e41e405880ef10b6) (q (ReplayFast.packedGroup 6 0x520c9d9912912ea080ca6685850b16174c2f284e71d3660949ca85430012495c9eb84852d3652cca6d97b30d6e1e84079430da45e241492087e9061a108c69585ab01421fa43e188230e1e07e421e9197199a324450f8419142a0b1c1a494d90ffa4f94197928905061ebc2b5430da45e241492087c31046242495481a7120e1abc2d1860102f60d8c37a836701c206fc3c6847b07b2347403a830d26ca465c648445f803648bc48492a90b4601dc0fc843d003648bc48292410a7a04945808afd0fd22b8c20c82c70f82465c894810b15f1109e16687c086770fc4c029414861b06fc96080751a424d9464a401b88724f2c092801b08364a7c1c9801b024a117c5b3401b86760c342138bab024a184400d8cee884f14f45548baf024a3634482924119de10e40fc8419084d0c3619d8589024a0c341c94427858e341c3e087e72252465c0858ba086771624092861106764ba421185ab0b7e109c5b4801b8b5610e40fc801a884f10e429e8125175a53fcb36890724424d443c6842716e116fe2d581251b1a241c9108b9f08724d443c6842716d10cee2c4843903f214f4092861115561fa443184230b560cec5538a9b00371064b0c82c700360fc4a6c840b0f82495c0b5801728790cee29e8aab0fd210e42f88a9b1d360cea2c4c12516f514f6b2e853c8787403c7fb83c31ffd15c607d854b88860cca29ec53d0b4661d4092922f12124aa42a5807701f648bc4829241024a001c3e184430ae213bc68c4571800e4f1466c870f0696587a2a5c00700ee346a29ed875104913bebfe8cd8899f1c5428a887e86cb0d9429a86c5029e3e943bc412589de1dbc3088125099e091c02a900c899f13bc09280550c22133c1b2844311e203ec10781f508520b1cb6b81b30ffa0cccb0693ff1cd1133e0fc84ef024a01543078611088623c4c2680fb06960b1cb4796d70b1606ccb7383332b8e0a0c36b915101b2051c267452387d60f02278c5d7256113be003812519b1120e5069176862b1fbc2414009800e0022092c89108820c54308812480cf0a5403344dd8d72172221fc589087d134606990ce899f04f49f442dd87ea55b215dc00705b906ee0dd82ba899b043c35e44bf80aa03221d3c7ff074d066602a8198829f1f140a744ab8f8a148a24fc05525e1126e2c787248907015496a43c180aa0f021ddc05507750ee602a83b888570154215420f8cae083a23cc055260111de02a8fac88db034cbc2446180aa584a075c0551d1503a607480ea811b0154046445b8a9e4ec20f4c7ff03d110fe2be8dde884b1634713441f8f924c8220ec7c90c91101e1fa86ac81e309ec07843c5884a2f6a174c0d3212d04960928407078a0ba421e8007142e322c1a7841d00125d1a203d267080d0f1609282e919de10f402a96d7245e2414920800719160d3cba38009083a009423c801301420fbc1e28974883b16ac1f38055087a07e41e696d7082e165495293b325e64ad220bc571127e1f82203c4290bc210f4b4f83731d365a3c16380552dae07e41a4860f07ce0ba413783ef27660ccc19685950366571c34e91c122a2150c22a43ef82160284a08426f80aa09bc1e0804705f10f363ff9442824b2e6c18a9267087a01541f3846708ca0d2454d8b75024a33ba1e2c70f317d0cee5548aab0f860cec30c89052482465c9e28aa30e1e271219dc50d0a2a115455141259b1a241492080552dae001c3f489930012465c3e18b6b278a042c38793b312ea06cc2e984e702490c5602a843903f21fd4760841085d31e343d983630845015620f805485834b346b140e18a8a05ec37a88f5095606fa06fc4330789015696882e900aa001c8f880e101bd072e5e1800718c5038607085ef03960b0420e841719b2001c5d992270f1a48fca748bdd0b42322c0c98bd7140a5c2a070c0e100aa0b04b0581f9083a001c4c3844301420c5421894af0b362f7218ac3ed035a1ecc0c9904b30be0cec02294128583107402a800705820c521e4c5171a99072e0e582e9882e0ba21e3d217100d0d1662e800717790ba61748344878b22fc2669167248217042df95e08397072c96843bf89ea2cfa1d0c007177d0e2e2038b8c8397015407081cb0fd248dc4b0928309ea001c1c58b3c81c347c4070805487170f2c88d8c1080ab105c02a436da6ae2fca1acc0ff2cdd0d16069841d17bd0d0e1f587b128b506862cd8d44831b1f1c0c687a303410cf62f7913e8677095c12883be862b1074598431185060aca187c51d1a81070e2d481c285df16a424140d3a3e20bbc069430d883233ba069c0d308322f62177c6110192105c069c0d30c22032406982e9800e015216ec3df07b62cca16bc1a92e9d0b263d991e4858b13c475f42c1affe33ba069c0d308422f62069c2c1084617e460282c501a62faa162d85317d6301cbff8b3685830b1460285510582301a162c41d17b10b0e2a8800702f61da2160c42317ce170c5f542ab9ada001c60d429998c2001c5e0429790ce4c5a144c611019109fe2f9842284ef5724199426b8b7e171a130c59f02f606fa12fc5570592009a11cc5f930a508be51c8007136d073e56380071559058e62a8007176d051668c83dd171d04c65c883dd1a3504861ee8be4823f4d5c62f40efa95a1372076c26b17d5038600380df883a2f8a069cc072e862f9a068d2390862) (ReplayFast.packedGroup 6 0x254c02dc59b2b722802018c0e10846483c018827308d6166c00485f10342185c16589071212488495480770012314419d8c20806300c420d8fc90062106c070842300b60384018841b0725016e0048b47034e0d9c1ec805a8063483c0708423001200c463983f3037e083e0048c70837f08d42cd80090c0e118c61940318b3600242f881a10c2e0b2c48492a9006201dc628403186c617c42cd8617120e1abc0bd85550cd61fa401841a18012280462994ab1911042602a83e281c351e421180e1241e2c7ca5b80550012042456987ad142257ec2788a0d2e090426907800915aa25b44b78ad107ce166c2f887e90342582c3e184370c2e241448392412442465c9e28acd0e1e2b0c1a482c7066604240828027077a464c13741a1a41e002456a87e9152e0d8c3c980318f1e00c2046c25704a20232070c3e700aa016e1aa94628063166c2f88617120e1abc37a8909255205ec0d381bf006211c448292410a8a002430087c301c2208c47a868b00b601f4423884f092e1c544f3840c81830614055c19b047e3e42050c273047e0f1201fd4b70845002601f80ab000e00242538d5680130d3c0878009035a02ac3078611000e028406087c719c249ac31280e70e1e12442808d53000e14846c6890511c213dc6a640a1869e043c0558611000e030497f8ce101420d5c06087c7106a0304211844703f2001c0558611069e043c67080e70a42363466c82c71c662414470800901421f1c935870f25fe06b42dc860f034213dc248972d0b2d068600381a081431f1c05041278f620f02060c0ab007e001c52882c30619028602a90f6807f083c050803f04f602ac0038a39018100fe41080ab000e28e401f40a18012083c09387f50142043c0fc80ab000e110c4c398251aa608ac17741278142208400480ab000e00fc5248521130e049a107c2c3104202ac003803f1486446c48292410b3620840558007007e293c3f4921f1432015410796d685df00241dd81278be21864482882101560024003803f04a628fcc2d844301ce5b5c402978d0856049c52440a18012261c00481ad01420f543fa83c910420bba1eac82101560024003803f2da625e21e4c011004611721ddc0a1035a4f6495b804f03160ec2177c03f058702ac00384ee841f10b4a0041efa88a101ca0b41bd8f5e39a201fc0ab000e355c1a7803f061a07bc05581bc83df0024c2d80e7130e1cfc05585f1000e07bc6a68a371476145c43f86190e321c5c48392211ee65c343c8889283df02ac0f741a19a224ba46af403f869e001c00480ab2da60c342dc81ad0c1e00fc529960b0342616c22183b10852041c71688150bc259920d0c0ab0d7d00fe00483ed00aa16e405581ad0c1e17c4003803f0a92064c26f87b32096614c181801b30be0bbcb8587bd0f8a0f0423a91710ba617542eb8fa5098a4a9431c856b059e10b4375870f1052258494183c90c3100fe02a80ab001206b42f880072c16616c10789870762039c0c7985f00ea024c021803f03420b0c30b891110c204a419b906730650d3e003800901565b4c582430d8156001c186834f1aae00244c3985b01ce043c05585f10c22001c29f83bb1496345c6b68d5d0a2e21fc87386190e3210ac48382c7244241fc7b9970d0cca0fa21ddc00930b6039c4c380ab0be2001c6c68521120a241cbd49241244234446af8a410f864f1466c8f732e1a1c4c16386f10f22479a1abcd631a2e4ba46b6434f8156001c00485f103f2616c4c387ed01ce2c1c58784cf16150c360558611000e00242dc81ad0c1e01541f696d3061a582c0fc985b0886261c1f783cd0142063cc2f80930086351c2a083c11d26107c149430d800e002405596d307962c5c5878b0b30b6261c0738ae9160d0c0e0c983ed0f66412c8bf83c085875c446a1424d8a2a3532115c5211609089612b8251077508867d38302804b009423a93d9033d06c681e8ff8824b1d0485140ab8456002200dc7c926cd002600d982f0012209200dc0ab28ce006a055c1250012184429e8247000e006c2238ce112e20ca405580e7259e164c3878af316ee48bc646890511c2286411293df1a2214fcc4093bb1a1902ae0038b77034e066c68982c306ce3e147c6401b8886049400480070c2214f41238af316ee48bc4828d1b0036345c64686c703f21f0c0d389072442490445b8a19143617c411085850b2a0f5c68980c11a321fa4077835310461c3c05585d5298e495c079cedf1fe6047479440ab83f208842ca8585000e02ac50a8cd881571f0c21591eb058e15e43c6841504fa1f841b783d907a5006eb0180e7021602ac688400988820494004841b00364a7c24940098036168c9178909255201dc004843d024a325c1f8820319dd002600d922f12124aa42d1807701e610f4092800919320fc41018cd680131fa41ab81f9087a006c91789072442241492081250c1e0cec00485490b561f0c411870f1916106416385790f820ccc03681b12cc90026211819b02f63e4400492a7040503ce00d922f12124aa42d1807701e5080e20c961481e7117c09281f9087a14f430780f3146a28cc64c83f1069e335c20c8a15058e3a6c1e685d50bc21ff43e0893f003a003c0d891290c6e042c9658283065e0adc12683d481e707e421e801b245e2414920853d024a183c30887e90f86208c387830d0216))) (q (ReplayFast.packedGroup 6 0x336490781ed00264a7c67792a319e10a265ec800719b20d5c1b38381241e0a221c0d20307ce209c3d998dc86cf2f641ab861121fa1ecc0648bd9000e483c66c435797b2001c1ab80d320190a261448bd886c70f6c925842286af433466c4355917e231447092832ad504f619b813d05850d3e12683499aa2001c600424d8a2a093419ec00717f90cee2fe9670861b286400389ae85df27d400389a885a709548ea42cb9846001c5d842c5a9fa42c4886875322090496092909f214e1d0c8544125824a1d343a390ac824b049485042c39f6a1d2c3a89108827b1d243a99100811f053409a813d011d09ee1c6902c84e706b48a5426f81fe0eca060c0c1269107f60fe84e91631098635c9734847f1f2473d420380ee080a11ad0a5022e3dfa119c1ab1f65083e55b80091631080e9a194de83fb4aec2668d8e83cf3dd41628117023a3c6a0e2c6470d721f24c0741bf8e9a424a0d0c6b92e75061674e87e282f702240f341098212164c2508936821344f428585e70a8d006e00d81088183069443e92a904c102ae37c9125254a5d8a050d0070ea64022046c009019101de00f801101ba593a00dc437003601dc3fa80c080ef10dc00d841909e244da01fc3ab2ded006e01f801b086e106416394d930e500fe20c8437058e102ca6c8349003618241f8915707ce16c49d08233007e0284046852b09fa01dc055408dae5a043404684fe815720acb0e863b0c8e1a643e4984881435cb4199832d0d3a571cbed808d802e627a03bc03f0bf202ac49380a1250900fe0fe801d084d006e00d843903f20fc420c83e7058e0d2485b87c1003a003c06e973e8037483c20c82c7003600fc1f380c8807f2ef421b840b06de306460b83d900b5006e20c8437058e102ca6c83491cd60fc400d803f00ee0fcc2d594dd01824e4433c87a10fa211a49b69165047e02343f28e7e8037483c1f9801b183e2f044978b3e80370fcc20c8437058e102c1b78349241e0f6400d87e902f62cb42d181a70f865a6448288b724820f4c41f882282f7106421b817a8037106421b82c708160f9cb9694d90692572c73583f113a22d045f48f0b084616aca6e80c101424e4433c87a12f664db48a682f91f32006c12c417b858e102c1b7805b835210d462092c68043008400a800d003a016a06ac5150a422ae203bc34900ed030620c82c71a0e21ac20540abad3a3a3a050c927308658842b1800f1f664bba046c2c729b24e444328cfd025e571203bc055086e0b1cbec968f07320e5c1ca92890ad20bec17c85a904b1016eb6b962480633f3c1c08fd0804b1fa42d1833c8027004c01f841b1f3a1844004803f00260094018810f08460304009803f0c220024018810f004a57c421180090c2202ac0bd805b168d009627080a0802700fc21187f5083602341be818500ee0fcc21b8e6b040603544988fbf0e6e1e3400982d3037d004e009802481c314846374077884600c403b808d807e57c4211859b01c202341f98437038a080c2f881a0837f5e243ee8a0d25490236070803f0062043c0048611086e0714046803f2be2016c21140e1807e106c21180e107e610dc10180d5037e05bc0e2911512624bbca2f41c5886e106c3d68a112bf613c424141bf807e03841f9843704060024619841b0f5a57ec0e283c1204e5362070c03f083600c408784230012184411f80e107ce491203bc18506fa043c03b40e1801218445a3817b0155023611f80ab00aa0f9c233403f884600fc43b8423007e4ba4107403f807e10ec21185f1011a038411a81ed037d08d601f8437011a038400483f3208e30ca0dfc59b07e60684bb59046834353a466b403fa41e023401f800918a2108c2cd85f129d234fa01fd20f0342023401f8d2e834302340048c4f0342483c62941a1811a00242f880310846166c30b89050fd20edc6258c33083210dc16394d92b960d2474d89d913b64904070810f0b720fcc3e193c50e1e5874199841d020a5b2c0d081eb079a1f04965800f0c6d06862cd85f10c2e241c9108873037d023604680e107ca51da046d20f0119042621b8202811b038408481a1086e17c4211859b0062043c30b89070d5e0f9404681ed120a459c11a81a9273251040738d85093233c45358e9b058e5f641a4850b065a0dd439c87330cb24ffc1388f5905ba0a1a11ac0e10212068421b86110be2108c2cd8031021e185c48386af07ca0234482916703da06a49cc944101ce36142a1813d19e23a6c16383490a0e141419685b90e721ccc2c887e524b6105a0d0c5f10846166ca74810981c20f9421b8055001211941a48c3681c3108c2cd803101c2446c08481a10be2483ca748b82834318440048031021e08fc0d083e708c50686211859b0062446c482916702124ce4a2b410992124aa44838873120a459c0f6817b034a4e6cc15986a81c318440048031021e08fc21180e1168e05ec619923b07b2118a070c3e7241e18440048031021e08fc2318cef0846166c2f880310c2e241492086110012043c11f8c43280210b40848c8a8063108c0d0887708460684907803101c2166c2f894e9160106fe7b98a5f0409068621180e1001200c45628185241e2b544b6896f0b36181c569841b00ee16e41f9843712621e3440b84f10fbe5e2c02f92a480ef002430880aa8063108c01880e108d6446c4838873241e) (q (ReplayFast.packedGroup 6 0xd9c408442586ce10921d8c367076105861b38160888f0d9c7d2444186ce514a21ec367289510ee1b397c288730d9c9ca443786ce4c2a219c3670c8110ae1b3942288530d9cbc1442786ce15d220fc3672d8510761b3972e88370d9c965441986ce5ada20bc3670c7d10361b3960c880f0d9c49f43fd86ce46aa1f9c36726e10fc61b3872e87cb0d9c96243e386ce4d0a1ebc36724b50ed61b39188866f0d9c97142b786ce453211fc367126d08be1b3914e844f0d9c32c402786ce009a0d7c097056d05b61b381d702d9028e62b80071771006e6758c010036217a035c3670b1e162c03591ab22b6009a02fc3370b560d9c1eb8679066e015400c87a100be1b6c11f865880bf017c1ac842b05e60ed489980d306b20cdc1eb87a10cf2152402f842b05e60b8c17b80552c7e1c0c36f81af1f32173c113822f0146090ca9940a38a9206b40f280d305e608ec6da82ed00aa3ecc00780a32e3220aa11dc54303fa54c2051c98d014654c436581fc845f36d402a80d307c6091c11d422781a636d42018055045e0f8c04683e50f9e0fa4113823b84763eca113c135044d0fa68948fb2844f015400c805307ce164c11380fd00de04ec25192c317950f9e1b385970b3a08648a143e58fc61654478422f9b6a0154069822f0fc60d5c9e1941d09f20534a9b81bb2a610f8e1209532845f361c11981e4835f58fc1ac80d300be10ac1798db508060f5c33c83370a921564b23860f0b1e163411781af03ca361c3f143d780be0d6421582f31c7500c61eb897b00610f5e7c48f8b06fe3e0a1dac3f91b690cde02f835908560bcc02a8e3b1b6a01ce33c975080bf015419b819b0b720cdc039805500be061219bc3670b5601cc1ac842b05e60b8c17682f700aa006406987dd029e017c3f1855f0b1a4a9488a86db076a0ef41fe81f9066d0f5686c904d20ee3d1433983d3815e177a1e4d70f1a8e2c22039d63100e50ef681d908d06fe422219bc337209a41dc7a290d3015e0af48df92ac866f0f1c08783bd06fe4314864833720e50f1e12181b0877b40cc82b833720c90c360698bb1178e2f4c5e89227179901ce1b38055222a19c41ac842b05e60b8c17680192c7e45341de84150bae17740fc83612e661f3c3ea81af032201cc8d5968b0d9906be1ac80d304820c32039c3670bba178c0c891ab035e5ad403943c58f8e51ca1dec055222a0d6421582f307fa0ef21c6c38d1c4639bc1c38e50871b0e347108e2a871b0dfc1c68e5e876b015423c83b52e650ef602a83612e661f542ae8799076739cc717837f1cc50e4e830838d220d0cde226889a84f7400c13d8fd8861b0d6421582f31c3a400c7ec879906fe100c7fc4289a0e241fc3a59082847752b41fc9380845f182c29f80e31d2908061b398d11f4907fe18d815283d715742ff40e381c6360c0f585171b1d07ae58d80e381c6145428c8b1881c72c542908d8081bf034c93640dba7020fba06ac0412df902c61b3801911dd020e1ac822e803300641ac8a3880471bfc00940198046038c00c85ef076602c400383db134e06a44a89743051216844e7878d1c5226ca011c25704aa1c7c00c83b3000e5d0c4e74019878a0ecc06f80e3036e001c12880230022007c12b801901aa036c041817f1f5e3e7c1c3893081bf001c06f89a706ce001c0118011131606b410040df81aa038c1d98007137e166c4a840d58766094412b87ab256e08ec1de40b186b20c340ff80e30bde001c1ac89c701aa262c2d183e10c2e5dbc482891112d6459c463845908a60cdc21685570726039c07d80b1134e07acb4a40d5800e095412b80df134e1c7cb69985b130e273c07389bd01aa349a06fc00707b6037c21781a9139e47dc0f580b184aa095c05841ff83fe0f1600389ca877b094412b82ef9fb23fe41c3902c83ff0ef48f88007138e0ecc00380e306b2273c4d380df86ce10cc06f80070caa194412883db03fe24bc22b896b13160bbc19b809707ea18fa1dec25504ae07e450543b7921a5c52071d1f101c50e6606984452dad080e3b5830081c70d641de83c504060e6407183b706b20c3419b83c706b20c34069825104ae430c93887ab1cb90f1e00389a713961fa41ed845124650d1e1a38012876f0d6418680d304a2008c0088257076e08b40cb90c2876f48b406982510046004412b819f076e3e5a1e2c3590789080e1ac8203078b294400389ce84070d6421883bc829727244cc40e384060d640a580d30776038c90593a5028e01dc80840e381c63a049168e5c81c7034c1dd8359061a19541288011003e190c12b8f970f76038c916439986b2052a101c35907320ecc1ac814b04060d641dec0c91361038e90180e3028e01da101c25104aa0bec37682571c2a1e3400383db139e599c0098e5d2df2157410189cb078e48e2101c3670caa192c32197c504050eeeb27801285f70bec00943b78caa190c90587ba87670d64186439981a6052a1c9c25504a657f407f832c817b0d9c12a80bc86970d2c0094381affa004a1b3c359147a001c4dd43598036004a1abc5b9238e5552163c2c700250bfe17f801286030c040094289885e253a136c0df262907cebdc8fd882fb09b409341738e1e0d62030c7e90b3e15141ef87a900c648f495193a300c21a440b9817d03e659ccabe401380260a24675401397b2002461b8bd9000e) (ReplayFast.packedGroup 6 0x6406a985b035a118c07685d5082a05841bc815682c3125c2bf844682af00641d88fb30385035624b84cf0b5215241ac81f90886183c17182f705da015400c80d325f207d42c98595036605840ab85d5082a3ecc06a81c307ce03ba06ac5a9032e03542ad80410ece13620abc5a903f2110c307801908361acc39386a306660a0c1f783f724ae1634b4d40b186b207e4221860f05da015400c80d30bfe02c4267849701da4be40fa819b0b0a164c0d981610836191cb99815682c32564221835909d6003405f825f14ca23e20abc49705c60bcc1768055003216241ac84471cfe0dec14183f71f2503b64ac8497099e07e4221860f05c60bb402a801930b606b42db810109d6106c3238e7f23ae1784b9684148163034c2ff835908860bb42c480552c6258fc02f97330162618494b81ad130e14fc06681d310064ff436d8560816307e4221860f00aa034c97c81f50b0a162c2ca837b03d202c2070c0d306b20d2413680a902c203840ab80ed1595055e28b833c81db0584069820e81c3055c17182ed01c2042c2a540e184da02a40b080ed01c22b2a076c157004603b2136c35901a6055c0b0826d00463544582830f0a2e35344ac80ec84db35441158d5282c30584136433781a615c41a241bb81922fc20b0c15706b206ec0b080de83770bb41718157084215c4076c35900aa006426784970376028c05480ec83770cdcba440dfad9e037a0b0c58908421cfc02f835902ae143417b82ed049a58fc07f8155086e0a54ad34157884209b40dd872d02c2143417182f705da015400c858901a60d6408f805f0a420d3c07f815702aa076c1208443020644a404783f6869f034c1ac820f039e02a4582429d853a148428e8c64853b2b2428d8ad084db034c00d41bb82c206ec13680d306b2047c393834900aa006424b8359056e143417185890522143c28b829d160a2fac6aa8d4125d20d94211429d80aa0064069800701522fe455b8bb90efa110c0fc81f5313229ca148c359067a3532136c023023d06ee1ac824d01a60d220b0c72b0e76034c0b086790ce20a440dd41618e761cac02a8019089e0584195850d05ee0bb406983590376038c0aa8099053906be0f98588815316241ed81af015209b416bc007180d06be05482d683531b1c1fa81ae8153001c0698c01085e16241ed81a908a6231494188bf116e47dc2e0861906c6015400c858912a2166421781a907b615b41e8836f0152001c601844b01a65d741a74363885e0d8c2c44419812e106216bc2d7000e034c60c42d78f860b5c2c4443786620fec19a40a9815210da2c4c35900aa1624687458d8b5650ba2c4c0550af3001c5f3457584823f5212dc02f04b515ae3e68f1702223cf221dc22927e5048615d812116690316114843b01890b0e22887da827b1d64a8d861a824b049409e874f0585124e228862489071b1c3b943bf877e307a053c2db014d0e2e1d5839527010db60698d508583055cac8815485570aac5d6920f07150aae410811f86b2037e24180df17e603242418bf3055635b42498009023d0aae24180df1a2e2fcc24982ab0012317c0f69119086a21ec4398a21263a358a06fc48317e6124c06f8c5f0ad60db40f6892f086a49541608b8c8ad7120c5f980df18be124c2b5888112c115ae24984831ada1fa406f923318bd037e2418bf300120db2009c0df00250806100801286770cec00942d385a6004a2b4d497002501de03b80128443088400945638c9e004a010c02100250d961b28012879f0f3c00940c5818a004a12fc25f00250e9e1d38012810b021400945619056004a2acc5790025155eb7380128aab1b5c0094547ad22004a1cdc39b0025021e043801286e30dc4009453d942a004a283d3b5002514069c8801289fb509c0094447888e004a214c4290025109e213801289f3535c00944f7ad1e004a278d6ab002513be4b2801289d359ac009440d881a004a271d52b0025138689c801289bf1be400942f385e6004a17ac2f500250bae175801284cf099c00942ed85da004a173c2e700250bde17b801285e30bc400944218842004a170c2e100250b96172801285c70b8c00942df85be004a16dc2db00250b6616c8012859f0b3c009426584ca004a267c6f700250d7e1af8012869b0d3400942fd85fa004a266c701002509a61348012892f1bf4009427184e2004a17cc2f900250d761ae801281af035c00940d981b2004a166c2cd00250db61ac82ab89220db4155943106b2120c24b436d86b21244249836d099a001c5df97ff252a0e2a266c3591aa512161168e09306a604c0c783ee86db0d64249848306d9037e3f8880f090902ae2fc85a701a64adc3d593d90f4a133406f8817009e1fcc93b80ab0ac1133606995170f6a43f2253ce8f002512861ac84831aa5125e0648bf2892735bc0038c1c89230d643b244858e0202aa0fbc1f7004d120e0038c0286cf11443f042d386ce0b4a139c36704e502ae1b380aa88f30d9cb0d410986ce04221b2c36706c903be1b380ee84bf0d9c12f407b86ce01ea149c367052511d61b3933a88e30d9c2ce446b86ce151a234c36726c1119e1b38808810b0d9c042446586ce2032227c367089d021e1b3808681530d9c054446386ce138a22ec36708b90dc61b3837088bf0d9c5e2445986ce396a22bc367196111461b392a4889b))))) (q (q (q (ReplayFast.packedGroup 6 0xbb41ac8f0502b63ae47ea90131be619bc0e780a9239502062c480d3206e421c1bf908b2b7a3faa019c0e105e60bb42c48033018a40da019c2f301c216247d5805f06b21cfc00a82e305ee034c05f8f2f20623e6c0578915006622848bc8857114a3f5404080cb000e0d0205fc0e10b1202fc0708fc4818b421c1c28fa28103043c08e824503b63c12038c0e105e6020202fc0e105e61624066805f00e203143eb945c818b017c21080cd01c20bcc17b82ed01023d4c85290ff20c219e433986632a72223488288ff233d0206a2e858880e31084058405f8842162402f8071019a00543eb80c480e30bcc17680d300e202041fa82dd0c5a150a040c14b002a0bb4069835904820d64b1a80de80e3108402a835900e20fdc058407182960bb417180810662108406680152c7e58c417982f705da01542c480d3018a19e4b9987030dbe0a1c3f295a71d5201c4285815300be14e40e987d11bfe46c2040c42101020bb40a5963f05c65b2c197835901a603341798589071207ca040c4210b1201541ac808107ee017a040c42105e6162402f81d31fb21624210805f03ae0d64069814b01be041c17b82ed010200bc01a8eb31d761d2475e40818b12108402f81d703a616dc0db84a505c6034c0ab91130492196c31586630cda05840e182bf113a212c0408f012b023c1a0e1d07d2b0242020b0c10f27de56048114157884203341718885111645e442681570e061b3c15f8fe682af16dc0db84a50b12034c33d867927de043c0408ef7070e3c220a5c4212a7219e40668015018b0bcc2c480d306b20d8406295bd05de1622062c14b208a03148654107abde150a076c6930d320cba066c01505c60bb42c4805501a60d64210840307f21014b18805f019a09040e9972d06f6005c07640cd88420bcc17680cc81db58fc2dc83f50ac20a1c36d9539065a19ec33c856723161834b2840cdac62015488a858900be03b43eb80cc81db162406ace3d1fb103361fc86792a720f14b1a811e812b034c2c485751fc63c9c7c789150722227480d808fa2de1f5c3399018802b015406983590842005404780952c62110c94b8156812b03343b3875d011e005421080550032034c1ac84432c064a5c94c984d25da15640fa80ef0202532c29d977f1cce273404a40cd802a038480e408f80aa00641ac80e1002a033406a8497021603ec17182ed01a60dc404785b50a764072047c0550032162422181f9252e105404787fd056e1fdc1fb40d5821603ec06994bc819b0054b01408f8fc61d9c3638e3121ad005621082e305da0d6400a808f2c7e03340fc80550032162402f8443082a616c9d9832d056e0fdc33c8756819b023c00a842101c20bcc2c480d306b203ec085853f0162091c0e990611f8a02fe1c290c68163017c2c4408f8162086c05882150432042c07d808f002a183c07082e305e60bb402a80190b12034c1ac8247082a17542f087fd01da058429d81d51f5502c604784210162002407082e305da0d6422181c32765023e2218497002a0b8c17683590c1e015400c80d303f210542f087fd056e39a473f86a10ae21a7c3d340158412108430780e105c60bb402a80d306b2110c00a9631222a0dec00e81f50452261c0ed853f04da17fc1118803019a1b6c06f401585da0b8c2108209080a07e422180552e5a183c00c80d3041e00542f585ff01aa023c0d6985b03ba041c0f440158886083c267801909d60054006801d017e3ecc1d8832d0eae097a107c72d0dd1082602a972d084202c4004860f01c20b8c17680190b12034c1ac844303f2101402f84cf038623c49d98987020e040427585eb0bfe16b406a81e9841e05820e1c58900be01540d6821902420ccc3ae90d68207418488383911f8903161c88fae8163108417b82ed00aa006408180b1018a03ec9cb40b1820606b405881c30f6e183c17982f700aa00640698359088617fc0fc88f9252e261c080820904da0ec4029809103d109b60fc860f0a9e4e048c7840528f5082606985ff05c60bcc1768055003216240e981d500be133c24b84eb0836191cb999115071a05820f4c0d3195d040e0e180b102060b8c02a844303f207a4b9986792ea21ff420a41038162070c3db80e105c60bcc17b82ed00aa006406983590336110c0fc88f111f20ccc104842700a61d7421c81030a7108260d9844306660cb4ae380d311f252d42c4814d052a54c20e1c5490162183c17182ed00aa00642c4844303f20824c2d81ad130e118c2d68107041e058402f81c3044758fc2d6800f08b649dc3e88566841f191c3fe84a323921052104c1f9088602c4307820901c20b8c17680550032034c1ac92f903ea16140e18497011e536c7d984150f060adc7348e7f06660cdc141810b04320fdc29d83c2811f034c22181f906b24be40d981f505c60bdc17680550032174c2ea84151f6607a4199832d044623e4061875d2b8e023c0aa41e986b2034c22181f503f24be407082e305e60bdc02a801901f6042c10c83ef0a7600a480d8fe31e4e3f5433680af057a24b444e41c3ac621e641bd96b28163183c07082e305da01540698359088607e405885a901aa1244b1887990baa1054066815783ea0dea066c0d30b12017c2219861252e616c4c3853f019a041c40186db065e605ca7e910481ab16a42a481f90886183c17182ed00aa) (ReplayFast.packedGroup 6 0x1574066811f09ba260470e83b481bf451c04e81ab235e579a035c02b010e162202fc3470fae1ae43ea86c30056015400c835900be01ac06f8103056e0fe48f69003057604c40908c5726ae0512081c78d0b120154c5e810281bf005402a8019033636bc6db840102d215741cd802680d70154bd987d70466494a02fc0df0fae00ac02f858900aa077c93a8db480bf015400c86b90d860adc06f86c70d961f5c3ea802b0b12017c2ae806b010f06c4801406b84ce49d40cf816530fd017e069835900d6017c2a1901c80d705ec00a80550032624404b81ab010e1034035804d0a8d037e06f86c70d721f54361802b002a015400c810703361e842ae8407056e0b4c1cd93c10232047c7f98e1d20521b8c82941198c1a1b8ca0241078fae00ac2c48031051e041c08ac1772005041e7c498b31f15040e0768b891f2103b62c480d3000e02a45de80e1965a48d421140df8d86015421092da8197032c3a58751221d032e88180a78e8a4412015c42106b2034c121835d0482025c1fa8261014e005402a8019058e00ac3d087af044e032c0c8818b04de038406f97e306620a0401340df8abe09040c887af0486025c1fa82610f42089c39980df0d965454a2240e186ba015400c82f1289a1032065c35901a6090c12094250196238a06fc18b04de14e416040cd8f8e13ca015d1f106b2034c1208243012e015401580cb27fa05bc3c680cd1262108a066c055019202fc1b640cb86b20b1c05380d304860d74120801500aa00642ca81ab081a151c13383fd04de009c16080c309ce511429c40a786b2034c121835d0482032cc3c80a681970fd402a80190899029e02a835901a609041fa824306ba025c36382b904ce4ff434080150032029c0cf87a10851029e02a83f506ba025c36382b904ce4ff4bcc868105e20b6c0d4873f021e16e40db8015002e07ec0c587bb038a1e0c3c080a7064e0c9427186e527f6128c4a180cd019637146e68dcb1b920da46d440cd9d2e39046f08e4b1b7e36ea065c0cb015e0af48bc88a5067e37546d989ff1c8d032e71f90f51b6102fe2c480d3182e5d0c60c40bb8b125d0c5a040a5a0b612c477240958b720672047cdb50b11020608d81151d6501ce08c856a80773c5c091803a80e35164889405f81a60f24054829d0689014e5d880a9178d010675587491d3d00ce1fa819a802b038417980550032162402f84970066014c734875d0f0a040c02f80530eba010400a80e106b2407406995bc80a70104019805f002a038417680d306b201c4323805307f215642b095bd052a01cc0528fea80e70bb4019804100e2191c02983f90ac2017c2ac829506b2034c00a95bd011d014e019807100be0b8c17680730ece0fe40a7832f05e600cc038878500be01cc3b387870fb616d43db82f7008201541ac85b907ee0a54029828100460b8c17683330f12015400c80d306f217fc05d802680e700cc03886470082005407082e305e60bdc17680d306b20fe42b083f504820252038c0410066017c24b8023002a0b8c176805500320d6422383f901da39fc19982850d421a7c141972d07ee44541bd977f0b7200740b591d70b9e182c086857b2dd601cc3ed40418066017c07082f30b120154020876700e20e4c86b4071892e008c00c97510f0a16ac10040418066017c02a8497004600641b887e30fba16acba84033810202fc020805f006600543b3875d0e7e0b8c17982f705da162406983590486043c29a80708103010417981ae80e301c401492771e3901c604080cb067e22a4452916f22f201c41c291130cc63f1a038c0712065032e7a190732aa2432205fc04100660054179858901a60d646da81f303b60534122404180be00cc17982ed0b12010405280bf03ae0ef205fc01505da034c1ac9346814b1d9c17182f305ee0bb4040d0ab20763d048388ef507a61c6a020c05f00661d9c3ae801505c60bb406983590102090c05295b3017e0cc4020829505c60bcc17b858901a60d6406540418082027c14381d714b502fe02a805f06b200cc3ae82e305da034c00a808104860294ad9876705e60bdc2c480bf03ae032e1e383d4818b0adc20a40bf808236bc29393d2814b1d74047c73f05c60bdc76f902b1fce40fc794408180be125c019853525fa14bc087808106b21d7439f801505c60bdc069808f017e090409d80a4817f0cfc45488a522de45e41248fe1122a3c92052c05500320b8c17982f705da1624198815303a607540e38a5b088e15341b083b30f02250a047c05f0a6a01543ae801505c60bb402095b3026e0534bcc83310392023c04b81d91c3a5992047c0550032066c0528283052a12ac223408180be0d6400a82f301a60204047814d05e63f62047c2431fb102063ae84970e7e0b8c17982f701a60d64047853525fa0202047c2431daa3f5c7e6903f1e4102061ac87670eba1cfc17182f305ee043c29a903300e245e445283410152058c82e906309623b9a038c915057e1b64799403380be1cfc00a80e105c60bcc17b82ed01a60d6403880330dca02040478243021e02fc797903116e6245205fc33f115222948b79179049241ec48a8f50811f01c4019835905da0bcc07080150102023c3c58588811f1b941ac801501c20b8c17982f701a656f405f81d70aea3f8c7938915011e227205fc05f0e7e005407082f305ee)) (q (ReplayFast.packedGroup 6 0x6841fa85b900aa034ca0c94450fbe5554361842125b602c407a8179039e071c1ac80250c1e49bc21d8597023e06440f3919500de032c0fe90a4839f05e41fa85b90fbe4fcc012417981ea0fd4a0c8421016216e43ef805500320744048808902f20ff417e83fb26d6009207ac04707ea555436180550032068415b85b90fbe03d411380ed0f4239641fe802505c24fc207ac3f52aaa1b0c02a80190342108415b85b90fbe4b6c4d5855d004a183c07a80b9222106fe0e78751037d073e872874f212105b69c58896818b0ff4062411b825e035c06c846a81eb07e40d68055003208a407a924d30c2046c23283f902d902a65c480070151072618281fe815302a4596817f08450716a8785c104d5070e59a80091715021e120808680df01bc25e84fb094506f602a801901a61b2c20384e50a7106c60308abe8333001c5e5419783322fb2031c063157d0596145984282c73fcc81490251fba058c76f402b8f1a47c40b2834700560ebc1fb4165832e00540b28546832f034c1d786812cb2013401283f5088607d40cb4165a3e21e340b283f50057074c94b802a82cb034c1d791b907ee0594478802482cf0cac1378167082906862dc81a08027205c009881883430fd40d041af800a57520d4c25104aa0bea0d2c4790a11067e2989722833b0c1c184846a8333001c60597431819037e2dc80de8323018c5878007157d05f629b877882f349d4a544177a2ae051c30f40e781ce0e641f940e7a7b633ec236839928ce16c4069817901ce0a8c35c86c3088211a4190817682f71b9c36d82fa81cf05e40738cfb0ff6519c06991ed280a46b433b832105f505e63fd876c81cf33ec1cc841f0eda519c67d86c10d6e0e64220846906421b2c9ed85b108da3b5c06982fb05fe039c1ca86d282ef3b5c17d40e7acd22fbc67d406386b2039c0bb8009156605dc073800900c613d454a40e781ce018c0bb8ac709ea2a5a073c06302ee02a44978a9e80c705dc2c4806301ce00240bc8359039e2c3443b843514422c5a0bcc17701ce0d640049357039d039e03183591565018e003858900c605dc054844b039e001c02a80190b12208421883db130e616c55c80e708a6492c1aa8515162e0b4408f417781a6208425f8aba82d706942d287c307ba4b9414b416380b2103a071c50d01c645540fe416180ca027a0afc0e31c25055e10182f8829715e45f2414586b215e4687408181020ada082c105083904c6082836682475e7c17c40818c96020208dc22904e501b6129806c8233133c1d3411587d605f2083c1990031041611280188207118400c40ed84ae1e1411340e580aa0a4a070c007156d018eba18abc80c3001c55b98c30a6e631490193a501c20394211405b8b3e018c1ef805b08e6093c03040e5800e2cdc5dc89b513720182070c0071809018e95185c500c501e62ea836a80e701cc00380788103191c31d83530fed01ce2de8b5880bb37d47f58f5d022e3b7201dc03b1e0a020402e8ec6807701cc01d40df87da119a042d0e321ce3d3c94d8efe80db02cc036802680d70ff4209405f8afa039202ec7cd00b900c618a815e80570c340038ca518464d5c653402580aa00ac018802507ea01ac7d997b3308d00963c6805500320d6401280ed0f56033404240258f1a16240698359004a017c1a28b8b31b635843d58d692ebe10b49e584be80bf037c01882ab00be00ac00a902520521d3c1a38ff281bf00941ac802b0f1a162402a817901be0d6c7c8402586b22ed40188bf301a62fc459a805f00561e3400a8055003216248129029246a1d3c3a084231fe640ac3d087ab0f5e0d7418b802507e217347b040df8b1217b40bc922f2da20a62012c0d3166a2fc45fb802517e90216069800701520d1459681cb004a2f02018c35f002a017c3b880850d020d64018802b0f1a015400c858908ae519c73487a103363e445c480070152038405f408586be1cfc02f802b002a1de43b88085003a0b1c06f82b3065240a47f38ff31ec236fc76f40df85fa13f4a4d40c3856e0b4c20a408580be00540188055003202140cd87a10f5e10a2042c58900aa3ecc01581f2806300ac2c483f5006206ac9298169010e00c41fa802b0356494c0c5816730fe62448a3801d0b7205ec1af873f00be005402a82f10d020a34042810d018615cc0e2878108b6385c6e38e031c0e05746e940c380aa00644099419084a1dc2042c01500aa006404284590e421dc2042c60b05b606ac2a785b9002a01542b987810b2e1cb43b984fb066100c601585b907ea05ec02f8055003200c404280df04ce009c1fe80c281bf16e41fa817b06be005402a8019020502161af8055003202141fa82f105720244a4d9829018500c61fa802b06be017c02a80df05e20ae40488fb30061040e15c82fd01220b3401340df80560d7c02f801500aa034c16383cf09d2099ca0f801908320fd406f819f0f4214ec7348482806316e40bd80550032009c1fe80c306be00542c480d301ae0bc401882dd0a76067c24187a10379030e02a8103059a034c305872d09ce0414270960501860ffc2c98587017207ac929410380320f94729941e80d7017c015801500d60b9c3408267020616e40bd98b1020e2604b67811e820f16e402a801908420ff4aaa81850aba1092081c1030b1204547c8410380aa00640cd93c10f56) (q (ReplayFast.packedGroup 6 0xcba0b7c609021e04e40f3852b09fd01ce1ac98c300e607fc0cc8b88808700a42d882df092e00641b880230d8e50643ed8ced008502be0f380c480870d640408079265900a600c8371092e0b84b2180430052249c16f82f5069a1cfc065819701ea034c057811d02de06dc0c1875b020a2464ac4418381a601bc169818282df05bc0a242e186b20064a0c808105c10bce13080d3095e01c2178c2c700f1020622182c701020b2a050c359014105be1ac8e3107ee05ba176c35905c10b9e132852285c70d645f58009069106fe31e97de81c7038c7548070802b00540df4157802a055a0b3c01502cd0b8600a8aea85b70054b6a4085802a0212009c015002505ee00a817a80f3005403c406b802a01aa169c0150f950b2e00a853c80ef005403b42c1802a0eea15ec01506750aee00a8568844300541104021802a008215ac015079904e600a81388563005428342ab802a1402152c01508bd0a8600a84a682470054091429f802a36aa14ec01505fd0a6600a8432852f00548614293802a13e2147c0152dad0a3600a82f8851700549774285802a4582117c015045d09ee00a8f3484e700547a5426d802a4142135c0151e8d098600a90e284ab0054847424f802a4382125c0151039091600a8816848700547bb423b802a4252119c01521d108a600a8f4c844b005482a4223802a0c0210cc01505f5083e00a90be841300547d04203802a42f2100c0151f7d07fe00a8ed283fb00547dc41fb802a383a0f7c015210907ae00a909283d3005487541df802a40d20eec0152121076600a8f4883ab005482741cf802a3eea0e3c0151ed5070600a8fe8837b005476d41bb802a3ba20dcc0151ef106c600a8f128353005420541a3802a3b220d0c0151edd065e00a8f4e83230054835418b802a43ca0bcc0151ef505be00a90ce82c700540fc84430821048600a9006823700547454105802a43c207ac01520f1018608798c30e560b2c0308ca702f22f1a030c00700c22f4a062c35923e20312078c0152b1a36fc44e8eff10760a34152884081a7005477f40cb802a425a062cb05000e06c205fc01501660374024832305f502ee0038bf88153005487740a1802a445a04bc01501423fca046c0150495021e995819a80ff00547434071802a439a037c01521d9014e00a900c80030054000402586be0ae200ac02506b2014c2248014804b0d648f8802480c70a840dc402b8056443488587452155015601a807080a74f2c00a402baf5a42bc3a0874f21610056012806f01a601fc932807f004a015400c802b01e200540698053000e15440378589057602fc80183bf07ee03ec4788443021603bc2f780bb068e018c0d1819704ce184c28b85471fb23fbc80e8f55202d01fe012801503f2015400c806f01a623c422182c72c0606cc47c811b0aae0d2c17e83332b8e1a74133875704d20fa40624053804a014c0048bea80a7015406981ba80570094037805501a60234029809700fe0f6404380a90056304a054c055011a034c2cf80a9056a3062054c59f01a6446c48492a90e220702043cb3b167216ec5a0407f80de01540cd8053004a02340908fb680a716240378b8900aa009404680d300a62cec59c8b41024216ea029c055011a1624069817f2db200ae27a8c0e804b01bc2c4805501a60904012819b01523e42012c02b00a6034c03782410b1201fc07a8f91002a00941738267205a45ec1c793d5010e400a03fc0d300de09042c4807f004a035203fc0d300de09047ec85ab0aa2162402a80ca805716ac2a880d300de09042c4805500fe00ac07a8fd90197032c240901681eb034c037824114c205a47fc802510de162402a902d01ea0e0c801816f010f0a2c1508162805701fc037805500561e6cc2181048057034c0378241031616240c897b30056021a0c8c0d300de09042c4805507ee09ea0c5c5ab00de162402a87ab0bfa4f64a6e892705dd01fe069806f04821624a44806f256e001c03f4179a6ae3292064c61123e203220b7c04d28c9059e32186510e0606a208cd8c5033504161fb87dc81f314cc24540f5853e625a065c55f0ab6537417740c386b2090a037c35900de02c60cc8c9c812f2fac06983490012001c2c48423014611bc6ab408f8bae17a2037c5b90b120fd4037808f0fba47ec0f282a51c75023e03783f500aa02c406180cb012e027400a80252cba047c07a808f0f0a10041fc93eb2a7a0bf207ac05501a649d42a181fd220643fc3a790a4819701bc9fe81ad0049030e1ac806f01a6030c06593fd035a03e2065c06f01620fd404b809d08ee1624069823a81870fd4c1198b081630d6403794190b2a238c3e281ef0d8e507c0d083f500aa0064069824306be10f400a87710162114434082b10652616a058c0d3023214ea037c347084201bc3e28055222a02c40e880c3252e0092061c3f50b121f741528360816301bc3e28055222a1f1c0b781a107ea16e400c858901a64fdc07a94170fba047c05886c306b20b4c0828361009a0bc4061824302f2062c09d81670195062e1ac80d307ea4fdc12185b90fba1b0c08287c503420b4c02a8019080e1b2ca0b82c1037a1ccc29c41798b124c3484483832165030e1ac8055003207e421d80c30322086c0f340f587ea01bc3e285950342015400c87cf057201342b986810316009415b845c80df) (ReplayFast.packedGroup 6 0x7446da8144807b05ec006828d0c8a3d6410c953d06620a1cad4949b01c6182426786510c9a01ec36e863d007a111408f82c50c3a10fc05c403d86fa05ec006828d0c8a3d6410c953d06620a1c02195a904fa01d421680e3099e038436e863d0dda01e41b78445023e16c402f8e0b02ba61c44a4810d000e00f40bb8183018205f201ec14f0e2a3f9481090151ebe3f5c331803d04c5053e0038200821b0434603875504220ce40a741bf8a322ff20aec7dd074662c2006c00d04320a34071810501c2052c03082af064a53da0a5c3eb00c101e607185b100f2188a082c8bd0c9a1b741bd81450c1222f40f982ef040e16ac2ae8494801b0a347ac86450416003406e82b107ea0a1a006c28d04321b74071820b0b66017c7058f59117a194430480e102f611140068207008e0b4c888837d00d60cc41b7827d020a02e46f18dc1022e3932082c651051a0864267811f117a038c070817b0d9e18740d28289057e22748b781050a32043605189031b090416782825b20c1017e30485f909290036328828d0c9a086432284cf04163d6445e80e30c12038436e817b00be0034059806b06620dec1439817223a500c05c82dd2c0a18740df405f8ca20a3432682190c8a01ec267844504163d64071860902f618f4086805f046a18748c88409052e0ee42bc814b02ba04149ab811a846b038c10585b3043205ec14684cf1eb204340f2940301c21b7c26a850308fe06fe8b182351e090436c0b8331021a5a041fa81be81c7086426786df02f6038c1468219099e54f400042d3808e1944059826f22210ac615c8060823304640038b2c855726b403942a5a13212c484f429d89b201ca0e1c241003505be0b78007181104660e1811884f302dc10c40cb8e9e032a0deccd5037907ae0dd827903d500fe1d6803e852b480c9fc41119dd63ce40888f708517610c127c5470cf2099a11dc31f0519054e0a9823a8393072418d823b8b9603820f4c6892375029e05387510e8608ea053c0a703b9073e0e7824f0aa607a213cc4b104a907de29a8072829305240fb42678a8e59041464185893201ca070c0e1030909362d78072848f5f1c039417782ee001c5dd420d8b561ecc3e394732d8e19ec338828b041a45ea09cc3a10271059659b800702c9050610c81410445070e1ac81c282970d640a540a386b2028a120c359049908ae1ac822a83970d640e541f586b207d211ec35911e108761ac824084370d641fb420b86b208f2100c3591aad07fe1ac8d4c839b0d6468741b786b2315a0cfc359147506661ac8a36832f0d646a8418586b22c120c1c3591ab105f61ac8b8682ef0d6462c416f86b2356a0b6c3591aa905961ac8b8482bb0d6468c414f86b22ed209cc35918bd046e1ac8c4482330d645a4410586b2346a078c25304a20376159806081b70b1c14640d386ea06a2062c02707fa1034b084099813201ca046c08d017f135c03940bba04a40742569016813b027403940b183da17c4a7d820b0ade15dc4798614815f50ac03940878cfa1c0a042c34700c101ce05d807280ff160c001407386b23502012c6c707d60994012406786b2091a030c359016101262d385f9240648b40bb81510541010ea9e8295066100a6024820080170d645f5400386b202c4363800b069a051400c873f044a032c037802906e2133c24b9419008603d400181050e4e39a40a7819b052e080407680498722062a001c663233e247448f9179110e562400193828087198c17281970ce6197c446819111fe0c748cf8104805301bc1128663069a1cfc10c8771063a0c8c0c8983f02f1002e1a680190e7e002c01480430ee21de43918061053a012413484512832032c05480f5014203c4099817880930d3400580430ee21cfc03082ab0fba0a7402482790ef2249c32d829d00fe046c06580a901ea01bc13086d500e60644033832901a605e408b89fe80e71a240b64061aa420c7419180cb00de065c0c8815d02f1010e005834d0d8e0b1c1584029801600642d880290bf24b7474186c704d2053c21440298b62002c1a68019005249d43b8877902fa1c9c3918531054a05941348fbd008500a6005834d0052394c026811901ba010e163829c805316c4304800b069a006401486c704ce09a43b8877928fa05f421487270e4603142a687c528321f6c07687830086036c0f394f730521874b50404386b20bc4996402980160d34014804305621dc40be829d017e1cfc05480f50196034c6df81788087002c00c82cf2a42114435d804280534fe40cf85b100160d340a2801900520b3c166952100861aec35882270a9a018429b80c503ce05bc18f88b500e5018673281390189010e1a6877102fa0c8c057402985560ac43ed400b80320dc4267849705be00a40c180432cb2002a021c0870085002e011808700320dc401485b1010a1f6cb998647092e4b6c1a6947d099e0b7c0b2818327f2067c3049643001600342518597093601843ae853706620cbc10e84fe80c30d64304834d028a4e1c3bb81cd00e6018411e408586b200641b884cf092e0b7c0148087004616c40b2818327f2067c17a86c70ece0fdcc628084830716c4c6887e30fbe03b43b380792741059693a80630309021e1ac80290b620b7c24b801906e20d342fc922d24064b74a758e832dd61d7470f9419267e021c0b283310436)))) (q (q (ReplayFast.packedGroup 6 0x1142021c1d300cd006612b8251008600620b7c51d02dd05a6025829881ab03540b482ee83030d343bc417d8cf6045a032c07f00ca01ca05bc0b72b0505460c481ab03c5017602e815082f705a40eb83971c8504960928773094105e61f084d082ef037c12341758e7e01a205cc0b92b0505ce05d9272824f4fe4093848e82e30d1c174416d825a04820b1c34d0941038602480e101f608720b0c18500e5057e0c28504821f043c23e415d821e21a2034c10f00d1047e087811e813f043c04f415b821e14fa0acc10f2835030e08780c280cf043c0334155821e082a070c15b01c105460ac80e0829f07dc070409b8136038204cc09901c105361a580e0826704cc070413b827603820a3c14701c1050e0a880e0825f04bc07041418a6e038209bc13701c104fe0a680e08273050c07040ff81fe038207dc0fb01c104d611880e082630d4407040f781ee038207ec0fd01c1035e06b80e081b30364070412d827e0382091c13501c100f6328803c802f0c140e440098012005a055c2d10155047e2528540823b1294243411b894a123208cc4a5091101ce26d8072822f134c0394113898601ca088c4c500e504362638072821312ec0394105897201ca07cc4b700e503a63648072819b1b14039409b813601ca063c4c100e5022e04580728127024c03940b18b5201ca03fc49d00e500c62da807280430b5c10040178062025c00b91f10161005e8f8802102720d3400386110062025c0e585ab058e01fc08c85a3305e52bc08d842d0f660aec27b9289073e005a03fc0210272184403f819302e20fb418184a9018501fe001813880630084018807f023d008600380f9004203342fe93d9256e1eac02798a724ee080400381c5018e08ac0b98240819b025c07c80210163001c9ab820080431fec22287c710625d6c3878021019a07b430885f1000e070c0cc819f03fe1864058890710e6254c102818102ea03a2066c00703990086222828f019a00c42d5873f031a083422287fb058e13c4010827104464a24149911081f3184407540f5a4164e94296820a81e31b2c03940eb800e0b8c05140e380e614cc07040df8a6201ca047c30b0211018e0888063022e047478a40639d6e044c7654015802a02a201dc03b009305540704013808a004c372867f256e123a009c0132a46091426f84cd1c0a15942d681d701e9004e02280630026038c075848f09120ea433f84c90336012404797d501be38ec0a2408f859a0502024c04900320884a4d8223011e019c06a8144811f023c2fd8621033a082a075c0610026018c02280eb0bfa004c022809b2712629a075c3470441038e02282db00261fd424f40df81360a9c1104013808a1334702929d2a32037c04187b90b52004a06fd29d0976131402284cd2a323814a9187ab01be16a494480190046133426f821b013603c40f8849281bf16a426684df01e9018ea9180450d060e749fc917f0b52038c26f80df01d6018c07ac7ab026103c630485d90bb61774305955702bd03ae12880eb04ca11440b040df81c60b7c17a82eb09be45fc9fc85a9008a1a0ca8c952301361e7406f812281c745fc02286832a324fe4a9187ab0b52092c3f980df00c604c206fc03f0261031618d81e68183135c03980c1018a0a9477740c5895a12cc77640c189ae030403940bb842602ea060d09f1de212bc84d40bb842a085c11f40a18a3206fc00381fe812f3014003816c812b0c5c0e0407b8a4a01ca03cc23701c10036167800c80731b1c1a698cf058e13bc1328039099e565c21540779e623c34ab88f2a80e305a403891d10fc100a6014822480e316ac04a40478b6e01ca01ec64d099e10a201cc271092e086200bc003002e003410c849700ee037c05085b10296119a00bc00d051a086400b8039092e000c1be804700e6096401e825301ea064411282f304ba04b40bc403d802e00e40068219092e011c146825900e600f4046813f0175011e00186c51cee16d402380f10093026c030404787ae0b0a01ec2190d6219c4001800d085500e614681430432005c29a82590ece01cc0a381bc802f003410c828d002e00e40a381430a6660ec0248073284206f201cc4a1001a0a3410c983b007204fc04b403984320034c1d8017051a08649018e0b0119005e14680d7002e12d400040178432003414687030cf660ec01c8143002e14a40de8072802f0a34006821930761c0c33d963f002e00e40a181330e7a3d847f9902b1dbe40941b490168073025c250401784320034c1d84a1002e0b1439d805e802f0a340a18000801b00340bd8651051a005c030964d0819005e00682190ca20a3400b800f0a9e133c25083fd0072463c304860b03863a540a38e1c80730864007828d099e011c006817b0d9e18f40388147028604cc03c803901f200f201cc539094a3d847f98fd91fce3b7c7c88039118501e608784ed1ec240ac7f385f71dbd01c600682190dbe05ec9cf8219099e128436780710bf20a3410c8e0b007901c60e1807080bf070c80e404784321b74328828d008e017c00b816900d5017e0bd828d008e1944006826f0662086436f80c505020182006c2190dba058c006404387d60ee2006c28d02f6003419994f90d9e00f613080f5044a5394956400d851a3d6445e80e304321934322817b001a54f41988287008600f41bd81050416) (q (ReplayFast.packedGroup 6 0x13c1f780bd01ee017c386804880c701ec090405f83a6055202ec2cd004600fc8e192890bfa01240258267005205142b1800880930fbc05e80f70186560c079400f80c2011400793d4808f132c15686b90956089a022c01d00760cbc011812505ca00fc06e802300561ddc0098266807b1ddc069403b80760074030803d008e012c01f93d501b900f6011802b007e003402280490a9200f41d282c1051a02c408482cd08a211c2024c045004600ac247403b803a008c015803b28d600fc06e8e01008f008c01f854700ba0a3201dc01d00c200fc02480dd004600ac02f831f00ba00ec02583a501d2011a02fc0dd00560a34198804b01660e94ac180e9025e03fc250870d00bd0176172831f00750126011802b007e011401e828d063e0e94024809d02aa5f5a01ec045004600ac1d2953d013602dc198401d804600ac01f800d04a600f40368063063203941468549074a02c402e95b30212018404e809b02aa560c00e8451036a023a02ec03f004601b4031803d00c20c94011803f00da0c6400682830502008c01f80e5051a020406b920301860172040c02b04a6089c013837901c101b60258045051a0c6c01d4063804600fc00680610506018c163802b04a6089c19980b300da560c09781a901da0ddc06a814480c700fc06d40498136012201ec03d00c2110c011803f016a0204025804500c50206140803f0101018e146831b00c60122040c25301de02ec04040b582020b34199408184a611ac07d831b2b060a3201ec03d0506018201ec42d04a6008c015803f001a089c0308281058e06a415b837902d20a32015c67b0cea0492011c081004600f407180850055020633d8023007a038c06f81130222031c01f8061068e0c44a76800d08ea19ec30482670096382cac180b50bf21e62038c04f0326157c0a28071053d00f6163803d0046044c088803f010203340ad860b0e7201841a394ed04320a34072867b0196012c2a49519017103361a680cc81cb0864705828c819b1d7410c4081810a00fc01e802301f2044410c828d0cf6012c066932700c2560c89e815b29ee020406140cd807e033205cc3e3017103367aa828c819719ec0c340c587da0512047c1fb0b2d01a60e4828c807b008c08880ca804700fc0298023028e050c06d4023811e008c02980c3007a012c034815d069a042c0f3403d804600f4034408f80a6008c033803f008a07440ed92930056033433f98a904460c24022803f0046014c03381d103b6033433f92933152088c015810301860314047811e819b38ec1e08144811f0c1c04740c5808a00f6949834d005700fc0664023807e00ac01184a1010a004c06280cd0a8e086406c937b028e00f2062c03f010a19ec1d2804b01b5008e015803f004605041a680cc805700fc01584a10282039406684970ece0e94025804502ae031406e40e58056058a066c5470432012c05b403d81ba0c744c0402b80161cfc01f803d00560e9408e804b0bf2169c0a682a0805700fc33d8675029a151c10c802b0272014618e80dc807b025c19c9777007900fe3418051074a0394066803f028a032449380df01c61284005833902ca05e414d82e881cb0a5406640e187fa08ba004c00901c1034e16284a0819b00fc49380c9031204c40288683074a026c065800101d21de417a80e08197053c000406f819601ba064c03f124e1a0c02883a5013a03c41fa87dd0dca0d5a01fd3f90796014401f826505da0624064403fa7f217e401f82c88193110c0a6823d01f607d40d9825e80ab1f840828596800f001c02a40a7800e0b5204fc0071825002e003800a81270c8c01d4047808e128203dc51302dd019603381208013019c0794007800e0324004403da3e20082008c34704ca003417387a301ca101cacb4007807a0044003403da3e2008400493570079011e05380a8800f001c0db403da862025a012c2c70431004600881830011007e09a86210ba603f42828593043d00460048025049a007c21185f900221cfc304803d00c1007e8f8801f02ca069c003802500221cfc00480210702025c3f482cb0bca011c0ff80d322da465a023c07b08a90096008873f001218240fc80250b4e17e4023879909de0182023c7f50f725b7415e90fd032a0e9201ec1f907021e64277402583f2007c008873f001218241c084430596009427b85e106e601842aa84ef2d8a04548c8402588860aea00fc009045a004439f932f3026606c45a810b0626059c0878046802300242508025069a121400f80112b060b02012c4a1007a0094030403d801212842d8803d07d605640bb80df019a17e40328e71022e38140c040658012056406f81770ba203342d886090fa2019404f801102f900f625080090b62634404987c501d61b1ca0a83430f66041c01e822681d7024c2c885b102b20b2406f80cd0fba045c02286e5024d024e2d8933f0fc60564066408b8c42048428f824c801303ac8f88008808f06b4a1a804701165bec0f0818f2b060fbc0a9408b835a50d402380930116560c0778149004e08ec1c5815081d7001c0cb40098012166c2fa800701d653a4100400980360024211418d825a014a0c4c06700a5034e22182c701a607e415a83d900c20d1c2aa8265082e54f413b4183826a03ecb01417d80060d342d880df019a1de43bb86db0e4e0f5c3ed8e7102fa) (ReplayFast.packedGroup 6 0x59240a68208803b05340f740098002021c002802f005207541c88387011a07f40bd8202800b000438780088003001c0a68017012e00bc014800105ca012c32d867b000a003e0a58144800b0b943cb800f00260014139826d04660c8c02a81b88027108c87e85ab0ace00c4009400f8f2e0b9400f8005001e108c87e85ab0ace019402181d70039007e142808d04da05ec1c3820e800300a4146801f001600640168029000206340464001804e04e4000403182f6075c03382ee805b008c33d80b30079009e0058097005e16c43cb86ed002e009c87e85f90046187a013d1f104fe253404f401f851a00a4005801f005a009c018808d003205b2018c019028e04e401481bc804f00b414681450016006406b80d9005200d40a381390266038c0188047053a01b42c9802702925bec176401f851a002c0148097002e00b42868019006a004401c801b052243f421180c523e216c40b28021003e016c05140358032063405f4029807600d401480b5001900d601d86e100c20a8c154828c805f005c0c5402d8cf6003404940178296021400b8679012600b4906800c805b005c3eb8679016600f4011802b2e66017466e802d2ade0002016c05d002e1f5c33c80b3005a00acb9992db0aba017c026804507ea4f02016c0411c9d005e3eb8003800602a2009c0c700c5001e00c800a800b004c331802d000a015405782e5001e08a40ec802304d60924442916b2ae20c7413d4005805a02bc01b8017026e04fc7af8037002e04dc009866305ca06c401a8007000a0c740f481c6802f00dc011802d002602bc172801700a200bc02784b10e3622148b5831d1d223db2027c037002e068a017c2e5005a02bc00980370046005c0288663063a00bc7568ec5006a001c00281e8805f198c38d802f11162134027807d00b23c3a028c6a51d9a3df47c08f19035e029a00bc2e505be0b643528016806f00dc16c86a500e200f201bc00f00de090a009c6e100a2004c01680af05ca0b7c007805720be3cbc82c831d205e01cc01b8f6680e7003c02b805100df048c090405780a200b405782df027e3f5c028813f0dc2004c16f8fd3063a014409f802d05ca0b7c02b8fcb006e3c8202bc2df00a204fc09b8f5680a300b405782df05b2015c037802300a20292037c02d015e0b7c007806e80af00b405782df001e015c037c07120bd015e01680af05ca0b7c352802300ae01bc18e80731d863b8c7588ee1006f00dc31880ce80e71a9475c80731e1a3d8c13a8f6480e74f84423884922d6214c067807680df02bc82d8ee51ed23ccc01b93e12cfe033a02bc2df05b204ec06e83291fad00b616f82d903be0b9401682d9001e3cf402b8eb3027e3c8a02bc2d9005a0b940078f3d00463cec25895d500ae3c4409d8f22805b0b64352802d00de0304038800880df00b433182d90d4a008c03740178276018400b82b280df06ec0f58255035e001a016c663005a01560568006805b0b6400781a1026e0772007c08f00aa01bc16c86e1001e004c12a400f80de0b9416f82d9011e021c286800f00e23cfc81c8ef3014e0014016407185b201fa028c6a500a101be04580a880ab003c256850d0d4a11ec05f809b00c1004e009867b0125013e49e80068033018400c80a102e10066030805300ce16e4038805300ce030c0d6860f014201541fa801903ca013c039805300ce030c0d68075028a099430780550036168403d80a10d4a02ec376834700de09e42a3407580a6019c06181ad0c1e015400d85a107b602e2039c3470181006600d805300ce030c0d6860f00aa02dc4888861118e01ec0508075011207440488129025600640b94071818e014c0618067035a183c02a406f84ca38b4ac18546809f0fd402780c927aa01c408c405587ea16e4078809d27fa018c03980bf0b22161c372805480c7018c01181850555000e0378002818f05d4001406980d2000a031c0630005005600a800280bf017c001405d80ba000a025c04b000502f60e18002809301240014047808e000a020c041000502ee09e800281730edc00140018002000a022c045000500ee01d8002816f299c001402b8056000a05ad46f000500a60148002816755cc00140af8e92000a050c339000502563a78002812746cc001408f8ea6000a045c74d0005021e3a3800280f7148400140398a22000a008c51b0005003e0018039014200440aa88330006148400d850d004200440b2800b06724e9400740118006147c290801b001602840c280830a1a47c49d2809701020514062806109de08e4078801125be01ea01cc0030a1a148428f80a10016006c19c808b0ba602bc04a815e8007018400183eb00710206ba1802080ff0b94049407b849a045a036c07f053901a639f959a80c71cfc0ad405f8e7e0a2a02ec73f049d00e601c84a080971cfc133400380061282024c73f010d011e39f816680031cfc00040458e7e464201dc73f307500ae39f963080531cfcb19401d80d20372007c0d1012d00260428023005600ec6dc801d00c2011401f800d008e0abc00487d7001e013c01f83eb00520512007c11b01e1002600e8061007e0034011802b007636e40228047055e1f5c00e8061007e0034011802b00760cbc6dc8335008a011c15782cd001e01248e1805d021a16b402f804b0011017e1f780bd034a087403180f68093))) (q (ReplayFast.packedGroup 3 0x53400240098022006a002c0230029000e0058003000200640a680248007000c13480608007000c2a88005075600ccb2c40058002005c030829b01521cd404a81ce8007005c001917b0845000e00096590536000a000c02f012e0014004800100921b7c36e803f05be19f4128802b002e003c02683ab2cb20fd46db964900d5003e87e80b30ace160405880c700d203fc2854005800a0182004c0010cfa02cc1758029007900060008029005e00ac030826d07d6051414283872c92083a002c42307d61e5c0a24001801e025c0178797000202bc014802b002e00140048013003a05340ef401d8f2e004c1c88387003a) (q (ReplayFast.packedGroup 2 0x5fc0b540078002039c04b40058002025c03c920a8007028c0008097000624bc8f78020800718448f880190146059401081c50a1a002405e85b900c2026407881608003002c00c814d1002000402991f101020514030855509de0994096800d00760ae2000c0850002000c03082a30049000e00380010006) (ReplayFast.packedGroup 1 0x2c00080970702028c0018001012e0064041801b000a05940038021286202ac07a93a5028a108c14880e30a8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36556 : (runProg 6 (evenMask 217) (s36556,get4 s36556 0) p36556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h22 h27 h30 h38 h64 h78 h87 h91 h93 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3158,(R Z7357 u16 16),(R u1 Z3 1)⟩,⟨(R Z693 u16 16),(R Z4320 u22 22),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1497 93),(R (R (R Z5167 u38 38) u78 78) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6236 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3465,Z7625,(R Z166 u20 20)⟩,⟨(R u87 Z968 87),Z4706,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1756 u38 38),Z5305,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2557 113),(R Z6590 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3737,Z7837,(R u87 Z340 87)⟩,⟨Z1146,Z4837,Z1146,Z1146⟩,⟨Z2041,(R Z5499 u22 22),Z2041,Z2041⟩,⟨Z2778,Z6864,Z2778,Z2778⟩⟩,⟨⟨Z476,Z4036,Z476,Z476⟩,⟨Z1310,Z4989,Z1310,Z1310⟩,⟨(R u107 Z2228 107),(R (R Z5818 u38 38) u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2921 113),Z7164,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3211,(R Z7389 u16 16),(R u65 Z30 65)⟩,⟨Z773,Z4448,Z773,Z773⟩,⟨(R u93 Z1554 93),(R Z5195 u20 20),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨Z2483,Z6306,Z2483,Z2483⟩⟩,⟨⟨Z189,Z3524,Z7674,Z189⟩,⟨Z1029,(R (R Z4743 u38 38) u102 102),Z1029,Z1029⟩,⟨(R u107 Z1828 107),(R Z5377 u20 20),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),Z6690,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z369,Z3795,Z369,Z369⟩,⟨(R u87 Z1189 87),Z4887,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2069,Z5621,Z2069,Z2069⟩,⟨Z2816,(R Z6917 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z511 u78 78),Z4116,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1342,Z5040,Z1342,Z1342⟩,⟨(R u43 Z2247 43),Z5864,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2975 124),(R Z7229 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3327,Z7438,(R u65 Z63 65)⟩,⟨(R Z826 u78 78),Z4563,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1608,(R Z5220 u22 22),Z1608,Z1608⟩,⟨(R u113 Z2509 113),Z6432,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,(R Z7703 u30 30),(R u65 Z239 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4768 u20 20),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1874,(R Z5410 u20 20),Z1874,Z1874⟩,⟨(R u124 Z2668 124),(R Z6732 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z391,Z3842,Z391,Z391⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z4920 u78 78),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2100,(R (R Z5753 u38 38) u102 102),Z2100,Z2100⟩,⟨Z2841,(R (R Z6981 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z588 u16 16),(R Z4168 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1359,(R Z5071 u78 78),Z1359,Z1359⟩,⟨(R u45 Z2301 45),(R (R Z6026 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3016 43),Z7267,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3399,(R (R Z7478 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R Z907 u20 20),(R (R Z4632 u38 38) u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1668,Z5275,Z1668,Z1668⟩,⟨(R u49 Z2525 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3680,(R Z7777 u30 30),(R (R Z297 u78 78) u102 102)⟩,⟨Z1129,(R Z4798 u20 20),Z1129,Z1129⟩,⟨(R u45 Z1904 45),(R Z5477 u22 22),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2714 113),Z6779,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3885,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1241,(R Z4948 u20 20),Z1241,Z1241⟩,⟨Z2202,Z5774,Z2202,Z2202⟩,⟨Z2872,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z613,(R (R Z4224 u38 38) u102 102),Z613,Z613⟩,⟨Z1425,(R (R Z5098 u22 22) u78 78),Z1425,Z1425⟩,⟨(R u109 Z2323 109),Z6152,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3102 124),(R Z7325 u16 16),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3181 u30 30) u64 64),(R (R Z7365 u16 16) u30 30),(R u1 Z18 1)⟩,⟨Z724,(R Z4346 u22 22),Z724,Z724⟩,⟨(R u93 Z1504 93),(R Z5173 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6250 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z175,Z3491,(R (R Z7642 u64 64) u128 128),Z175⟩,⟨Z1016,Z4715,Z1016,Z1016⟩,⟨(R Z1779 u102 102),Z5312,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2579 49),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3760,Z7843,(R u87 Z345 87)⟩,⟨(R u87 Z1177 87),Z4863,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2047,(R Z5505 u22 22),Z2047,Z2047⟩,⟨(R Z2784 u102 102),(R (R Z6883 u64 64) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z488,Z4048,Z488,Z488⟩,⟨Z1317,Z5015,Z1317,Z1317⟩,⟨(R u107 Z2233 107),(R (R Z5824 u38 38) u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),(R Z7177 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z35,(R Z3236 u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),Z35⟩,⟨Z808,Z4452,Z808,Z808⟩,⟨Z1563,(R Z5201 u20 20),Z1563,Z1563⟩,⟨(R u49 Z2490 49),Z6338,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z193,Z3547,Z7679,Z193⟩,⟨Z1033,Z4749,Z1033,Z1033⟩,⟨Z1840,(R (R (R Z5382 u20 20) u38 38) u102 102),Z1840,Z1840⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6706 u64 64) u128 128),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z3811,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1193 87),Z4900,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2082,(R (R Z5627 u38 38) u102 102),Z2082,Z2082⟩,⟨Z2821,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4126 u20 20) u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1346,Z5050,Z1346,Z1346⟩,⟨(R u107 Z2270 107),Z5956,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z2983 124),(R Z7239 u30 30),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,Z7447,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4574,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1618 87),(R (R Z5239 u38 38) u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2513 113),Z6468,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z258,Z3620,(R (R Z7731 u64 64) u128 128),Z258⟩,⟨(R u87 Z1071 87),Z4775,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1878,(R Z5417 u20 20),Z1878,Z1878⟩,⟨Z2673,(R Z6739 u30 30),Z2673,Z2673⟩⟩,⟨⟨Z395,Z3866,Z395,Z395⟩,⟨(R u87 Z1229 87),Z4927,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5757,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R Z7003 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z593,(R Z4176 u78 78),Z593,Z593⟩,⟨(R u27 Z1366 27),(R (R Z5079 u20 20) u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u45 Z2310 45),Z6056,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7292 u64 64) u128 128),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3433,Z7506,(R u65 Z118 65)⟩,⟨Z922,(R (R Z4646 u38 38) u102 102),Z922,Z922⟩,⟨(R Z1675 u128 128),Z5284,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2529 49),Z6542,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z309,Z3690,(R Z7788 u30 30),Z309⟩,⟨Z1133,(R Z4806 u22 22),Z1133,Z1133⟩,⟨(R u109 Z1936 109),(R (R (R Z5482 u22 22) u38 38) u102 102),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2726 113),(R Z6820 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3976,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1246,(R (R (R Z4958 u22 22) u38 38) u102 102),Z1246,Z1246⟩,⟨Z2206,Z5781,Z2206,Z2206⟩,⟨Z2879,Z7079,Z2879,Z2879⟩⟩,⟨⟨Z617,Z4238,Z617,Z617⟩,⟨Z1453,(R Z5126 u78 78),Z1453,Z1453⟩,⟨(R u109 Z2327 109),Z6174,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3108 45),(R (R Z7334 u16 16) u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3202,(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z749 u16 16),(R Z4351 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1516 93),(R Z5179 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨Z2435,(R Z6264 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z181,Z3500,(R Z7654 u30 30),Z181⟩,⟨Z1021,Z4730,Z1021,Z1021⟩,⟨Z1784,(R Z5345 u20 20),Z1784,Z1784⟩,⟨(R u49 Z2591 49),Z6648,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z354,Z3764,Z354,Z354⟩,⟨(R u87 Z1181 87),(R (R Z4868 u38 38) u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2055,Z5610,Z2055,Z2055⟩,⟨Z2789,Z6889,Z2789,Z2789⟩⟩,⟨⟨Z500,(R Z4060 u20 20),Z500,Z500⟩,⟨Z1327,Z5020,Z1327,Z1327⟩,⟨(R u107 Z2238 107),(R (R Z5830 u38 38) u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2953,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3261 u128 128),Z7417,(R u1 Z39 1)⟩,⟨Z812,Z4463,Z812,Z812⟩,⟨(R u27 Z1579 27),(R Z5207 u20 20),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2496 49),Z6358,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3555,(R (R Z7686 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1037,(R (R Z4753 u22 22) u78 78),Z1037,Z1037⟩,⟨Z1853,(R (R (R Z5393 u20 20) u38 38) u102 102),Z1853,Z1853⟩,⟨(R u124 Z2659 124),Z6716,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z382,Z3818,Z382,Z382⟩,⟨(R u87 Z1197 87),(R (R Z4906 u22 22) u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2092,Z5633,Z2092,Z2092⟩,⟨(R u87 Z2828 87),Z6941,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4150 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1350,(R (R Z5057 u20 20) u78 78),Z1350,Z1350⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5980,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z2987 124),(R Z7248 u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3372,(R Z7456 u30 30),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4586,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5245,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2517 113),Z6494,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3637,(R (R Z7747 u64 64) u128 128),(R (R Z271 u22 22) u38 38)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4780,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1882,(R Z5438 u22 22),Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R Z6748 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z399,Z3875,Z399,Z399⟩,⟨(R u87 Z1233 87),Z4933,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2155,(R (R Z5763 u38 38) u102 102),Z2155,Z2155⟩,⟨Z2856,Z7016,Z2856,Z2856⟩⟩,⟨⟨Z602,(R Z4188 u78 78),Z602,Z602⟩,⟨(R u27 Z1383 27),(R (R Z5086 u20 20) u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u109 Z2314 109),Z6102,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3082 124),(R Z7297 u16 16),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,(R (R Z7577 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z927,Z4680,Z927,Z927⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5290 u38 38) u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,Z3713,(R (R (R Z7795 u30 30) u64 64) u128 128),Z328⟩,⟨Z1138,(R Z4812 u22 22),Z1138,Z1138⟩,⟨Z2017,(R (R (R Z5487 u22 22) u38 38) u102 102),Z2017,Z2017⟩,⟨Z2745,Z6824,Z2745,Z2745⟩⟩,⟨⟨Z460,(R Z3988 u20 20),Z460,Z460⟩,⟨(R Z1279 u29 29),(R Z4962 u22 22),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2217 43),Z5788,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2888 u128 128),Z7110,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4250,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u124 Z1457 124),(R Z5152 u78 78),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2333 45),(R Z6198 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3137 109),(R Z7340 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3207 u128 128),(R Z7383 u16 16),(R u65 Z26 65)⟩,⟨Z755,Z4430,Z755,Z755⟩,⟨(R u93 Z1547 93),(R Z5186 u78 78),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6284 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z185,Z3517,Z7667,Z185⟩,⟨Z1025,(R Z4735 u20 20),Z1025,Z1025⟩,⟨(R u107 Z1815 107),(R Z5351 u20 20),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z6678,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z360,Z3773,Z360,Z360⟩,⟨(R u87 Z1185 87),(R (R Z4878 u38 38) u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2059,Z5615,Z2059,Z2059⟩,⟨Z2804,Z6898,Z2804,Z2804⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4092 u38 38) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1337,(R (R Z5031 u38 38) u102 102),Z1337,Z1337⟩,⟨Z2242,(R (R Z5837 u38 38) u102 102),Z2242,Z2242⟩,⟨(R Z2968 u60 60),Z7195,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,Z7431,(R u1 Z43 1)⟩,⟨Z822,(R (R Z4558 u38 38) u102 102),Z822,Z822⟩,⟨(R u93 Z1601 93),(R Z5215 u22 22),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2505 49),Z6386,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3575,Z7695,(R u65 Z227 65)⟩,⟨Z1041,(R Z4761 u78 78),Z1041,Z1041⟩,⟨Z1866,(R Z5399 u20 20),Z1866,Z1866⟩,⟨(R u124 Z2663 124),Z6724,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z387,Z3826,Z387,Z387⟩,⟨Z1221,(R Z4915 u78 78),Z1221,Z1221⟩,⟨(R Z2096 u102 102),Z5646,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u87 Z2832 87),Z6974,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z579,(R (R (R Z4159 u38 38) u78 78) u102 102),Z579,Z579⟩,⟨Z1354,(R (R (R Z5065 u38 38) u78 78) u102 102),Z1354,Z1354⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5994 u30 30),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2991,(R Z7259 u30 30),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3380,Z7468,(R u1 Z91 1)⟩,⟨Z883,Z4616,Z883,Z883⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5270,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),Z6514,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z3649,(R (R Z7762 u64 64) u128 128),Z285⟩,⟨Z1125,(R Z4789 u20 20),Z1125,Z1125⟩,⟨Z1887,(R (R (R Z5465 u22 22) u38 38) u102 102),Z1887,Z1887⟩,⟨(R u49 Z2694 49),(R Z6769 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z404,Z3881,Z404,Z404⟩,⟨(R u87 Z1237 87),(R Z4942 u20 20),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2198,Z5768,Z2198,Z2198⟩,⟨(R Z2866 u64 64),(R Z7056 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z606,Z4202,Z606,Z606⟩,⟨Z1413,(R (R (R (R Z5094 u22 22) u38 38) u78 78) u102 102),Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6130,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3098 124),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z159,Z3460,(R (R (R Z7604 u30 30) u64 64) u128 128),Z159⟩,⟨Z933,Z4695,Z933,Z933⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5297,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6574 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z333,Z3719,(R (R Z7816 u64 64) u128 128),Z333⟩,⟨Z1142,Z4831,Z1142,Z1142⟩,⟨Z2022,(R Z5494 u22 22),Z2022,Z2022⟩,⟨Z2769,(R Z6849 u30 30),Z2769,Z2769⟩⟩,⟨⟨Z471,Z4010,Z471,Z471⟩,⟨(R u93 Z1299 93),Z4982,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2224 43),(R (R Z5792 u38 38) u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2892 u128 128),(R Z7140 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4284 u20 20) u38 38) u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6222,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3145 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3163,(R (R (R Z7361 u16 16) u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4333 u22 22),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u93 Z1498 93),(R (R (R Z5168 u38 38) u78 78) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6240 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3467,(R (R Z7631 u64 64) u128 128),(R Z167 u20 20)⟩,⟨(R u87 Z969 87),Z4708,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1771,Z5306,Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R Z6594 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z3756,(R (R Z7839 u64 64) u128 128),Z341⟩,⟨Z1147,Z4859,Z1147,Z1147⟩,⟨Z2043,(R Z5501 u22 22),Z2043,Z2043⟩,⟨(R Z2781 u102 102),Z6871,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,⟨Z1311,Z4990,Z1311,Z1311⟩,⟨(R u107 Z2229 107),(R (R Z5819 u38 38) u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2924 113),(R Z7173 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3232 u64 64),(R Z7390 u16 16),(R u65 Z31 65)⟩,⟨Z774,Z4449,Z774,Z774⟩,⟨Z1556,(R Z5198 u20 20),Z1556,Z1556⟩,⟨(R Z2484 u128 128),Z6310,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z190,Z3525,Z7675,Z190⟩,⟨Z1030,Z4744,Z1030,Z1030⟩,⟨Z1833,(R Z5378 u20 20),Z1833,Z1833⟩,⟨Z2626,Z6694,Z2626,Z2626⟩⟩,⟨⟨Z372,Z3799,Z372,Z372⟩,⟨(R u87 Z1190 87),Z4894,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2075 u38 38),Z5623,(R Z2075 u38 38),(R Z2075 u38 38)⟩,⟨(R u87 Z2817 87),(R Z6920 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,⟨Z1343,Z5042,Z1343,Z1343⟩,⟨(R u43 Z2249 43),Z5865,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z2976 124),Z7232,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3328,Z7442,(R u65 Z64 65)⟩,⟨(R Z827 u78 78),Z4566,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z5221 u22 22),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u113 Z2510 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z3616,(R (R (R Z7704 u30 30) u64 64) u128 128),Z244⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z4769 u22 22),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1875,(R Z5411 u20 20),Z1875,Z1875⟩,⟨(R u124 Z2669 124),Z6733,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z392,Z3847,Z392,Z392⟩,⟨(R (R Z1226 u20 20) u23 23),(R Z4921 u20 20),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨(R Z2101 u102 102),Z5754,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2843,(R (R Z6991 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z590 u16 16),(R Z4170 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1361 27),(R Z5072 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u45 Z2307 45),(R (R Z6028 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7271 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3403,(R (R Z7482 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R Z908 u22 22),(R (R Z4634 u38 38) u102 102),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1672,Z5276,Z1672,Z1672⟩,⟨(R u49 Z2526 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3683,(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z298 u78 78) u102 102)⟩,⟨Z1130,(R Z4800 u22 22),Z1130,Z1130⟩,⟨(R u45 Z1905 45),(R Z5479 u22 22),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2718 113),Z6786,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z429,Z3886,Z429,Z429⟩,⟨Z1242,(R Z4950 u20 20),Z1242,Z1242⟩,⟨Z2203,Z5775,Z2203,Z2203⟩,⟨Z2873,Z7068,Z2873,Z2873⟩⟩,⟨⟨Z614,Z4234,Z614,Z614⟩,⟨Z1450,(R (R Z5101 u22 22) u78 78),Z1450,Z1450⟩,⟨(R u109 Z2324 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7326 u16 16),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3182 u30 30) u64 64),(R (R Z7367 u16 16) u30 30),(R u65 Z19 65)⟩,⟨(R Z746 u16 16),(R Z4348 u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1513 93),(R Z5176 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6252 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z176,Z3495,Z7646,Z176⟩,⟨Z1017,Z4716,Z1017,Z1017⟩,⟨(R Z1780 u102 102),(R (R (R (R Z5319 u20 20) u22 22) u38 38) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2587 49),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3761,(R (R Z7845 u64 64) u128 128),(R u87 Z346 87)⟩,⟨(R u87 Z1178 87),Z4864,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2048,(R Z5508 u22 22),Z2048,Z2048⟩,⟨(R Z2785 u102 102),(R Z6885 u16 16),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z489,(R Z4050 u78 78),Z489,Z489⟩,⟨Z1321,Z5016,Z1321,Z1321⟩,⟨(R u107 Z2234 107),(R (R Z5826 u38 38) u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,(R Z7178 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3237,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z809,Z4456,Z809,Z809⟩,⟨(R Z1571 u78 78),(R Z5203 u20 20),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2491 49),Z6342,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z194,Z3550,(R (R Z7681 u64 64) u128 128),Z194⟩,⟨Z1034,Z4750,Z1034,Z1034⟩,⟨Z1841,(R (R (R Z5390 u20 20) u38 38) u102 102),Z1841,Z1841⟩,⟨(R Z2651 u20 20),(R (R Z6708 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z379 u16 16),Z3813,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1194 87),Z4903,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2083,(R (R Z5628 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u87 Z2822 87),Z6932,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4130 u22 22) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1347,Z5052,Z1347,Z1347⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5962,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2984 124),Z7242,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,Z7451,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4575,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,Z5240,Z1625,Z1625⟩,⟨(R u113 Z2514 113),Z6476,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3632,(R (R Z7732 u64 64) u128 128),(R Z268 u22 22)⟩,⟨(R u87 Z1072 87),(R (R Z4776 u38 38) u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1879,(R (R (R Z5435 u22 22) u38 38) u102 102),Z1879,Z1879⟩,⟨(R u124 Z2674 124),Z6740,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z396,Z3868,Z396,Z396⟩,⟨(R u87 Z1230 87),Z4928,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5760,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R Z7004 u30 30),Z2850,Z2850⟩⟩,⟨⟨Z594,(R Z4182 u78 78),Z594,Z594⟩,⟨(R u27 Z1367 27),(R (R (R (R Z5080 u20 20) u38 38) u78 78) u102 102),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u45 Z2311 45),Z6076,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3037 107),(R Z7293 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3434,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z923,(R (R Z4648 u38 38) u102 102),Z923,Z923⟩,⟨(R Z1676 u128 128),(R (R Z5286 u38 38) u102 102),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2530 49),Z6554,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z318,Z3707,(R Z7789 u30 30),Z318⟩,⟨Z1134,(R Z4807 u22 22),Z1134,Z1134⟩,⟨(R Z1939 u102 102),(R (R (R Z5483 u22 22) u38 38) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2731,Z6821,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),(R Z3978 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1247,(R Z4959 u22 22),Z1247,Z1247⟩,⟨(R u43 Z2212 43),Z5782,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2882,(R Z7086 u30 30),Z2882,Z2882⟩⟩,⟨⟨Z618,Z4240,Z618,Z618⟩,⟨(R u124 Z1454 124),(R (R (R Z5149 u38 38) u78 78) u102 102),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2328 109),Z6178,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3117 45),(R Z7337 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3203,(R Z7377 u16 16),(R u65 Z23 65)⟩,⟨Z751,(R Z4352 u22 22),Z751,Z751⟩,⟨(R u93 Z1517 93),(R Z5182 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R Z2456 u64 64),(R Z6270 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z182,Z3501,(R Z7655 u30 30),Z182⟩,⟨Z1022,Z4732,Z1022,Z1022⟩,⟨(R u43 Z1789 43),(R Z5347 u20 20),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),(R (R Z6670 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z356,Z3765,Z356,Z356⟩,⟨(R u87 Z1182 87),Z4872,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2056,Z5611,Z2056,Z2056⟩,⟨Z2792,(R Z6892 u30 30),Z2792,Z2792⟩⟩,⟨⟨Z501,(R Z4064 u22 22),Z501,Z501⟩,⟨Z1334,Z5027,Z1334,Z1334⟩,⟨(R u107 Z2239 107),(R (R Z5831 u38 38) u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2963,Z7191,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3262 u128 128),(R (R Z7422 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z813,Z4466,Z813,Z813⟩,⟨Z1582,(R Z5209 u22 22),Z1582,Z1582⟩,⟨(R u49 Z2497 49),Z6362,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3557,(R (R Z7687 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1038,(R Z4758 u78 78),Z1038,Z1038⟩,⟨Z1856,(R (R (R Z5395 u20 20) u38 38) u102 102),Z1856,Z1856⟩,⟨Z2660,Z6719,Z2660,Z2660⟩⟩,⟨⟨Z383,Z3821,Z383,Z383⟩,⟨(R u87 Z1198 87),(R Z4908 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2093,Z5636,Z2093,Z2093⟩,⟨(R u87 Z2829 87),Z6943,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4154 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1351,(R (R Z5058 u22 22) u78 78),Z1351,Z1351⟩,⟨(R u107 Z2275 107),Z5984,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z2988 124),Z7251,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨Z87,Z3373,(R Z7459 u30 30),Z87⟩,⟨(R u113 (R u65 Z872 65) 113),Z4588,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5246,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6498 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3639,(R (R Z7753 u64 64) u128 128),(R (R Z272 u22 22) u38 38)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4782,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1884,(R Z5439 u22 22),Z1884,Z1884⟩,⟨(R u49 Z2687 49),(R Z6755 u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z400,Z3876,Z400,Z400⟩,⟨(R u87 Z1234 87),Z4935,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2175,(R (R Z5764 u38 38) u102 102),Z2175,Z2175⟩,⟨Z2859,(R (R Z7026 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z603,(R Z4190 u20 20),Z603,Z603⟩,⟨(R u27 Z1384 27),(R (R Z5087 u20 20) u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u109 Z2315 109),(R Z6108 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3087 124),(R Z7300 u16 16),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3452,(R (R Z7587 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z930,Z4692,Z930,Z930⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5291 u38 38) u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3715,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u87 Z329 87)⟩,⟨Z1139,Z4828,Z1139,Z1139⟩,⟨Z2018,(R Z5488 u22 22),Z2018,Z2018⟩,⟨(R (R Z2757 u22 22) u38 38),Z6826,(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩⟩,⟨⟨Z463,(R Z3990 u22 22),Z463,Z463⟩,⟨(R u93 Z1286 93),(R Z4964 u22 22),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2221 43),(R (R Z5789 u38 38) u102 102),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2889,Z7112,Z2889,Z2889⟩⟩,⟨⟨(R u45 Z633 45),Z4252,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u124 Z1458 124),(R Z5153 u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2335 45),Z6202,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3139 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3208 u128 128),(R Z7386 u16 16),(R u65 Z27 65)⟩,⟨Z758,Z4432,Z758,Z758⟩,⟨(R u93 Z1549 93),(R Z5188 u78 78),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6288 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z186,Z3519,Z7668,Z186⟩,⟨Z1026,(R Z4736 u22 22),Z1026,Z1026⟩,⟨(R u107 Z1818 107),(R Z5373 u20 20),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),Z6682,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z363,Z3774,Z363,Z363⟩,⟨(R u87 Z1186 87),(R (R Z4879 u38 38) u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2066,Z5616,Z2066,Z2066⟩,⟨(R Z2809 u23 23),(R (R Z6900 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z508 u78 78),Z4102,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1338,(R (R Z5032 u38 38) u102 102),Z1338,Z1338⟩,⟨(R u43 Z2243 43),Z5838,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2970 u60 60),Z7196,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3322,(R (R Z7433 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z823,(R (R Z4559 u38 38) u102 102),Z823,Z823⟩,⟨(R u93 Z1602 93),(R Z5216 u22 22),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2506 113),Z6394,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3578,(R (R Z7696 u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1042,(R Z4763 u78 78),Z1042,Z1042⟩,⟨Z1867,(R Z5401 u20 20),Z1867,Z1867⟩,⟨(R u124 Z2665 124),Z6726,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z388,Z3829,Z388,Z388⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R Z4916 u78 78),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨(R Z2097 u102 102),Z5648,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u87 Z2833 87),Z6975,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z585,(R (R (R Z4160 u38 38) u78 78) u102 102),Z585,Z585⟩,⟨Z1355,(R Z5066 u78 78),Z1355,Z1355⟩,⟨(R u45 Z2298 45),Z6012,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2997,(R Z7260 u30 30),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,Z7471,(R u1 Z92 1)⟩,⟨(R (R Z904 u20 20) u22 22),(R (R Z4624 u38 38) u102 102),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1654,Z5271,Z1654,Z1654⟩,⟨Z2522,Z6518,Z2522,Z2522⟩⟩,⟨⟨(R Z294 u78 78),Z3651,(R (R Z7768 u64 64) u128 128),(R Z294 u78 78)⟩,⟨Z1126,(R (R (R Z4791 u20 20) u38 38) u102 102),Z1126,Z1126⟩,⟨Z1888,(R (R (R Z5473 u22 22) u38 38) u102 102),Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z405,Z3882,Z405,Z405⟩,⟨Z1238,(R (R (R Z4944 u20 20) u38 38) u102 102),Z1238,Z1238⟩,⟨Z2199,Z5769,Z2199,Z2199⟩,⟨Z2867,(R (R Z7059 u16 16) u30 30),Z2867,Z2867⟩⟩,⟨⟨Z608,Z4204,Z608,Z608⟩,⟨(R u27 Z1414 27),(R (R Z5095 u22 22) u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2320 109),(R Z6134 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7311 u16 16) u30 30),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3462,Z7612,(R Z162 u20 20)⟩,⟨Z934,Z4696,Z934,Z934⟩,⟨Z1731,Z5298,Z1731,Z1731⟩,⟨(R u113 Z2554 113),(R Z6578 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3722,Z7833,(R u87 Z334 87)⟩,⟨Z1143,Z4833,Z1143,Z1143⟩,⟨Z2029,(R Z5495 u22 22),Z2029,Z2029⟩,⟨Z2771,(R Z6850 u30 30),Z2771,Z2771⟩⟩,⟨⟨Z472,(R (R Z4020 u38 38) u102 102),Z472,Z472⟩,⟨(R Z1304 u91 91),(R (R Z4983 u38 38) u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2225 43),(R (R Z5794 u38 38) u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2893,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4306 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5161 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z6226,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7353 u16 16) u30 30),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3179 u64 64),(R (R Z7362 u16 16) u30 30),(R u1 Z8 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (R Z4338 u22 22) u38 38) u102 102),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u93 Z1499 93),(R (R (R Z5170 u38 38) u78 78) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6244 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z172,Z3488,(R Z7634 u30 30),Z172⟩,⟨(R u87 Z981 87),Z4713,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1772,Z5308,Z1772,Z1772⟩,⟨Z2575,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u87 Z342 87),Z3758,(R (R Z7841 u64 64) u128 128),(R u87 Z342 87)⟩,⟨(R u87 Z1175 87),(R (R Z4860 u38 38) u102 102),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2044,(R Z5502 u22 22),Z2044,Z2044⟩,⟨Z2782,(R (R Z6873 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,⟨Z1315,(R (R Z5013 u38 38) u102 102),Z1315,Z1315⟩,⟨(R u107 Z2230 107),(R (R Z5822 u38 38) u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),(R Z7174 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3234 u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z775,Z4450,Z775,Z775⟩,⟨Z1558,(R Z5199 u20 20),Z1558,Z1558⟩,⟨(R Z2485 u128 128),(R Z6314 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z191,Z3545,(R (R Z7677 u64 64) u128 128),Z191⟩,⟨Z1031,Z4746,Z1031,Z1031⟩,⟨Z1837,(R Z5380 u20 20),Z1837,Z1837⟩,⟨Z2628,(R (R Z6698 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R Z374 u16 16),Z3800,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u87 Z1191 87),Z4896,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2080,(R (R Z5625 u38 38) u102 102),Z2080,Z2080⟩,⟨Z2818,(R Z6925 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u43 Z519 43),Z4120,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1344,Z5047,Z1344,Z1344⟩,⟨(R u43 Z2251 43),Z5868,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2978,(R (R Z7237 u64 64) u128 128),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R (R Z7443 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z828,Z4570,Z828,Z828⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5237,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u113 Z2511 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3618,(R (R Z7711 u64 64) u128 128),Z247⟩,⟨(R (R Z1068 u23 23) u29 29),Z4771,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1876,(R Z5413 u20 20),Z1876,Z1876⟩,⟨(R u124 Z2671 124),Z6734,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z393,Z3854,Z393,Z393⟩,⟨(R (R Z1227 u20 20) u22 22),(R Z4922 u22 22),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5755,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,(R (R Z7000 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z591 u16 16),(R Z4172 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1362 27),(R (R Z5075 u20 20) u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2308 45),Z6032,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7282 u64 64) u128 128),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3415,(R (R Z7487 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z920,(R (R Z4636 u38 38) u102 102),Z920,Z920⟩,⟨(R Z1673 u128 128),Z5281,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2527 49),(R Z6534 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3684,(R Z7782 u30 30),(R (R Z299 u78 78) u102 102)⟩,⟨Z1131,(R Z4804 u22 22),Z1131,Z1131⟩,⟨(R u109 Z1930 109),(R Z5480 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z6790,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3942 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1243,(R Z4951 u20 20),Z1243,Z1243⟩,⟨Z2204,Z5778,Z2204,Z2204⟩,⟨Z2876,Z7075,Z2876,Z2876⟩⟩,⟨⟨Z615,Z4236,Z615,Z615⟩,⟨Z1451,(R Z5117 u78 78),Z1451,Z1451⟩,⟨(R u109 Z2325 109),(R (R Z6168 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7329 u16 16),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3184 u30 30) u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z747 u16 16),(R Z4349 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1514 93),(R Z5177 u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6256 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z178,Z3496,(R (R Z7651 u64 64) u128 128),Z178⟩,⟨Z1018,Z4718,Z1018,Z1018⟩,⟨Z1781,(R Z5342 u20 20),Z1781,Z1781⟩,⟨(R u49 Z2588 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z348,Z3762,(R (R Z7847 u64 64) u128 128),Z348⟩,⟨(R u87 Z1179 87),Z4866,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2049,Z5608,Z2049,Z2049⟩,⟨(R Z2786 u102 102),Z6886,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z495,Z4054,Z495,Z495⟩,⟨Z1322,Z5017,Z1322,Z1322⟩,⟨(R u107 Z2236 107),(R (R Z5827 u38 38) u102 102),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2946,(R Z7180 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3258 u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z810,Z4461,Z810,Z810⟩,⟨Z1572,(R Z5204 u20 20),Z1572,Z1572⟩,⟨(R u49 Z2492 49),(R (R Z6346 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3551,Z7682,(R u1 Z195 1)⟩,⟨Z1035,(R Z4751 u78 78),Z1035,Z1035⟩,⟨Z1849,(R (R (R Z5391 u20 20) u38 38) u102 102),Z1849,Z1849⟩,⟨(R (R Z2653 u20 20) u60 60),Z6713,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z380,Z3816,Z380,Z380⟩,⟨(R u87 Z1195 87),(R Z4904 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2084,(R (R Z5630 u38 38) u102 102),Z2084,Z2084⟩,⟨(R u87 Z2823 87),Z6939,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4132 u22 22) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1348,Z5053,Z1348,Z1348⟩,⟨(R u107 Z2272 107),(R Z5966 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z2985 124),Z7246,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3357,(R (R Z7452 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4576,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,Z5242,Z1630,Z1630⟩,⟨(R u113 Z2515 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3633,(R Z7739 u30 30),(R Z269 u38 38)⟩,⟨(R u93 Z1076 93),Z4777,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1880,(R Z5436 u22 22),Z1880,Z1880⟩,⟨Z2677,Z6745,Z2677,Z2677⟩⟩,⟨⟨Z397,Z3873,Z397,Z397⟩,⟨(R u87 Z1231 87),(R (R Z4929 u38 38) u102 102),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5761 u38 38) u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,(R Z7006 u30 30),Z2852,Z2852⟩⟩,⟨⟨Z597,(R Z4184 u78 78),Z597,Z597⟩,⟨(R u27 Z1369 27),(R (R Z5083 u20 20) u78 78),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 Z2312 45),Z6092,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3042 107),(R Z7294 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3436,(R (R Z7563 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z924,Z4674,Z924,Z924⟩,⟨(R Z1677 u128 128),(R (R Z5287 u38 38) u102 102),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2531 49),Z6558,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3708,(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z321 u23 23)⟩,⟨Z1136,(R Z4808 u22 22),Z1136,Z1136⟩,⟨Z1996,(R (R (R Z5484 u22 22) u38 38) u102 102),Z1996,Z1996⟩,⟨Z2734,Z6822,Z2734,Z2734⟩⟩,⟨⟨Z455,Z3982,Z455,Z455⟩,⟨Z1253,(R Z4960 u22 22),Z1253,Z1253⟩,⟨(R u43 Z2213 43),Z5784,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2885,Z7088,Z2885,Z2885⟩⟩,⟨⟨(R u45 Z622 45),Z4246,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u124 Z1455 124),(R Z5150 u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2330 45),Z6190,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3119 45),(R Z7338 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3205 u128 128),(R Z7380 u16 16),(R u65 Z24 65)⟩,⟨Z752,(R Z4366 u22 22),Z752,Z752⟩,⟨(R u93 Z1518 93),(R Z5183 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R Z2457 u16 16),(R Z6272 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z183,Z3505,(R Z7657 u30 30),Z183⟩,⟨Z1023,(R Z4733 u78 78),Z1023,Z1023⟩,⟨(R u43 Z1793 43),(R Z5348 u20 20),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2603 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z357,Z3767,Z357,Z357⟩,⟨(R u87 Z1183 87),(R (R Z4876 u38 38) u102 102),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2057,Z5612,Z2057,Z2057⟩,⟨Z2795,Z6893,Z2795,Z2795⟩⟩,⟨⟨Z505,Z4070,Z505,Z505⟩,⟨Z1335,Z5028,Z1335,Z1335⟩,⟨(R u107 Z2240 107),(R (R Z5833 u38 38) u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2964,Z7192,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3263,(R Z7425 u30 30),(R u1 Z41 1)⟩,⟨Z820,Z4468,Z820,Z820⟩,⟨(R u27 Z1591 27),(R Z5213 u22 22),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2499 49),(R Z6366 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3559,(R Z7688 u30 30),(R u65 Z225 65)⟩,⟨Z1039,(R Z4759 u78 78),Z1039,Z1039⟩,⟨Z1862,(R (R (R Z5396 u20 20) u38 38) u102 102),Z1862,Z1862⟩,⟨Z2661,(R Z6722 u30 30),Z2661,Z2661⟩⟩,⟨⟨Z384,Z3823,Z384,Z384⟩,⟨(R u87 Z1199 87),(R Z4911 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2094,Z5643,Z2094,Z2094⟩,⟨Z2830,(R Z6950 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R Z559 u91 91),(R (R (R Z4157 u38 38) u78 78) u102 102),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1352,(R Z5063 u78 78),Z1352,Z1352⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5986,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2989,Z7255,Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R (R (R Z7460 u30 30) u64 64) u128 128),Z88⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4592 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5268,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2519 113),Z6502,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3641,Z7754,(R (R Z273 u22 22) u38 38)⟩,⟨Z1122,Z4783,Z1122,Z1122⟩,⟨Z1885,(R Z5441 u22 22),Z1885,Z1885⟩,⟨(R u49 Z2688 49),(R Z6764 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z402,Z3878,Z402,Z402⟩,⟨(R u87 Z1235 87),Z4936,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2177,(R (R Z5766 u38 38) u102 102),Z2177,Z2177⟩,⟨(R Z2864 u64 64),(R (R Z7052 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z604,(R Z4194 u22 22),Z604,Z604⟩,⟨(R u27 Z1385 27),(R (R Z5089 u22 22) u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2316 109),Z6124,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3092 124),(R Z7301 u16 16),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨Z141,Z3454,Z7591,Z141⟩,⟨Z931,Z4693,Z931,Z931⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5294,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6570 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z3716,(R (R Z7802 u64 64) u128 128),Z331⟩,⟨Z1140,Z4829,Z1140,Z1140⟩,⟨Z2020,(R Z5489 u22 22),Z2020,Z2020⟩,⟨Z2762,(R (R Z6828 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z465,(R Z3992 u22 22),Z465,Z465⟩,⟨(R u93 Z1287 93),(R Z4965 u22 22),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2222 43),(R (R Z5790 u38 38) u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2890 u128 128),(R (R Z7117 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4274 u20 20),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u124 Z1459 124),(R Z5155 u78 78),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2336 45),Z6206,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7343 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3209,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z767,(R (R Z4440 u38 38) u102 102),Z767,Z767⟩,⟨(R u93 Z1550 93),(R Z5189 u78 78),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨Z2476,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2476,Z2476⟩⟩,⟨⟨Z187,Z3521,(R (R Z7672 u64 64) u128 128),Z187⟩,⟨Z1027,Z4738,Z1027,Z1027⟩,⟨(R u107 Z1819 107),(R (R (R Z5374 u20 20) u38 38) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z365,Z3793,Z365,Z365⟩,⟨(R u87 Z1187 87),(R (R Z4881 u38 38) u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2067,Z5618,Z2067,Z2067⟩,⟨(R Z2810 u23 23),Z6902,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z509,Z4104,Z509,Z509⟩,⟨Z1340,(R (R Z5034 u38 38) u102 102),Z1340,Z1340⟩,⟨(R u43 Z2244 43),Z5853,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2972 u60 60),Z7200,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3324,Z7434,(R u1 Z45 1)⟩,⟨(R Z824 u78 78),(R (R Z4560 u38 38) u102 102),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u87 Z1606 87),(R Z5217 u22 22),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2507 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R Z7699 u30 30),(R u65 Z232 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z4766 u78 78),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1869,(R Z5403 u20 20),Z1869,Z1869⟩,⟨Z2666,Z6728,Z2666,Z2666⟩⟩,⟨⟨Z389,Z3830,Z389,Z389⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z4917 u78 78),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨(R Z2098 u102 102),Z5649,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2834,Z6976,Z2834,Z2834⟩⟩,⟨⟨(R Z586 u16 16),(R Z4162 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1356,(R Z5068 u78 78),Z1356,Z1356⟩,⟨(R u45 Z2299 45),Z6014,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,(R Z7263 u30 30),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3388,(R (R Z7473 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R (R Z905 u20 20) u22 22),(R (R Z4626 u38 38) u102 102),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1657,Z5272,Z1657,Z1657⟩,⟨(R u49 Z2523 49),Z6522,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3654,(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z295 u78 78) u102 102)⟩,⟨Z1127,(R Z4794 u20 20),Z1127,Z1127⟩,⟨Z1889,(R Z5475 u22 22),Z1889,Z1889⟩,⟨(R u113 Z2712 113),(R Z6773 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1239,(R Z4946 u20 20),Z1239,Z1239⟩,⟨Z2200,Z5770,Z2200,Z2200⟩,⟨Z2869,(R Z7062 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z610,Z4214,Z610,Z610⟩,⟨(R u27 Z1416 27),(R (R Z5096 u22 22) u78 78),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2321 109),(R Z6136 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3463,Z7613,(R Z164 u20 20)⟩,⟨Z936,Z4702,Z936,Z936⟩,⟨(R Z1754 u38 38),Z5302,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2555 113),(R Z6582 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z335,Z3724,Z7834,Z335⟩,⟨Z1144,Z4834,Z1144,Z1144⟩,⟨Z2032,(R Z5497 u22 22),Z2032,Z2032⟩,⟨Z2773,(R Z6851 u30 30),Z2773,Z2773⟩⟩,⟨⟨Z474,Z4030,Z474,Z474⟩,⟨Z1307,Z4986,Z1307,Z1307⟩,⟨(R u107 Z2226 107),(R (R Z5795 u38 38) u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2902 49),Z7155,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4312 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R (R (R Z5165 u38 38) u78 78) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7355 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3180 u30 30) u64 64),(R (R Z7364 u16 16) u30 30),(R u1 Z9 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R (R Z4340 u22 22) u38 38) u102 102),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u93 Z1503 93),(R (R (R Z5171 u38 38) u78 78) u102 102),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6248 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z173,Z3489,Z7637,Z173⟩,⟨(R Z986 u91 91),Z4714,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1778 u102 102),Z5309,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2576 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3759,(R (R Z7842 u64 64) u128 128),(R u87 Z343 87)⟩,⟨(R u87 Z1176 87),Z4861,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2046,(R Z5504 u22 22),Z2046,Z2046⟩,⟨(R Z2783 u102 102),Z6876,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z483,Z4046,Z483,Z483⟩,⟨Z1316,Z5014,Z1316,Z1316⟩,⟨(R u107 Z2232 107),(R (R Z5823 u38 38) u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),(R Z7176 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3235 u64 64),(R Z7392 u16 16),(R u65 Z34 65)⟩,⟨Z776,Z4451,Z776,Z776⟩,⟨Z1560,(R (R (R Z5200 u20 20) u38 38) u102 102),Z1560,Z1560⟩,⟨(R Z2486 u128 128),Z6318,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z192,Z3546,Z7678,Z192⟩,⟨Z1032,Z4747,Z1032,Z1032⟩,⟨Z1838,(R Z5381 u20 20),Z1838,Z1838⟩,⟨(R Z2649 u60 60),Z6702,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z3810,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1192 87),Z4897,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2081,(R (R Z5626 u38 38) u102 102),Z2081,Z2081⟩,⟨(R u87 Z2820 87),(R Z6926 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4122 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1345,Z5049,Z1345,Z1345⟩,⟨(R u107 Z2269 107),Z5871,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2979,Z7238,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,(R Z7444 u30 30),(R u65 Z66 65)⟩,⟨(R Z829 u78 78),Z4573,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u93 Z1614 93),Z5238,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2512 113),Z6466,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z249,Z3619,(R (R Z7722 u64 64) u128 128),Z249⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4774,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1877,(R Z5414 u20 20),Z1877,Z1877⟩,⟨(R u124 Z2672 124),Z6736,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z394,Z3861,Z394,Z394⟩,⟨(R u87 Z1228 87),Z4924,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5756,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2846,(R Z7002 u30 30),Z2846,Z2846⟩⟩,⟨⟨Z592,(R Z4174 u78 78),Z592,Z592⟩,⟨(R u27 Z1365 27),(R (R Z5078 u20 20) u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2309 45),(R Z6040 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7286 u64 64) u128 128),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3432,(R (R Z7488 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z921,(R (R Z4644 u38 38) u102 102),Z921,Z921⟩,⟨(R Z1674 u128 128),Z5283,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2528 49),Z6538,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3688,(R (R (R Z7786 u30 30) u64 64) u128 128),Z300⟩,⟨Z1132,(R (R (R Z4805 u22 22) u38 38) u102 102),Z1132,Z1132⟩,⟨(R u109 Z1931 109),(R (R (R Z5481 u22 22) u38 38) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3974,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1245,(R Z4953 u22 22),Z1245,Z1245⟩,⟨Z2205,Z5779,Z2205,Z2205⟩,⟨Z2878,Z7076,Z2878,Z2878⟩⟩,⟨⟨Z616,Z4237,Z616,Z616⟩,⟨(R u124 Z1452 124),(R (R (R Z5119 u38 38) u78 78) u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2326 109),(R Z6172 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3189,(R Z7371 u16 16),(R u65 Z21 65)⟩,⟨(R Z748 u16 16),(R Z4350 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1515 93),(R Z5178 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6260 u16 16) u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z179,Z3498,(R Z7653 u30 30),Z179⟩,⟨Z1019,Z4720,Z1019,Z1019⟩,⟨(R Z1782 u102 102),(R (R (R Z5344 u20 20) u38 38) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2590 49),Z6638,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z353,Z3763,(R (R Z7850 u64 64) u128 128),Z353⟩,⟨(R u87 Z1180 87),Z4867,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2054,(R (R Z5609 u38 38) u102 102),Z2054,Z2054⟩,⟨Z2787,Z6887,Z2787,Z2787⟩⟩,⟨⟨Z499,Z4056,Z499,Z499⟩,⟨Z1323,Z5019,Z1323,Z1323⟩,⟨(R u107 Z2237 107),(R (R Z5828 u38 38) u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2952,(R Z7182 u16 16),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3260 u128 128),Z7405,(R u1 Z38 1)⟩,⟨Z811,Z4462,Z811,Z811⟩,⟨(R u27 Z1578 27),(R Z5206 u20 20),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2495 49),(R (R Z6348 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3553,(R (R Z7684 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1036,(R (R Z4752 u20 20) u78 78),Z1036,Z1036⟩,⟨Z1850,(R (R (R Z5392 u20 20) u38 38) u102 102),Z1850,Z1850⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6715 u16 16),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z381,Z3817,Z381,Z381⟩,⟨(R u87 Z1196 87),(R (R Z4905 u20 20) u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2085,(R (R Z5631 u38 38) u102 102),Z2085,Z2085⟩,⟨Z2827,Z6940,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z547 107),(R Z4138 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1349,Z5056,Z1349,Z1349⟩,⟨(R u107 Z2273 107),Z5974,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z2986 124),(R (R Z7247 u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3359,(R Z7455 u30 30),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4582,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5243,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2516 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3635,(R (R (R Z7740 u30 30) u64 64) u128 128),(R (R Z270 u22 22) u38 38)⟩,⟨(R u93 Z1077 93),Z4779,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1881,(R Z5437 u22 22),Z1881,Z1881⟩,⟨Z2681,(R (R Z6747 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z398,Z3874,Z398,Z398⟩,⟨(R u87 Z1232 87),Z4932,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5762 u38 38) u102 102),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z599,(R Z4186 u78 78),Z599,Z599⟩,⟨(R u27 Z1371 27),(R (R Z5084 u20 20) u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2313 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3080 124),(R Z7296 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,(R (R Z7565 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z926,Z4676,Z926,Z926⟩,⟨Z1678,(R (R Z5288 u38 38) u102 102),Z1678,Z1678⟩,⟨(R u49 Z2532 49),Z6562,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3710,(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z323 u23 23)⟩,⟨Z1137,(R Z4809 u22 22),Z1137,Z1137⟩,⟨Z2006,(R (R (R Z5486 u22 22) u38 38) u102 102),Z2006,Z2006⟩,⟨Z2736,Z6823,Z2736,Z2736⟩⟩,⟨⟨Z459,Z3984,Z459,Z459⟩,⟨Z1254,(R Z4961 u22 22),Z1254,Z1254⟩,⟨(R u43 Z2214 43),Z5785,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2887 u128 128),(R Z7109 u30 30),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u45 Z625 45),Z4248,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1456,(R Z5151 u78 78),Z1456,Z1456⟩,⟨(R u45 Z2332 45),Z6194,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3134 109),(R Z7339 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3206 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z753,(R Z4368 u22 22),Z753,Z753⟩,⟨(R u93 Z1546 93),(R Z5185 u78 78),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6276 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z184,Z3506,(R (R (R Z7659 u30 30) u64 64) u128 128),Z184⟩,⟨Z1024,Z4734,Z1024,Z1024⟩,⟨Z1807,(R Z5350 u20 20),Z1807,Z1807⟩,⟨(R u113 Z2604 113),Z6676,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z359,Z3769,Z359,Z359⟩,⟨(R u87 Z1184 87),(R (R Z4877 u38 38) u102 102),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2058,Z5613,Z2058,Z2058⟩,⟨Z2801,Z6895,Z2801,Z2801⟩⟩,⟨⟨(R Z506 u78 78),Z4071,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1336,(R (R Z5030 u38 38) u102 102),Z1336,Z1336⟩,⟨(R u107 Z2241 107),(R (R Z5834 u38 38) u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2965,(R Z7193 u30 30),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,Z7428,(R u1 Z42 1)⟩,⟨Z821,(R (R Z4557 u38 38) u102 102),Z821,Z821⟩,⟨(R u93 (R u87 Z1600 87) 93),(R (R (R Z5214 u22 22) u38 38) u102 102),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u49 Z2502 49),Z6374,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,Z7691,(R u65 Z226 65)⟩,⟨Z1040,(R (R (R Z4760 u38 38) u78 78) u102 102),Z1040,Z1040⟩,⟨Z1864,(R Z5398 u20 20),Z1864,Z1864⟩,⟨(R u124 Z2662 124),Z6723,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z386,Z3825,Z386,Z386⟩,⟨Z1201,(R (R (R Z4913 u38 38) u78 78) u102 102),Z1201,Z1201⟩,⟨Z2095,Z5645,Z2095,Z2095⟩,⟨(R u87 Z2831 87),(R Z6973 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z565,(R (R (R Z4158 u38 38) u78 78) u102 102),Z565,Z565⟩,⟨Z1353,(R Z5064 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2277 107),Z5990,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2990,(R (R Z7256 u64 64) u128 128),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3378,(R (R Z7467 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4602,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5269 u38 38) u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2520 113),Z6506,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z276,Z3642,(R (R Z7758 u64 64) u128 128),Z276⟩,⟨Z1124,(R Z4786 u20 20),Z1124,Z1124⟩,⟨Z1886,(R Z5442 u22 22),Z1886,Z1886⟩,⟨(R u49 Z2693 49),(R Z6767 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z403,Z3880,Z403,Z403⟩,⟨(R u87 Z1236 87),(R Z4939 u20 20),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2178,(R (R Z5767 u38 38) u102 102),Z2178,Z2178⟩,⟨(R Z2865 u64 64),(R Z7053 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z605,(R Z4196 u22 22),Z605,Z605⟩,⟨(R u27 Z1386 27),(R (R Z5093 u22 22) u78 78),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u109 Z2317 109),Z6126,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3093 124),(R Z7304 u16 16),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨Z146,Z3458,(R (R Z7596 u64 64) u128 128),Z146⟩,⟨Z932,Z4694,Z932,Z932⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5296,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6572 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3718,(R (R Z7811 u64 64) u128 128),(R u87 Z332 87)⟩,⟨Z1141,(R (R Z4830 u38 38) u102 102),Z1141,Z1141⟩,⟨Z2021,(R Z5493 u22 22),Z2021,Z2021⟩,⟨Z2764,(R (R Z6838 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z466,Z3998,Z466,Z466⟩,⟨Z1290,Z4981,Z1290,Z1290⟩,⟨(R u43 Z2223 43),(R (R Z5791 u38 38) u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2891 u128 128),(R Z7139 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4280 u20 20),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1460 u91 91),(R Z5156 u78 78),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u45 Z2339 45),Z6218,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3143 109),(R Z7347 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3210 u128 128),(R Z7388 u16 16),(R u65 Z29 65)⟩,⟨Z772,Z4442,Z772,Z772⟩,⟨(R u93 Z1552 93),(R Z5192 u78 78),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R Z2482 u128 128),Z6294,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z188,Z3522,Z7673,Z188⟩,⟨Z1028,Z4741,Z1028,Z1028⟩,⟨(R u107 Z1827 107),(R Z5375 u20 20),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z366,Z3794,Z366,Z366⟩,⟨(R u87 Z1188 87),(R (R Z4882 u38 38) u102 102),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2068,Z5620,Z2068,Z2068⟩,⟨Z2815,Z6910,Z2815,Z2815⟩⟩,⟨⟨(R Z510 u78 78),Z4108,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1341,(R (R Z5035 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u43 Z2246 43),Z5856,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2973 124),(R (R Z7201 u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,(R Z7435 u30 30),(R u65 Z62 65)⟩,⟨(R Z825 u78 78),Z4562,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u87 Z1607 87),(R Z5218 u22 22),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2508 113),Z6424,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,(R Z7700 u30 30),(R u65 Z233 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z4767 u78 78),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1873,(R Z5408 u20 20),Z1873,Z1873⟩,⟨Z2667,(R (R Z6730 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z390,Z3840,Z390,Z390⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R Z4919 u78 78),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨(R Z2099 u102 102),Z5652,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2840,Z6979,Z2840,Z2840⟩⟩,⟨⟨(R Z587 u16 16),(R Z4166 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1357,(R Z5069 u78 78),Z1357,Z1357⟩,⟨(R u45 Z2300 45),Z6022,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3011 43),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3392,Z7476,(R u1 Z102 1)⟩,⟨(R (R Z906 u20 20) u22 22),(R (R Z4628 u38 38) u102 102),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1663,Z5273,Z1663,Z1663⟩,⟨(R u49 Z2524 49),Z6526,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3656,(R Z7776 u30 30),(R Z296 u102 102)⟩,⟨Z1128,(R Z4795 u20 20),Z1128,Z1128⟩,⟨Z1890,(R Z5476 u22 22),Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3884,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1240,(R Z4947 u20 20),Z1240,Z1240⟩,⟨Z2201,Z5772,Z2201,Z2201⟩,⟨Z2870,(R Z7065 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z612,Z4216,Z612,Z612⟩,⟨(R u27 Z1419 27),(R (R Z5097 u22 22) u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2322 109),Z6138,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7323 u16 16) u30 30),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3464,(R (R Z7622 u64 64) u128 128),(R Z165 u20 20)⟩,⟨(R (R Z959 u20 20) u23 23),Z4704,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1755,Z5303,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z6586 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3735,(R (R Z7836 u64 64) u128 128),(R u87 Z336 87)⟩,⟨Z1145,Z4836,Z1145,Z1145⟩,⟨Z2038,(R Z5498 u22 22),Z2038,Z2038⟩,⟨Z2775,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z475,Z4032,Z475,Z475⟩,⟨Z1309,Z4987,Z1309,Z1309⟩,⟨(R u107 Z2227 107),(R (R Z5817 u38 38) u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2916,(R (R Z7162 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4318 u22 22),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u93 Z1496 93),(R (R (R Z5166 u38 38) u78 78) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6232 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7356 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36556 ok36556)
