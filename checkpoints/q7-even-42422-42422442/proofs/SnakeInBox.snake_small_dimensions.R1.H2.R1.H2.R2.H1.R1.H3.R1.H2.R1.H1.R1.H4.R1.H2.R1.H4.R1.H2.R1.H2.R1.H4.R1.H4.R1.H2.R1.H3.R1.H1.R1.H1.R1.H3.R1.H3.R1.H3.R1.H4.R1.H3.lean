import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s32687 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (node (lf 1026913085091496068) (lf 1134990677302804504) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893165191) (lf 1044957718224109576) (lf 13893165191) (lf 13893165191)) (node (lf 128108474212521) (lf 8781316789903305113614) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110511187370119) (lf 3473791) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288637453) (lf 1144006672784883740) (lf 3288637453) (lf 3288637453)) (node (lf 1974417) (lf 950356289404665892) (lf 1974417) (lf 1974417)) (node (lf 1657386792662171696) (lf 855775199403425830) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 79724190736521) (lf 13826023502) (lf 79724190736521) (lf 79724190736521)) (node (lf 1378164161560985618) (lf 9150512888952648220702) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 15101272265) (lf 15839518828) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466033208) (lf 96768029491236) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 119309428072601) (lf 9150269686876188377104) (lf 119309428072601) (lf 119309428072601)) (node (lf 1126004372394033306) (lf 139654083887216) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1925349) (lf 6936642381429482881036) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 8707908134668730171440) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 131951596797976) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012041) (lf 950367282910494732) (lf 15638012041) (lf 15638012041)) (node (lf 16846266603) (lf 7231970431693979353102) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 1116999919636250640) (lf 1006739467) (lf 1006739467)) (node (lf 3288653839) (lf 1135012667535654940) (lf 3288653839) (lf 3288653839)) (node (lf 102762974726248130400632852) (lf 950360687585460262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846348531) (lf 846773497706807344) (lf 16846348531) (lf 16846348531))) (node (node (lf 11879456905) (lf 16644595832) (lf 11879456905) (lf 11879456905)) (node (lf 12416491669) (lf 139649252048936) (lf 12416491669) (lf 12416491669)) (node (lf 104576584825608356753915930) (lf 792721504474628104) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13946306041455445950570) (lf 6936768496512700645414) (lf 13946306041455445950570) (lf 13946306041455445950570))) (node (node (lf 33537050976269) (lf 9297870661063897497616) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114341567) (lf 9298113881832055013440) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 10738565132) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 8707718990081450033212) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 8265069170114444247064) (lf 128104447402149) (lf 128104447402149)) (node (lf 1941725) (lf 950362884998135822) (lf 1941725) (lf 1941725)) (node (lf 139104396091621) (lf 6494001592850987663380) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887580933094851559428) (lf 1135014318682636312) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 401449) (lf 1135023662652096540) (lf 401449) (lf 401449)) (node (lf 974871) (lf 1044951123838697520) (lf 974871) (lf 974871)) (node (lf 16712114419) (lf 1062952876890751036) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876947) (lf 1080971125838446656) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023577) (lf 109964048269376) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389402717) (lf 90169080578056) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050138345532) (lf 8560081977201117233194) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8191210140627843104918) (lf 138548129792016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691389105) (lf 9372062992111659581512) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040927463) (lf 8560054939110678544396) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 134155988795496) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118009301034123400) (lf 10603446300) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 131405532684431) (lf 116009618112550) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 129752305074196) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 711647915559436422) (lf 10603487262) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416572945) (lf 113260301500446) (lf 35737416572945) (lf 35737416572945)) (node (lf 9076798002143725928598) (lf 1062972120223285308) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523817079) (lf 6789149506826970382372) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671546515) (lf 1135023667417153620) (lf 10671546515) (lf 10671546515)) (node (lf 12819341491) (lf 123159127523406) (lf 12819341491) (lf 12819341491)) (node (lf 1827023) (lf 8707691939896383438856) (lf 1827023) (lf 1827023)) (node (lf 1148555360443678942) (lf 127554758180906) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1008911880453079192) (lf 8855446040869469945872) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1663171) (lf 9150666047623862812768) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 7231970430594467725324) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 1106053) (lf 1106053)) (node (lf 126455112851618) (lf 8855148807692109463576) (lf 126455112851618) (lf 126455112851618)) (node (lf 40136939708425) (lf 950340894631034892) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835670185) (lf 765699907113009166) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 92919001325701) (lf 878285499884830736) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315267597) (lf 14227767324) (lf 7315267597) (lf 7315267597)) (node (lf 16175079569) (lf 950362886474530852) (lf 16175079569) (lf 16175079569)) (node (lf 16175194349) (lf 792727003643379754) (lf 16175194349) (lf 16175194349))) (node (node (lf 97316511015049) (lf 14228676692) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685090995) (lf 9150593953745941037086) (lf 12685090995) (lf 12685090995)) (node (lf 14564270233) (lf 720652915320127496) (lf 14564270233) (lf 14564270233)) (node (lf 1121531563521933528) (lf 8707691955289546227748) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7969822186296669536392) (lf 756683904920027152) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 68723839311901) (lf 7600959383852160712768) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 747685508469276684) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 130853695766576) (lf 3408145) (lf 3408145)))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 7379562404179991855128) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695947) (lf 1071972719187050508) (lf 1695947) (lf 1695947)) (node (lf 16040943819) (lf 129751902421006) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 107212584484888) (lf 10403029131) (lf 10403029131)) (node (lf 7449485327) (lf 1080973869248479260) (lf 7449485327) (lf 7449485327)) (node (lf 8117540287063797563540) (lf 1071979318001647654) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306159701) (lf 1098975076840013872) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 82814444134824463330082835) (lf 16913031292) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16443220133) (lf 9298023796645367906344) (lf 16443220133) (lf 16443220133)) (node (lf 1810587) (lf 1044923083607834632) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 97867675353126) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020038606860) (lf 7379454313390888255504) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 9371954901322555981888) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 6567779557548658819084) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 8707746011679214305340) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3178869) (lf 13221666949) (lf 13221666949)) (node (lf 101716705222821) (lf 8855392002071987912728) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906414733) (lf 1071979316391034894) (lf 15906414733) (lf 15906414733)) (node (lf 1135039063399416036) (lf 93468420816916) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 43432789811215) (lf 105564055535644) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477609) (lf 1144037459110920220) (lf 4362477609) (lf 4362477609)) (node (lf 1777863) (lf 14161412144) (lf 1777863) (lf 1777863)) (node (lf 139104933028053) (lf 1044942876427747396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295441557) (lf 1135014321366990912) (lf 14295441557) (lf 14295441557)) (node (lf 1405189058262794264) (lf 131954281152576) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8389369885) (lf 8560036922513145774088) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703804) (lf 6936777505910978658346) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88521357598865) (lf 8855301925681393827856) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557171361) (lf 9371900865823608832078) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577847527) (lf 6789194529629104635916) (lf 16577847527) (lf 16577847527)) (lf 3260711))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 128654337392778) (lf 954849988058529820) (lf 128654337392778) (lf 128654337392778)) (node (lf 1974479) (lf 116011094507580) (lf 1974479) (lf 1974479)) (node (lf 1144046262788374758) (lf 792723705108496420) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 927828394321764486) (lf 864780749256523806) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132504104607913) (lf 136350046027806) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120901717) (lf 14161510460) (lf 8120901717) (lf 8120901717)) (node (lf 13798732086666477846630) (lf 91270471270436) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 31337759301641) (lf 1117015865977405536) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819259563) (lf 139651802185806) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401457348696) (lf 103363220307976) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9408965512754617893054) (lf 8560118009296671146032) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 303139) (lf 9150666003643397701648) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 9372081019704308629600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487820872) (lf 103363488743436) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 7822176175558769311768) (lf 1384489) (lf 1384489)) (node (lf 12101460469257547055112) (lf 1004392886252634124) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9150634525732254580904) (lf 1044923084010487822) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 110512261243017) (lf 10939924496) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315365901) (lf 16912449564) (lf 7315365901) (lf 7315365901)) (node (lf 1745107) (lf 1044957720103157796) (lf 1745107) (lf 1745107)) (node (lf 16175194289) (lf 855777398426681386) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456911) (lf 15033983072) (lf 11879456911) (lf 11879456911)) (node (lf 12685041813) (lf 9372080983420424912926) (lf 12685041813) (lf 12685041813)) (node (lf 1007709) (lf 720654014831771656) (lf 1007709) (lf 1007709)) (node (lf 1121531562716496056) (lf 8707709969688055742500) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2080612379) (lf 927820693310242832) (lf 2080612379) (lf 2080612379)) (node (lf 2072765) (lf 9371846814931498893376) (lf 2072765) (lf 2072765)) (node (lf 1925283) (lf 828750301762093068) (lf 1925283) (lf 1925283)) (node (lf 3391763) (lf 8560136028093227171896) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 8855301930079440338968) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663173) (lf 14966423564) (lf 1663173) (lf 1663173)) (node (lf 9224444023324234301610) (lf 765699907515662356) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 13087473688) (lf 11476787339) (lf 11476787339)) (node (lf 4228210703) (lf 954876376337989660) (lf 4228210703) (lf 4228210703)) (node (lf 729171) (lf 1004407181917274154) (lf 729171) (lf 729171)) (node (lf 66528306045013) (lf 846777895753318456) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (node (lf 1098981675520901284) (lf 9298059825442386935848) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 2056403) (lf 10738532360) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 101166210285606) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399830) (lf 9297915697060171284496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738222010417) (lf 9298276011418640646208) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676901) (lf 8707601870102859120652) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 9003074060844199149628) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3342709) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 9298167903037351002136) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197556239) (lf 1044951121959649300) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584211023) (lf 101165002326036) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301854223) (lf 116561319460892) (lf 5301854223) (lf 5301854223)) (node (lf 7583834161) (lf 1135043453861691420) (lf 7583834161) (lf 7583834161)) (node (lf 2023635) (lf 950362887816708152) (lf 2023635) (lf 2023635)) (node (lf 16712114389) (lf 15570567272) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910035) (lf 1080973874818842696) (lf 1677910035) (lf 1677910035)) (node (lf 12416524441) (lf 113263120072776) (lf 12416524441) (lf 12416524441)) (node (lf 1810645) (lf 93467615510536) (lf 1810645) (lf 1810645)) (node (lf 1139544861982818492) (lf 101166478721066) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 123705863954577) (lf 7600959357463881646096) (lf 123705863954577) (lf 123705863954577)) (node (lf 869299194305118384) (lf 9372081009808703979598) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503777959) (lf 8707655913298387664908) (lf 15503777959) (lf 15503777959)) (lf 3162419))) (node (node (node (lf 79790579942186610048679940) (lf 3441021) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315267627) (lf 1134993975837704220) (lf 7315267627) (lf 7315267627)) (node (lf 16175079631) (lf 127557510103144) (lf 16175079631) (lf 16175079631)) (node (lf 1144045712696983758) (lf 1062939682751217700) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26939175854093) (lf 1134996726899245086) (lf 26939175854093) (lf 26939175854093)) (node (lf 131954281685160) (lf 7600923336363444011038) (lf 131954281685160) (lf 131954281685160)) (node (lf 6510288921) (lf 14161576004) (lf 6510288921) (lf 6510288921)) (node (lf 17114783987) (lf 6936741473815424745508) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988180) (lf 1144046259834699888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 16845889707) (lf 138552693194836) (lf 16845889707) (lf 16845889707)) (node (lf 193520556818520) (lf 129751499767816) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293443) (lf 8560136023695180660784) (lf 3293443) (lf 3293443))) (node (node (lf 1351843) (lf 9372080975723843518480) (lf 1351843) (lf 1351843)) (node (lf 14295801989) (lf 950340894362599432) (lf 14295801989) (lf 14295801989)) (node (lf 108807751488355205487591464) (lf 107761535320076) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3260741)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 109961363914776) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012103) (lf 950362884863918092) (lf 15638012103) (lf 15638012103)) (node (lf 7315742795) (lf 8560054940210190172174) (lf 7315742795) (lf 7315742795))) (node (node (lf 7379454317793297612932) (lf 878307490117713936) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4228259883) (lf 954868679756480540) (lf 4228259883) (lf 4228259883)) (node (lf 1744981) (lf 1071979317867429924) (lf 1744981) (lf 1744981)) (node (lf 16175145137) (lf 1098971778305130538) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805715085) (lf 16107724912) (lf 10805715085) (lf 10805715085)) (node (lf 16443138197) (lf 123156577386536) (lf 16443138197) (lf 16443138197)) (node (lf 679963) (lf 81372987424776) (lf 679963) (lf 679963)) (node (lf 8389615731) (lf 129753378816036) (lf 8389615731) (lf 8389615731))) (node (node (lf 10671579275) (lf 1143993478645252112) (lf 10671579275) (lf 10671579275)) (node (lf 8523358271) (lf 9298086860234290741312) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 1044923083876270092) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 127555697705016) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 7822320290746845429784) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906463885) (lf 950349690858405902) (lf 15906463885) (lf 15906463885)) (node (lf 8389533805) (lf 1044923084413141012) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 954870333587488792) (lf 1155085) (lf 1155085)) (node (lf 7449600039) (lf 1144027563506122780) (lf 7449600039) (lf 7449600039)) (node (lf 679959) (lf 950357389721616432) (lf 679959) (lf 679959)) (node (lf 13724936101522781798484) (lf 12349341752) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46731190542357) (lf 954868685058244672) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675520786580) (lf 9298167911833444024360) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 2056347) (lf 6789140484234552836104) (lf 2056347) (lf 2056347)) (node (lf 68727329366077) (lf 129753513033766) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88521357615247) (lf 116557896908816) (lf 88521357615247) (lf 88521357615247)) (node (lf 1441187619047702576) (lf 8855446071655795523656) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892455) (lf 6567806579146423091212) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 129755526299716) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 6789194545579406164104) (lf 9372026936926361485336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12322920488879339913230) (lf 14161182740) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449927759) (lf 104463537258516) (lf 7449927759) (lf 7449927759))) (node (node (lf 113809185431687) (lf 138549404860444) (lf 113809185431687) (lf 113809185431687)) (node (lf 7583703081) (lf 7084306415907579953182) (lf 7583703081) (lf 7583703081)) (node (lf 1826967) (lf 14966784056) (lf 1826967) (lf 1826967)) (node (lf 16443547861) (lf 15973220462) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080563207) (lf 1008922877850550356) (lf 2080563207) (lf 2080563207)) (node (lf 136902151184553) (lf 136352864600136) (lf 136902151184553) (lf 136902151184553)) (node (lf 778319) (lf 96766150443016) (lf 778319) (lf 778319)) (node (lf 14093884496544902398014) (lf 9002857878166480322602) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123708011454617) (lf 9371846788543219826704) (lf 123708011454617) (lf 123708011454617)) (node (lf 869298094524989600) (lf 9371954912317672259668) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 66527500755017) (lf 97865930522636) (lf 66527500755017) (lf 66527500755017)) (lf 3309881))) (node (node (node (lf 79791760605869320014209028) (lf 3359103) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 4093992973) (lf 1008898681950502940) (lf 4093992973) (lf 4093992973)) (node (lf 1974473) (lf 1826976) (lf 1974473) (lf 1974473)) (node (lf 62129856913457) (lf 792724804620124198) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1224988445433233416) (lf 954855490918711336) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1080969475564830864) (lf 9298023791147809767454) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101272277) (lf 1071986467847127148) (lf 15101272277) (lf 15101272277)) (node (lf 66528440393785) (lf 6936768495413189017636) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 101715631349911) (lf 7379382255796850196496) (lf 101715631349911) (lf 101715631349911)) (node (lf 1126004373065187498) (lf 138553498501216) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 843877) (lf 78074720927756) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 103365904662576) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 864774695634042904) (lf 1351717) (lf 1351717)) (node (lf 6912860231) (lf 1004393985495842824) (lf 6912860231) (lf 6912860231)) (node (lf 128108608430249) (lf 129751768203276) (lf 128108608430249) (lf 128108608430249)) (lf 3424585))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 155653) (lf 155653)) (node (lf 6912548903) (lf 1143997876691763224) (lf 6912548903) (lf 6912548903)) (node (lf 8486430125394151096454) (lf 1062965519663857672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 81373390077966) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110512261111943) (lf 3506559) (lf 110512261111943) (lf 110512261111943)) (node (lf 7315267621) (lf 12885426204) (lf 7315267621) (lf 7315267621)) (node (lf 16175079625) (lf 1004399484933111844) (lf 16175079625) (lf 16175079625)) (node (lf 1657386792662138928) (lf 1062940782262845478) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 88520417992845) (lf 14227767331) (lf 88520417992845) (lf 88520417992845)) (node (lf 1378164161560985618) (lf 9298086841542593069086) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 16711950553) (lf 15973638254) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543862660726840) (lf 6936777502612443775012) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6789122479188201341064) (lf 9297843639466133225488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 8707529812508821061644) (lf 1876163) (lf 1876163)) (node (lf 3195149) (lf 127555160834096) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 136349643374616) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262138234951729288) (lf 1044951121422778380) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 8560136005003482988558) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 1134996725959720976) (lf 2885787659) (lf 2885787659)) (node (lf 7449485351) (lf 1144019866924613660) (lf 7449485351) (lf 7449485351)) (node (lf 134704738771141) (lf 950362886608748582) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 855780696961564720) (lf 16846315699) (lf 16846315699))) (node (node (lf 11879587985) (lf 16912449571) (lf 11879587985) (lf 11879587985)) (node (lf 16443187365) (lf 7379562412976084877352) (lf 16443187365) (lf 16443187365)) (node (lf 1827037) (lf 801728703729385480) (lf 1827037) (lf 1827037)) (node (lf 17114833147) (lf 7010555472807673069606) (lf 17114833147) (lf 17114833147))) (node (node (lf 10478020865789331144716) (lf 9371657637358869921808) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140200686117023) (lf 9371900858127027437632) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852564549) (lf 6125057699778824273932) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 8781505966376422457404) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222823) (lf 9150512885654113337368) (lf 101716705222823) (lf 101716705222823)) (node (lf 1810573) (lf 950363984509779982) (lf 1810573) (lf 1810573)) (node (lf 16175177957) (lf 91269397528596) (lf 16175177957) (lf 16175177957))) (node (node (lf 79174300680324) (lf 1144021517937393688) (lf 79174300680324) (lf 79174300680324)) (node (lf 532529) (lf 1144030862041055260) (lf 532529) (lf 532529)) (node (lf 103367511432038938879508502) (lf 1062965522348212272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549875) (lf 1098981673909780540) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295408787) (lf 1116998271643877440) (lf 14295408787) (lf 14295408787)) (node (lf 66524279021593) (lf 113262583201856) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510321693) (lf 6494001586253917896712) (lf 6510321693) (lf 6510321693)) (node (lf 14020088509751603462204) (lf 8707655929791062081578) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 8191210140627843104910) (lf 139647641436176) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691389089) (lf 9372081006510169096264) (lf 106115691389089) (lf 106115691389089)) (node (lf 16577798375) (lf 8707628891700623392780) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 130857722298476) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 864777994168942620) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8781650092016033906830) (lf 122606956314666) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 130851816718356) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7600770206283894702214) (lf 10940039198) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62126769446953) (lf 116558836432926) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 1071972722408276028) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 6936723459416915230756) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671546503) (lf 1144030864524427348) (lf 10671546503) (lf 10671546503)) (node (lf 12819341483) (lf 131955220676686) (lf 12819341483) (lf 12819341483)) (node (lf 2089183) (lf 101164197019656) (lf 2089183) (lf 2089183)) (node (lf 1148555360443547838) (lf 129753781469226) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1008911880453079184) (lf 9150593946049359642640) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 9372026976508780085344) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 8560136003903971360780) (lf 66528037642281) (lf 66528037642281)) (lf 3473729)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 9150296712871999160344) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259986953) (lf 116009215295500) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 792721504877281294) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 92919001391241) (lf 89619861569552) (lf 92919001391241) (lf 92919001391241)) (node (lf 4093943821) (lf 15033171996) (lf 4093943821) (lf 4093943821)) (node (lf 1080987069697294480) (lf 1004406082002976804) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 132507192107185) (lf 801734202898137130) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9731956873) (lf 15033172003) (lf 9731956873) (lf 9731956873)) (node (lf 12416606373) (lf 9372026940224896368670) (lf 12416606373) (lf 12416606373)) (node (lf 16711884953) (lf 6051162634893771505672) (lf 16711884953) (lf 16711884953)) (node (lf 1121531563521933496) (lf 101166076067876) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7969822190145161576584) (lf 9663905808) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 7822320312737077985344) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 765699906978791436) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 134152230699056) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 7600923333064909127704) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925323) (lf 1071979316256817164) (lf 1925323) (lf 1925323)) (node (lf 16040943787) (lf 130851414065166) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 10200834072) (lf 11476770955) (lf 11476770955)) (node (lf 4228210727) (lf 1117002666804314140) (lf 4228210727) (lf 4228210727)) (node (lf 9003002018649834406036) (lf 14161330214) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415253) (lf 11812470832) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10403094675) (lf 17046683683) (lf 10403094675) (lf 10403094675)) (node (lf 16443220117) (lf 9371810772940340330536) (lf 16443220117) (lf 16443220117)) (node (lf 2056415) (lf 1062937482117349384) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 6936804525309719674918) (lf 17114816755) (lf 17114816755))) (node (node (lf 10478164998020038557708) (lf 7822176171160722800656) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738356260921) (lf 9150666030031676768320) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241445) (lf 6789140486433576091660) (lf 15638241445) (lf 15638241445)) (node (lf 3391773) (lf 107764756545596) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3195253) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 9150539907251877609496) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906611341) (lf 14966439950) (lf 15906611341) (lf 15906611341)) (node (lf 1957999) (lf 6936768486617095995412) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 107215269134364) (lf 5301739535) (lf 5301739535)) (node (lf 3288670225) (lf 1117024657037197340) (lf 3288670225) (lf 3288670225)) (node (lf 2023641) (lf 14966718512) (lf 2023641) (lf 2023641)) (node (lf 16980582645) (lf 13154648132) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295408773) (lf 1144019869408149568) (lf 14295408773) (lf 14295408773)) (node (lf 12953526441) (lf 136352327729216) (lf 12953526441) (lf 12953526441)) (node (lf 15101305045) (lf 8707610875103090622472) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054572732) (lf 97867943788586) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 106113677910169) (lf 9150449830861283524624) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557105825) (lf 9371954909019137376334) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040911047) (lf 6936768482219049484300) (lf 16040911047) (lf 16040911047)) (lf 3326247))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288686629) (lf 1008893184392282140) (lf 3288686629) (lf 3288686629)) (node (lf 1695889) (lf 122608164274236) (lf 1695889) (lf 1695889)) (node (lf 1080995317913796814) (lf 828752502127525924) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927828394254614662) (lf 900827138461597726) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132503030800529) (lf 138549069316126) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973385241) (lf 14966816828) (lf 5973385241) (lf 5973385241)) (node (lf 16712130803) (lf 6494019616045590200356) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 1135030264486920288) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819259547) (lf 123159530176596) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401457348696) (lf 107761266884616) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162371) (lf 101166881374256) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 9298276037806919712880) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807751488355205487820840) (lf 8707718963693170966540) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 9150341748868272947224) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527523827993837576) (lf 1004393985764278284) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9150666052579047833768) (lf 1062937482520002574) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 6198790635083801870468) (lf 9664225296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11068316686594471133196) (lf 17046683676) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 1728707) (lf 1062965521542905892) (lf 1728707) (lf 1728707)) (node (lf 16175177961) (lf 882798996190953514) (lf 16175177961) (lf 16175177961))) (node (node (lf 97316510998665) (lf 16107044899) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443220147) (lf 105564391079976) (lf 16443220147) (lf 16443220147)) (node (lf 761883) (lf 8781289765007005958152) (lf 761883) (lf 761883)) (node (lf 1121530463204868280) (lf 103365099356196) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1946378259) (lf 1080943082922541072) (lf 1946378259) (lf 1946378259)) (node (lf 16980123837) (lf 8265069192104676802624) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 846764700271607820) (lf 1990851) (lf 1990851)) (node (lf 3424531) (lf 8707709980683172020280) (lf 3424531) (lf 3424531)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061833) (lf 9150449835259330035736) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663117) (lf 950340894765252622) (lf 1663117) (lf 1663117)) (node (lf 1941613) (lf 792721505279934484) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 864780748853870616) (lf 11476885643) (lf 11476885643)) (node (lf 7449600043) (lf 1008919572671741980) (lf 7449600043) (lf 7449600043)) (node (lf 729159) (lf 1071979318270083114) (lf 729159) (lf 729159)) (node (lf 68727329300565) (lf 855785095008075832) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15944596496403) (lf 900825489529700416) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098981675520901268) (lf 9150539916047970631720) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1728667) (lf 6125057697579801018376) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 103365233573926) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399822) (lf 105562780467216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 8265096218100487585864) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 90169349013516) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 129754989428796) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3211639) (lf 1543626759) (lf 1543626759)) (node (lf 128104447385737) (lf 9371954879332323426328) (lf 128104447385737) (lf 128104447385737)) (node (lf 12322920488879339946054) (lf 1062965520469164052) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8523735147) (lf 7010609506107596963860) (lf 8523735147) (lf 8523735147))) (node (node (lf 87420906365067) (lf 123158389325852) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703057) (lf 1144050653250650140) (lf 7583703057) (lf 7583703057)) (node (lf 1728663) (lf 1044951124375568440) (lf 1728663) (lf 1728663)) (node (lf 139104664461525) (lf 1071986464424575084) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080579607) (lf 1135017068199903304) (lf 2080579607) (lf 2080579607)) (node (lf 16711622825) (lf 116561655005256) (lf 16711622825) (lf 16711622825)) (node (lf 16980353237) (lf 6789194527430081380360) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 7231970447087142141994) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454623) (lf 7822320286348798918672) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194305118368) (lf 8855446078252865290324) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9076870068535266164902) (lf 9002803818478277361676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178809))) (node (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4093992997) (lf 1144001175226662940) (lf 4093992997) (lf 4093992997)) (node (lf 15101190289) (lf 129756533358700) (lf 15101190289) (lf 15101190289)) (node (lf 1974385) (lf 1098968479770247204) (lf 1974385) (lf 1974385))) (node (node (lf 26939175854089) (lf 1135014319085289502) (lf 26939175854089) (lf 26939175854089)) (node (lf 131953274978448) (lf 7822284265248361283614) (lf 131953274978448) (lf 131953274978448)) (node (lf 8120901705) (lf 1062977069569114216) (lf 8120901705) (lf 8120901705)) (node (lf 17114783975) (lf 8707628904894762926116) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988168) (lf 1144052856904466556) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12013887643) (lf 139652204838996) (lf 12013887643) (lf 12013887643)) (node (lf 15101304993) (lf 9003083039456151584776) (lf 15101304993) (lf 15101304993)) (node (lf 3326211) (lf 8707709976285125509168) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 711652306021744664) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 116009215262728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205353373736) (lf 8707908114877520871436) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3293509)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 31339370061863) (lf 113259898847256) (lf 31339370061863) (lf 31339370061863)) (node (lf 15638012101) (lf 1004406080392364044) (lf 15638012101) (lf 15638012101)) (node (lf 7315742763) (lf 6936768483318561112078) (lf 7315742763) (lf 7315742763))) (node (node (lf 7379454317793767399558) (lf 900827137522073616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3288686607) (lf 1008911876090232860) (lf 3288686607) (lf 3288686607)) (node (lf 64327135043605) (lf 1098994318561935396) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 11409817642) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456909) (lf 16643981347) (lf 11879456909) (lf 11879456909)) (node (lf 12685090981) (lf 131952670539816) (lf 12685090981) (lf 12685090981)) (node (lf 1007691) (lf 738678308946083848) (lf 1007691) (lf 1007691)) (node (lf 8389615723) (lf 130852890460196) (lf 8389615723) (lf 8389615723))) (node (node (lf 1302683) (lf 86871082516496) (lf 1302683) (lf 1302683)) (node (lf 69823350956063) (lf 9371873836529263165504) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047258181) (lf 1062937482385784844) (lf 7047258181) (lf 7047258181)) (node (lf 3326229) (lf 129754720993336) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824421) (lf 8265042148516679974936) (lf 97318121824421) (lf 97318121824421)) (node (lf 1810629) (lf 1004392886386851854) (lf 1810629) (lf 1810629)) (node (lf 139104396091627) (lf 1062937482922655764) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 15944059559947) (lf 1008895936929988632) (lf 15944059559947) (lf 15944059559947)) (node (lf 7449403407) (lf 1008922871206674460) (lf 7449403407) (lf 7449403407)) (node (lf 778263) (lf 950360688256548912) (lf 778263) (lf 778263)) (node (lf 13724936103172250566740) (lf 855787294031331388) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 46731190509573) (lf 954870336271843392) (lf 46731190509573) (lf 46731190509573)) (node (lf 1515577) (lf 9150666016837537234984) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 6936714436824497684488) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347548) (lf 6789194546121779052586) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014166282395) (lf 123154966773776) (lf 105014166282395) (lf 105014166282395)) (node (lf 1441187619047669808) (lf 9150593976835685220424) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449944167) (lf 6789167508031340363788) (lf 7449944167) (lf 7449944167)) (node (lf 3473695) (lf 130855037943876) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034123428) (lf 9298275989428408090648) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644899552838074382) (lf 14966489108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 9002893894868871446548) (lf 8523735119) (lf 8523735119))) (node (node (lf 113810124972175) (lf 138551552344092) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362477585) (lf 9297915704756752678942) (lf 4362477585) (lf 4362477585)) (node (lf 2023623) (lf 950367286131720252) (lf 2023623) (lf 2023623)) (node (lf 9298276040563618513108) (lf 16375873652) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10268893331) (lf 1080980471888609364) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184537) (lf 138551887888456) (lf 136902151184537) (lf 136902151184537)) (node (lf 1040479) (lf 97865662087176) (lf 1040479) (lf 1040479)) (node (lf 14093884496544365527102) (lf 103365502009386) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123708011454609) (lf 8265069165716397735952) (lf 123708011454609) (lf 123708011454609)) (node (lf 565315) (lf 9372026969911710318676) (lf 565315) (lf 565315)) (node (lf 57731273269289) (lf 8707691942095406694412) (lf 57731273269289) (lf 57731273269289)) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 7315365931) (lf 1080956277062172700) (lf 7315365931) (lf 7315365931)) (node (lf 1646737) (lf 950350791846445092) (lf 1646737) (lf 1646737)) (node (lf 62129722695729) (lf 801732003874881574) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1225005488064806924) (lf 12886237248) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1466419) (lf 9371810767442782191646) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 1071986468652433516) (lf 14564368585) (lf 14564368585)) (node (lf 66528306077753) (lf 7010555471708161441828) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520954912905) (lf 7600743184681767469072) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004373065187482) (lf 139653010145376) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 942183) (lf 720657313635139596) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 104465416306736) (lf 3178761) (lf 3178761))) (node (node (lf 10773348921001831055364) (lf 954846689523630104) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893181639) (lf 950360685572194312) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803301) (lf 130851279847436) (lf 136905372803301) (lf 136905372803301)) (lf 3457353))))) (node (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 10847144904496058220550) (lf 86871619387416) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 14161084424) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 738678309348737038) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 84122371432581) (lf 3539327) (lf 84122371432581) (lf 84122371432581)) (node (lf 4094042125) (lf 13422362652) (lf 4094042125) (lf 4094042125)) (node (lf 15101141137) (lf 950357388916310052) (lf 15101141137) (lf 15101141137)) (node (lf 1657386792527921200) (lf 1098969579281874982) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 97316511015053) (lf 14228414548) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466515) (lf 9371873817837565493278) (lf 1466515) (lf 1466515)) (node (lf 15101272217) (lf 16376291444) (lf 15101272217) (lf 15101272217)) (node (lf 13872496542763149099064) (lf 6936804524210208047140) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7969714099905612644488) (lf 9371630615761105649680) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362575901) (lf 139654620758136) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 81373255860236) (lf 1876131) (lf 1876131)) (node (lf 3244301) (lf 9003074054247129382960) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 138548666662936) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 1062965519932293132) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 103363622961166) (lf 15906726059) (lf 15906726059))) (node (node (lf 1812062219) (lf 1135014318145765392) (lf 1812062219) (lf 1812062219)) (node (lf 4228259855) (lf 954873077803057180) (lf 4228259855) (lf 4228259855)) (node (lf 134704470204565) (lf 1044957720237375526) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 1062946279820984368) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6493974569610265067656) (lf 16912769148) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16443187349) (lf 7600923341861002149928) (lf 16443187349) (lf 16443187349)) (node (lf 1810643) (lf 828750301493657608) (lf 1810643) (lf 1810643)) (node (lf 16980599027) (lf 8560081975002093977638) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164980977407000588) (lf 92368640737296) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325151) (lf 8855446067257749012544) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 6272631652368769122316) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 9002866895261339729980) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 9371873814539030609944) (lf 97318121824393) (lf 97318121824393)) (node (lf 1941645) (lf 1004407180038225934) (lf 1941645) (lf 1941645)) (node (lf 16980517101) (lf 6494019607249497178132) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 1335324) (lf 1171471) (lf 1171471)) (node (lf 401425) (lf 1080987063388209180) (lf 401425) (lf 401425)) (node (lf 1777875) (lf 1062972119417978928) (lf 1777875) (lf 1777875)) (node (lf 16443662549) (lf 12617777212) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268876933) (lf 1116999922857476160) (lf 10268876933) (lf 10268876933)) (node (lf 1405158271937216536) (lf 116561118134336) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 8389369941) (lf 6789149491433807593480) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245805) (lf 9002803834970951778346) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627843072142) (lf 7379562399781945344016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691323553) (lf 8855392031758801862734) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638257863) (lf 9002776796880513089548) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 134156257230956) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3187075) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400875) (lf 900806791724777500) (lf 1400875) (lf 1400875)) (node (lf 1695945) (lf 116010289201200) (lf 1695945) (lf 1695945)) (node (lf 140203773452495) (lf 747687708834709540) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 927820697673220230) (lf 10603749406) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62126769446929) (lf 123155906297886) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288981) (lf 1071979319478042684) (lf 6510288981) (lf 6510288981)) (node (lf 8523800691) (lf 8560036937906308562980) (lf 8523800691) (lf 8523800691))) (node (node (lf 711652314142883974) (lf 1144030866671910996) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12685041835) (lf 136353267253326) (lf 12685041835) (lf 12685041835)) (node (lf 1826975) (lf 8560136001704948105224) (lf 1826975) (lf 1826975)) (node (lf 1148555359906676926) (lf 130853293113386) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8265006124671624741008) (lf 9298167898639304491024) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 46734143692805) (lf 9298276029010826690656) (lf 46734143692805) (lf 46734143692805)) (node (lf 62129453998121) (lf 8707709956493916209164) (lf 62129453998121) (lf 62129453998121)) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 92369177608216) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 122606285062156) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063144) (lf 828750301896310798) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 110511187435657) (lf 107212047613968) (lf 110511187435657) (lf 110511187435657)) (node (lf 7315365925) (lf 16107044892) (lf 7315365925) (lf 7315365925)) (node (lf 696403) (lf 950367284521107492) (lf 696403) (lf 696403)) (node (lf 16175194345) (lf 828755800662409258) (lf 16175194345) (lf 16175194345))) (node (node (lf 97317584773263) (lf 15033720928) (lf 97317584773263) (lf 97317584773263)) (node (lf 16443187379) (lf 9298275992726942973982) (lf 16443187379) (lf 16443187379)) (node (lf 9150593986187708924056) (lf 8707493781512778776584) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1121531563521802424) (lf 7010609514903689986084) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7969822190145161560200) (lf 864770297587531792) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1581245) (lf 8855337980866691924032) (lf 1581245) (lf 1581245)) (node (lf 1990891) (lf 792721504743063564) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 103366038880306) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 7822284261949826400280) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663115) (lf 1098994316951322636) (lf 1663115) (lf 1663115)) (node (lf 16846250155) (lf 738678309751390228) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 10939990040) (lf 13624254603) (lf 13624254603)) (node (lf 2886000655) (lf 1135017065582231580) (lf 2886000655) (lf 2886000655)) (node (lf 9002984002601856041108) (lf 1004399485335765034) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867109) (lf 1044932980823097394) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013707411) (lf 17046986878) (lf 12013707411) (lf 12013707411)) (node (lf 16443023509) (lf 7822320299542938452008) (lf 16443023509) (lf 16443023509)) (node (lf 1826971) (lf 1071944681372106760) (lf 1826971) (lf 1826971)) (node (lf 17114816747) (lf 8560118003799113007142) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 8855193839290336739344) (lf 1302559) (lf 1302559)) (node (lf 35738356260913) (lf 9298239982621621616704) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443613413) (lf 6936714439023520940044) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 8781695117560772362300) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3277173) (lf 1105927) (lf 1105927)) (node (lf 128104984289445) (lf 8855446045267516456984) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062970471896088716) (lf 950349691261059092) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 69826572574799) (lf 8707655917696434176020) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080497675) (lf 109964249595932) (lf 2080497675) (lf 2080497675)) (node (lf 7583703081) (lf 1135039055815114780) (lf 7583703081) (lf 7583703081)) (node (lf 1777815) (lf 950362887414054962) (lf 1777815) (lf 1777815)) (node (lf 136905641205973) (lf 1062977066146562152) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954846693886673028) (lf 1144021520621748288) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953526425) (lf 138551351017536) (lf 12953526425) (lf 12953526425)) (node (lf 1843421) (lf 91268592222216) (lf 1843421) (lf 1843421)) (node (lf 1139548160517701820) (lf 6936804527508742930474) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 123705863954585) (lf 9298023783451228373008) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 9298239990318203011150) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911015) (lf 7231916387398939181068) (lf 16040911015) (lf 16040911015)) (lf 3391789))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094042155) (lf 1080950779503951900) (lf 4094042155) (lf 4094042155)) (node (lf 15101190345) (lf 122608298491966) (lf 15101190345) (lf 15101190345)) (node (lf 1144046262788374734) (lf 846766900637040676) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1187857) (lf 954870333990141982) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 139648580960286) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288969) (lf 14966833214) (lf 6510288969) (lf 6510288969)) (node (lf 17114800375) (lf 6567806592340562624548) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330428896601853558792) (lf 1144037463741677664) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16845889715) (lf 131955623329876) (lf 16845889715) (lf 16845889715)) (node (lf 1585320401457348696) (lf 8707908112678497615880) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 7010609521500759752752) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 9372026932528314974224) (lf 352291) (lf 352291)) (node (lf 14295834821) (lf 9372081028500401651824) (lf 14295834821) (lf 14295834821)) (node (lf 108807456308923179341512744) (lf 104463000387596) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 9297915701458217795608) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098123534344) (lf 950356287794053132) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9150666052578913616040) (lf 1071944681774759950) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7379382255801213173892) (lf 13087408144) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532865974057385996) (lf 900825483422728220) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1990867) (lf 1062972118612672548) (lf 1990867) (lf 1990867)) (node (lf 132507057856689) (lf 1044928582776586282) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731940489) (lf 16107462768) (lf 9731940489) (lf 9731940489)) (node (lf 12013838485) (lf 109962437656616) (lf 12013838485) (lf 12013838485)) (node (lf 680011) (lf 78074452492296) (lf 680011) (lf 680011)) (node (lf 2056315) (lf 8707718976887310499876) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 1116971880478375952) (lf 1946378251) (lf 1946378251)) (node (lf 1564735) (lf 8855365002464456196160) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 855771899526365196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 103366441533496) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 57728186064937) (lf 9298023787849274884120) (lf 57728186064937) (lf 57728186064937)) (node (lf 15906463941) (lf 116009215311886) (lf 15906463941) (lf 15906463941)) (node (lf 68727060930667) (lf 828750302298963988) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624500363) (lf 878307490654584856) (lf 13624500363) (lf 13624500363)) (node (lf 7449436175) (lf 1080977167783411740) (lf 7449436175) (lf 7449436175)) (node (lf 974937) (lf 14161362986) (lf 974937) (lf 974937)) (node (lf 13724936103172250681444) (lf 1044936279357980728) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 46731190509587) (lf 900827140743299136) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098979476094877844) (lf 8855446054063609479208) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 2056395) (lf 6272631650169745866760) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 104464745218086) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777367054) (lf 109960827043856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11806208975238779568176) (lf 9150539933640156676168) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 91268860657676) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 130854501072956) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 9150666008041444212760) (lf 101716705222793) (lf 101716705222793)) (node (lf 12322848423038629232654) (lf 1071972719723921428) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449960527) (lf 8707709960891962720276) (lf 7449960527) (lf 7449960527))) (node (node (lf 113809185431691) (lf 131954482479132) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362477609) (lf 1144052852273938460) (lf 4362477609) (lf 4362477609)) (node (lf 1827015) (lf 1062965522885083192) (lf 1827015) (lf 1827015)) (node (lf 16980549861) (lf 1099008062188847212) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910023) (lf 1135017070347386952) (lf 1677910023) (lf 1677910023)) (node (lf 16711622809) (lf 123158724870216) (lf 16711622809) (lf 16711622809)) (node (lf 2072797) (lf 7010555456314998652936) (lf 2072797) (lf 2072797)) (node (lf 69827243729007) (lf 8560136020396645777450) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 106113677861009) (lf 9150485859658302554128) (lf 106113677861009) (lf 106113677861009)) (node (lf 869299194305052832) (lf 9150593983432754987092) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1908841) (lf 96766418878476) (lf 1908841) (lf 1908841)) (lf 3211577))) (node (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2885984269) (lf 11274616860) (lf 2885984269) (lf 2885984269)) (node (lf 16174932113) (lf 129757338665068) (lf 16174932113) (lf 16174932113)) (node (lf 62129856946281) (lf 11007164452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175837705) (lf 1144021518340046878) (lf 26939175837705) (lf 26939175837705)) (node (lf 131954281685136) (lf 8855301933377975222302) (lf 131954281685136) (lf 131954281685136)) (node (lf 5973286937) (lf 15570985064) (lf 5973286937) (lf 5973286937)) (node (lf 1144050661371822310) (lf 93469494558756) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 10330573028832560971784) (lf 83572547584016) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16845791403) (lf 131956428636256) (lf 16845791403) (lf 16845791403)) (node (lf 15101272225) (lf 134149546344456) (lf 15101272225) (lf 15101272225)) (node (lf 3350935) (lf 8781496952580097933360) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 756688302966538264) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 950349690455752712) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 127552744914956) (lf 136905372803303) (lf 136905372803303)) (lf 3342661)))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 116558433779736) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 950363984375562252) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255299691) (lf 8781442890692871716878) (lf 8255299691) (lf 8255299691))) (node (node (lf 7379454317793767399556) (lf 1008913528579162128) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7449485355) (lf 1080969471201902620) (lf 7449485355) (lf 7449485355)) (node (lf 102762974726248130400632900) (lf 14161313828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 801737501433020464) (lf 7852679219) (lf 7852679219))) (node (node (lf 97317584773257) (lf 16644333688) (lf 97317584773257) (lf 97317584773257)) (node (lf 12685090965) (lf 136350717116456) (lf 12685090965) (lf 12685090965)) (node (lf 614427) (lf 747685508200841224) (lf 614427) (lf 614427)) (node (lf 8523833459) (lf 93469628776486) (lf 8523833459) (lf 8523833459))) (node (node (lf 1269907) (lf 7084261372214724771856) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 8265096213702441074752) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 1071944681640542220) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 134152767569976) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 9150485864056349065240) (lf 101716168335525) (lf 101716168335525)) (node (lf 1941701) (lf 1004393985898496014) (lf 1941701) (lf 1941701)) (node (lf 16175177963) (lf 1098966279941685268) (lf 16175177963) (lf 16175177963))) (node (node (lf 15944059559941) (lf 1080971123154092056) (lf 15944059559941) (lf 15944059559941)) (node (lf 7449600015) (lf 1080980466318344220) (lf 7449600015) (lf 7449600015)) (node (lf 974919) (lf 950362887279837232) (lf 974919) (lf 974919)) (node (lf 139104933028083) (lf 882808891795603516) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182728842672787832836) (lf 1008913531800387648) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953443865) (lf 9298239969427482083368) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 8560027915313891016712) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 6936768498711723900970) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014166282383) (lf 131951059927056) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187618913452080) (lf 9298239987019668127816) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047274535) (lf 6936741460621285212172) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 129757942218856) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 8560081976655523119240) (lf 9372062965723380514840) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16040714439) (lf 116009483894820) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735787) (lf 9003056024455457079316) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113810124955787) (lf 139651063988252) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583834161) (lf 105563719991326) (lf 7583834161) (lf 7583834161)) (node (lf 1630359) (lf 1044951124644003900) (lf 1630359) (lf 1630359)) (node (lf 2023543) (lf 6272640672762163413028) (lf 2023543) (lf 2023543))) (node (node (lf 10671562903) (lf 1117009268907638868) (lf 10671562903) (lf 10671562903)) (node (lf 136901614182553) (lf 139651399532616) (lf 136901614182553) (lf 136901614182553)) (node (lf 778271) (lf 6936804508817045258248) (lf 778271) (lf 778271)) (node (lf 14093884494345342271550) (lf 104465013653546) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 864779649745617040) (lf 9150512881256066826256) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1614019) (lf 9298276022413756923988) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 101164465455116) (lf 66528037642341) (lf 66528037642341)) (lf 3375425))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315218445) (lf 1116985074618007580) (lf 7315218445) (lf 7315218445)) (node (lf 1974497) (lf 1004393987374891044) (lf 1974497) (lf 1974497)) (node (lf 1657386792662171752) (lf 828753601639153702) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1225005488064806920) (lf 13087801408) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 168228701880338) (lf 9298059819944828796958) (lf 168228701880338) (lf 168228701880338)) (node (lf 16711885013) (lf 1099008065611399276) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164312) (lf 8560081973902582349860) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 101715631349897) (lf 7822104113566684741648) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004373065121946) (lf 136355548954736) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 106994141370981130044981282) (lf 6272559594774731063308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 8707746005082144538672) (lf 3211529) (lf 3211529))) (node (node (lf 11342749829) (lf 1080947480969052184) (lf 11342749829) (lf 11342749829)) (node (lf 13490512007) (lf 950362884595482632) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388457) (lf 134149814779916) (lf 132506789388457) (lf 132506789388457)) (lf 3490121))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92370185240710) (lf 7600770210677578252312) (lf 92370185240710) (lf 92370185240710)) (node (lf 57729259987013) (lf 1004380791624548364) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 747685508603494414) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 92918464454789) (lf 139651063988259) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315365937) (lf 13825064988) (lf 7315365937) (lf 7315365937)) (node (lf 16174882961) (lf 950360687451242532) (lf 16174882961) (lf 16174882961)) (node (lf 132507192107241) (lf 11141382182) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520417992841) (lf 14227767363) (lf 88520417992841) (lf 88520417992841)) (node (lf 1990835) (lf 9298113863140357341214) (lf 1990835) (lf 1990835)) (node (lf 16711885001) (lf 16376389748) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238713) (lf 8560118002699601379364) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7969822190145161576596) (lf 711647907975233552) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389140541) (lf 139654889193596) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 738678309214519308) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 129754184122416) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 139648178307096) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302214667) (lf 1062972117002059788) (lf 5302214667) (lf 5302214667)) (node (lf 16846282987) (lf 8707908115977032499214) (lf 16846282987) (lf 16846282987))) (node (node (lf 9597722763) (lf 1144021517400522768) (lf 9597722763) (lf 9597722763)) (node (lf 7449600049) (lf 1008916274136809500) (lf 7449600049) (lf 7449600049)) (node (lf 9003002018649834406084) (lf 1062965521677123622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 1071953479075741744) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 16912449603) (lf 3422724115) (lf 3422724115)) (node (lf 12684927125) (lf 8855301938875533361192) (lf 12684927125) (lf 12684927125)) (node (lf 2056413) (lf 846764700003172360) (lf 2056413) (lf 2056413)) (node (lf 16980599019) (lf 96768163708966) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164998020038606868) (lf 7084306408210998558736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139650863194270) (lf 9298167925027583557696) (lf 139650863194270) (lf 139650863194270)) (node (lf 16443580645) (lf 6493992581253686394892) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 104466221613116) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289447) (lf 8265096191712208519192) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906611397) (lf 1062965520066510862) (lf 15906611397) (lf 15906611397)) (node (lf 16980484325) (lf 6936741465019331723284) (lf 16980484325) (lf 16980484325))) (node (node (lf 2080514063) (lf 1597468) (lf 2080514063) (lf 2080514063)) (node (lf 925745) (lf 1135030259721961500) (lf 925745) (lf 925745)) (node (lf 1827033) (lf 1098994319367241776) (lf 1827033) (lf 1827033)) (node (lf 139104933028069) (lf 12751994942) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117108257235077) (lf 1135012670153392192) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405189058732695576) (lf 123158187999296) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 6241820701) (lf 6936723444023752441864) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054703836) (lf 96768432144426) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191210140077751713934) (lf 7600923328666862616592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557171377) (lf 9150539936938691559502) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257831) (lf 93467883945996) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 134156391448686) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271621) (lf 3195259) (lf 13745036271621) (lf 13745036271621)) (node (lf 15771984011) (lf 927828389891653660) (lf 15771984011) (lf 15771984011)) (node (lf 1843407) (lf 122607358967856) (lf 1843407) (lf 1843407)) (node (lf 9372026984762366017742) (lf 765702107344224292) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 927828394321764490) (lf 13087522846) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 106114751733905) (lf 131951999451166) (lf 106114751733905) (lf 106114751733905)) (node (lf 5973385289) (lf 1098994320172548156) (lf 5973385289) (lf 5973385289)) (node (lf 8523800679) (lf 8707610890496253411364) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 1080987068958376032) (lf 1253401) (lf 1253401)) (node (lf 16845873323) (lf 138552290541646) (lf 16845873323) (lf 16845873323)) (node (lf 1843297) (lf 9002857859474782650376) (lf 1843297) (lf 1843297)) (node (lf 1148553160883421374) (lf 134151828045866) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1008911880453030032) (lf 9371954874934276915216) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 11953940559313576148996) (lf 9372063005305799114848) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500509225) (lf 9002857861673805905932) (lf 66527500509225) (lf 66527500509225)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 126455045701766) (lf 7379454317788934766616) (lf 126455045701766) (lf 126455045701766)) (node (lf 12101532535098123534404) (lf 950349690724188172) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8855486620552901755048) (lf 846764700405825550) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110512261177481) (lf 9663963152) (lf 110512261177481) (lf 110512261177481)) (node (lf 7315169293) (lf 16643981340) (lf 7315169293) (lf 7315169293)) (node (lf 679955) (lf 1044951123033391140) (lf 679955) (lf 679955)) (node (lf 132507192074417) (lf 846770199171924010) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715087) (lf 15033172035) (lf 10805715087) (lf 10805715087)) (node (lf 12685041829) (lf 9372062969021915398174) (lf 12685041829) (lf 12685041829)) (node (lf 761931) (lf 76974940848136) (lf 761931) (lf 761931)) (node (lf 9187586568371679461560) (lf 8560136017098110894116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269787) (lf 900799095143366672) (lf 1269787) (lf 1269787)) (node (lf 16980123837) (lf 9298059838636526469184) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 801728703997820940) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 127555295051826) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 8265006119719660945432) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772278987) (lf 14161117196) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 747685509006147604) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403045515) (lf 10201096216) (lf 10403045515) (lf 10403045515)) (node (lf 7449436199) (lf 1144024264971190300) (lf 7449436199) (lf 7449436199)) (node (lf 9003002017000365523092) (lf 1004406082405629994) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 11946688562) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 17046683715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846777896962130068) (lf 9150485872852442087464) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1728715) (lf 1098966279136378888) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 8707691956389057855526) (lf 2089211) (lf 2089211))) (node (node (lf 10551960965571011592206) (lf 9150341744470226436112) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356228145) (lf 9372026958916594040896) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906676933) (lf 7010501415318493364236) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 127555966140476) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3309941) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 9150593950447406153752) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 950362885400789012) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 96766955749396) (lf 8523751535) (lf 8523751535))) (node (node (lf 2080497671) (lf 116559171977244) (lf 2080497671) (lf 2080497671)) (node (lf 4362477585) (lf 1144046255204073500) (lf 4362477585) (lf 4362477585)) (node (lf 1728711) (lf 1062965522482430002) (lf 1728711) (lf 1728711)) (node (lf 16712114405) (lf 1099005863165591656) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 954873085252239432) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 139650862661696) (lf 16711688377) (lf 16711688377)) (node (lf 16980386013) (lf 8560054936911655288840) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 8707691958588081111082) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 106113677910161) (lf 9371810759746200797200) (lf 106113677910161) (lf 106113677910161)) (node (lf 7121298999747529801888) (lf 9372062995410194464846) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16577781927) (lf 8560081960708442816524) (lf 16577781927) (lf 16577781927)) (lf 3457325))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288686605) (lf 1116979577059786780) (lf 3288686605) (lf 3288686605)) (node (lf 13893181585) (lf 116011631378500) (lf 13893181585) (lf 13893181585)) (node (lf 1144046262788341966) (lf 1044925284241702948) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9346855575561) (lf 1080971123556745246) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564995911824) (lf 7379562407478526738462) (lf 105564995911824) (lf 105564995911824)) (node (lf 8120967257) (lf 1062965523690389572) (lf 8120967257) (lf 8120967257)) (node (lf 16712130791) (lf 6789167521225479897124) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573011789929414664) (lf 1135039060579942512) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819194011) (lf 136353669906516) (lf 12819194011) (lf 12819194011)) (node (lf 193520556818524) (lf 127552476479496) (lf 193520556818524) (lf 193520556818524)) (node (lf 3260675) (lf 7231970450385677025328) (lf 3260675) (lf 3260675))) (node (node (lf 417827) (lf 9372062961325334003728) (lf 417827) (lf 417827)) (node (lf 15369674949) (lf 9372081032898448162936) (lf 15369674949) (lf 15369674949)) (node (lf 108807751456828358694338600) (lf 8707745985290935238668) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 105563317338136) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098123517960) (lf 1004399483322499084) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449976939) (lf 10738581518) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454313395251101828) (lf 864780748316999696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288686631) (lf 927847081589604380) (lf 3288686631) (lf 3288686631)) (node (lf 1728659) (lf 1071972720797663268) (lf 1728659) (lf 1728659)) (node (lf 16175177905) (lf 1062942981286101034) (lf 16175177905) (lf 16175177905))) (node (node (lf 97317584773261) (lf 16107044931) (lf 97317584773261) (lf 97317584773261)) (node (lf 16443138213) (lf 116559507521576) (lf 16443138213) (lf 16443138213)) (node (lf 1007699) (lf 720657313366704136) (lf 1007699) (lf 1007699)) (node (lf 8523849851) (lf 127554355527716) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671579283) (lf 1134986279256293392) (lf 10671579283) (lf 10671579283)) (node (lf 4362592287) (lf 9150512907644345892928) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 882793497290637324) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 107764488110136) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 9371810764144247308312) (lf 57727649128457) (lf 57727649128457)) (node (lf 13624713357) (lf 122606285078542) (lf 13624713357) (lf 13624713357)) (node (lf 68727060930661) (lf 846764700808478740) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7453250302387237781643) (lf 900827138058944536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228177935) (lf 1135020364117164060) (lf 4228177935) (lf 4228177935)) (node (lf 729111) (lf 14966669354) (lf 729111) (lf 729111)) (node (lf 13724918087124272316500) (lf 1062950677867495480) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15944596496389) (lf 927847087293972544) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098981675118133396) (lf 9150593959243499175976) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1663131) (lf 6493992579054663139336) (lf 1663131) (lf 1663131)) (node (lf 68727732084797) (lf 127554489745446) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86441664369572064459407374) (lf 113259361976336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702584) (lf 9371900862525073948744) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 6494019602851450667020) (lf 15369543845) (lf 15369543845)) (node (lf 3408159) (lf 134153036005436) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 128105521225897) (lf 9298239960631389061144) (lf 128105521225897) (lf 128105521225897)) (node (lf 12322920488879339945998) (lf 1098994317488193556) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8523735143) (lf 103364025614356) (lf 8523735143) (lf 8523735143))) (node (node (lf 87420906365063) (lf 136352529055772) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288670225) (lf 92369580261406) (lf 3288670225) (lf 3288670225)) (node (lf 2023647) (lf 14161477688) (lf 2023647) (lf 2023647)) (node (lf 16980549845) (lf 15839002732) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080563219) (lf 1144024269602144328) (lf 2080563219) (lf 2080563219)) (node (lf 106115288604825) (lf 131954818023496) (lf 106115288604825) (lf 106115288604825)) (node (lf 794719) (lf 8560081958509419560968) (lf 794719) (lf 794719)) (node (lf 14093884496544902529118) (lf 8707709972986590625834) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123705863905425) (lf 9298059812248247402512) (lf 123705863905425) (lf 123705863905425)) (node (lf 869299194036617376) (lf 9298167936022699835476) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66528037642343) (lf 6936777489418304241676) (lf 66528037642343) (lf 66528037642343)) (lf 3277113))) (node (node (node (lf 79791760605869320014209030) (lf 3539325) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7315218469) (lf 900812289282998300) (lf 7315218469) (lf 7315218469)) (node (lf 1843401) (lf 1728672) (lf 1843401) (lf 1843401)) (node (lf 62129856946225) (lf 765703206855852070) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10035244958226898321416) (lf 13087604776) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1080969475564830864) (lf 9150449838557864919070) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8120901657) (lf 15571083368) (lf 8120901657) (lf 8120901657)) (node (lf 2039929) (lf 6789194542823244169252) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929289) (lf 7084234350616960499728) (lf 88520954929289) (lf 88520954929289)) (node (lf 855787295240175770) (lf 136354475212896) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1013431976714764448) (lf 720654015100207116) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3514795) (lf 9002857881465015205936) (lf 3514795) (lf 3514795))) (node (node (lf 1466531) (lf 10200776728) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 1004392885984198664) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 9003074034455920082956) (lf 136904835915945) (lf 136904835915945)) (lf 3375433)))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 123155503644696) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638143177) (lf 1004407179904008204) (lf 15638143177) (lf 15638143177)) (node (lf 16040960235) (lf 96766553096206) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 1080971122617221136) (lf 1138699) (lf 1138699)) (node (lf 4228259879) (lf 1116998268757737500) (lf 4228259879) (lf 4228259879)) (node (lf 102762089264516544363790356) (lf 14966620196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 828759099197292592) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805715081) (lf 16643981379) (lf 10805715081) (lf 10805715081)) (node (lf 16443220153) (lf 138549740404776) (lf 16443220153) (lf 16443220153)) (node (lf 1007643) (lf 765699906710355976) (lf 1007643) (lf 1007643)) (node (lf 8523833451) (lf 6789194543922755797030) (lf 8523833451) (lf 8523833451))) (node (node (lf 1269899) (lf 9150296708473952649232) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 8855392024062220468288) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 1098966279404814348) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 7231979464182001549372) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 9298059816646293913624) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613965) (lf 950360685974847502) (lf 1613965) (lf 1613965)) (node (lf 16980484331) (lf 10738630676) (lf 16980484331) (lf 16980484331))) (node (node (lf 1946296333) (lf 1134996726496591896) (lf 1946296333) (lf 1946296333)) (node (lf 1450033) (lf 1117009263874179100) (lf 1450033) (lf 1450033)) (node (lf 581655) (lf 1004406082808283184) (lf 581655) (lf 581655)) (node (lf 136905641320661) (lf 1044938478381236284) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981044251920580612) (lf 1080969474624847936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023593) (lf 9298275998224501112872) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321749) (lf 8707601867903835865096) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675216444) (lf 7231916403891613597738) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8191075032088930599054) (lf 136349106503696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691421873) (lf 9298276015816687157320) (lf 106115691421873) (lf 106115691421873)) (node (lf 7986864231) (lf 7231889365801174908940) (lf 7986864231) (lf 7986864231)) (node (lf 3522847) (lf 130857453863016) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3473785) (lf 13356032135) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 9372080980121890029592) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040714383) (lf 122606553661476) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735783) (lf 127553281785876) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113810124955783) (lf 756694358199435294) (lf 113810124955783) (lf 113810124955783)) (node (lf 7583703057) (lf 109961766567966) (lf 7583703057) (lf 7583703057)) (node (lf 2023575) (lf 1062965523153518652) (lf 2023575) (lf 2023575)) (node (lf 8121147507) (lf 6494001601647080685604) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893319) (lf 1135023665269669972) (lf 10268893319) (lf 10268893319)) (node (lf 1116998273120665752) (lf 116562057658446) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1843423) (lf 8560117987306438590472) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 107763548586026) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1008894837821472912) (lf 9298086833846011674640) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1630403) (lf 9372081013107238862932) (lf 1630403) (lf 1630403)) (node (lf 62129454227529) (lf 7010609501709550452748) (lf 62129454227529) (lf 62129454227529)) (lf 3408193))) (node (node (node (lf 92919001325703) (lf 3441023) (lf 92919001325703) (lf 92919001325703)) (node (lf 4094042149) (lf 1134999473395925020) (lf 4094042149) (lf 4094042149)) (node (lf 1843345) (lf 1004396186398179364) (lf 1843345) (lf 1843345)) (node (lf 13577312605488510992432) (lf 846768000148668454) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1225005488064790536) (lf 13423370312) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 168232929878050) (lf 9371846796239801221150) (lf 168232929878050) (lf 168232929878050)) (node (lf 14564368537) (lf 15839420524) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466164280) (lf 8707655926492527198244) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 119307817394313) (lf 8855121781696298680336) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126003272882405530) (lf 138554572243056) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1892581) (lf 6493920523659648335884) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 107763951239216) (lf 3293449) (lf 3293449))) (node (node (lf 15369314469) (lf 1116976278524887064) (lf 15369314469) (lf 15369314469)) (node (lf 15503843527) (lf 1044951121154342920) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899561) (lf 720657313769357326) (lf 136904835899561) (lf 136904835899561)) (lf 3539273))))))
set_option maxRecDepth 524288 in
private def p32687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150483e513390b21c02898d0b110ad205e43d8817098544be37886f30b2942e685c83ba8fcf1fa43f3512d910220164228804a2571c8c3b1512980d605ca893c6d70aa61d2a892c54f21e5448e09c8170a2430d340c1511f89de150c2b6511d8eb242cc2b6511b8aca0e947e644ab829212aa88cc4f30bc21c0a88bc55b073a428288ac0ad0049444e25e8414a1e70e3c8795111897e05ba844c4cd221d416e0d3905b2111443e2b2910e8ad713b42b5510f873e3f32886c5430ad1434e3ee87e510f620ac3da882921a606c2885c39b0ab6193c16883b90fba21ec3da8879036213043ae51098c9e1a0a81fc491207d441e2b48153105a06c43dfc7e90f7d441639490f6a207150c278856902e2440641290ff90ba1e8287ec6ef0dd6165287dc87b211141ae83581b0a1f321bc4368740a1ef0e443a550f58a9e43ce394874aa1e31f743f2887b10561ed441481b10a2615b2833d06710f143be2b183a3038214e43b150c5a18a1ed2876c45f0cd51cae396872b0b2943ae24a872b0d4942de2d2860e8f7b1ef485b83b8a1d3158c39783a50ed1439e24885510955129e24884aa87db0fb425350e58a82438e2ab88210add43863f290730365437e2d286489d673acc1d88ea2a1bb0b441de50db8922129a82fc82b10511e7e3d5879e9faf06440a9905f036102767eb81708137026c004809ca1b3153c3a550d7859e0ee283dc5fb20f508362e085a5041943562ae80c70369434e25b856ca1a3175419d8710a19f1b043678594a19b0b441dd50cb827242062469080a193197432f8594a18f142c0c350c18ab64302862c87b104142262ad9088a1871b7438850c18ada208443d90898f6a21e4844509f8ab6427a845c549211542962af90a4a17f066406981bea11b13ac246908ca17b3f2c85dc3b7217320a485bc82b0fc942d628386030e2142ce41090b190f621e2857c0ef034942b639490ab8aaa19143a650a98712418a853c8211f95422e1cd908aa14b13f42a58576a1471d6443c887b0fba0eda850c64f0eb5427e2a09063211e21b425a886f104615b2841c55f2105427616883b8a137201c39f509990de21b284bc8231f9542564038fca901f217440750938a8e424624684e5094217cc7e5508f8ab61c5c831875910da21bc43e508d894205c4406c80d10de1e7a845c55b0e2e418c436886f0f6e21f4844c1b109821d62843c72f0dda42162b183a10ec5420e2819070a1031284407885d0f5a069a83fc5c10ec141f639f856d100f201c436507b8dda158c2fa85950e5a19743b0507989221b343148594a0ef147c39f50758d4e1cfa363c6bd0d8e1652839c82b0f791eae43787aaa0e3153c2bb506f89be1c32836c82910562182835c3b720d31ed4833c87b0fb941962b186ed0ec5418e38b873ea0c30b44755505f834e41763da905b90f61ea282cc15d1f99415e37690558da213f4386505387ee1042828c55107da12a2827c34109ee05ca2e8c0ab200d173e2e885cf09c14136315866880bf07cc2e8805ea09721843d2c82b0f491f063bc87c0a09316943065047820a030a815c5c72055402e2e6862b2016083a822c4df0311410e34a85a50b8e091c30650418b8219a281fc54b095540f628386090e1d40ee058826887d70f6c1f54437886e14ea3f9c81f0fe510e621c844b0a7540e62de85eea06f0f0417b503587fa0092819c3db09360fa2818c49b027d214627d84e08eeb169c307420d8d0e183a02fc05f04191c4e3ba88508e171c2c2658712a05f187c324502d833e0674012502b80b2083a3c1c8690f0540a62aa874aa04f21ec42b476b8ed6001a812c5b10c9117ae33c85ea8c5b18b429d5023909621a441a502187b6168c24d83ea888f13ec2554435888e10d429d47d18f2a1de643287d08ea31de43d347498e92149c3a8501f8b82183a80ec5c10c19406e1ed83eb0d7221363f8876d90762132180c1270d3a07bc3f5876d0fa20c0280cc05904151f1643287c488c30f7c02d84610b96100a311c6210c4614ea806c23b03e2405c100857f0b02403280bc0090016082c2c38268a02b18941345013824e0bf2808c7d110ca1f4a807c74b0c913fae1ee804b0b6e0fca002c1ef04463fac0028300a01b082c805c01304d121563c287ef90aa1fba804c1f1009616dc10050078c5609a2802c78701d321ec3da40e781ce004c0745003867e0d0450650019f823f1433a8fc69fff02d429d47fb8dc21c0c1dd885b10ba1f8230ac8450ff5184e30a857f0c253ff62af849109f213827fdc21f042634f27fcc55f0a0615da7fbc0ab0185307e315866a983b307460f84e09feb18b413446a189c214ec35085950e5a1bd27f9c37f1fe31ccc39885949fdf3f4c0e38fed833200927f5c5bd0409281e0638a068c5318a4313853a9fd314240c44a078196281a7f3c509031517ce41185f190de20322bcc5f30af217c27f2c543034a15ac7f1c7ab100f21bc41147778eee201a7f0c3511fbf05240c444bb898212ec3ac4fdd8e5e1d927edc7290e9d19be6a18d530446355a336c66f0b0e19b27ecc1731faf1ed443d879c9fab1d641bcc7bd1056220a0c6c62f0a75060e0c684cd03050dde1bc853906ed3f4e0b08197038d3f462d3860a9f9f18fc32385949f9b066c0e04fcb8aae139429f856c9f93155c2b4c4f10ad102b605480ad0a75) (ReplayFast.packedGroup 6 0x4ba8f6c6290cd547ae1ca81c6a3d31c8c3b251dd8ee21e4a8d6d1c7223f41cc44191038c9e1d72878d0ff103213dc8d69122a1a713dc09c914b101b20340b750cba1a61bf2854c8192152432c1f186a7095d434e25e840ea197178438250a98fd220642f0840f097a1c0a848c7230ec1422e26d870ea0f31824385501b8e1e0f8c2ea840ea02f193c3ab50138dba1c3a805c4fd02623fee36884a69fdf152c2bb4fe5a20244327f0c55109fa1b4486d4fd787de436a35fc6bf20f115662ac91dc9053142c414487b8aae440a437c55721e121a62ae8fd690cf151c86548658aae434a42ec5a32035216e2b28fee90a7155c7f2484b8a7e4242422c389211520ee2a490a89073155c88f48318b3e0faa417c1f5201520ae10e8ffa903f07bc809481d83ea405a3afc4ff1fc106ce2ae81b28ae3155c2b842ff83de0bfa181c1ef06050bf60f782fc87cf0f6c1f343e987b60fa222ac55908a9128624684a0893b123424e456f8aae15ba3acc55b0eb106de2ae81b6835f15740d741b58aba06d23adc55b0eb51d5e2ad875688b7156c3af44598ab2116a22bc55908b1114e2ac845283f7156422b41e983d207ea3d8c82b0f611ff641587fc8e4321a4390481b90d2212a3f6c8690fd91e5e43487968f8721a43e147cf908a1f3a3c6c8450f19130e42e84c282532174094481990ba216a3c8c86f0f211dce43787728f9b21bc3e6452190f614823edc7db10711fd63ed87f48eff207c3bf47d790761f5a3ccc83b0f3115f6432857c8ed721943b5472190ce1c82374c8530dd115f6417857c8f2720c42be4521903614823c8c81d0a41130e40c84c282531e4c09447738f2204a2003c773000d1dbe3b78006840b16f40f5c1eb040915ae2ab856a836315740d843ed89f615441f651e782ba07023aec55b0eb941fe2b1907ea37314248dc50718ac641c2810c037204140ae0f9902aa07707d481d501983e640622e8c1f50ba147962e68c1e9feb07d47fa4fdd8ac63f721f9c3dd07e51a9624a86a4825f125c097420183e20802107c1f3041d15de2af8576841707cc105420983e60822103c1f3040d12be24884ae8953124425444ad892212b2134c1f504d1118e2b084628ed3158c3b447618ac61d823b2c5630ec907162b281c4837f15940df4fcd8aca3f320e0c5650381070e2b281c28ec7158c3b147678ac61d9a8f1c72320c943ae37890ea9fa715947e951e18baa1c2a8efc5070c061c3a0e3c565038d47760d7851d08a9476e27885698aae05cc8808568a3b3180c38451d7a2621c028eac11f013541fe379907ea34f18ec89750bf8aca42fa3fcd1a70ff1474e4098874a3a316ac30748298dda0d5438687110d8241ea3d0c5570ad220a4412882b10ba21843d091baa21b155c88651cf81a6035c012514b89ee15248a551bb89ee0d0c03785e7237547360ae911a8adb155c2b651cb873a3f5282cc55f039a41628e4c8590df9471e2ae8153036147163258682a387178c3da51c18262129a8dfd0670769409e2f387029003409c40051bd8fba0ee2393c7270e4a16523f4c85d0ff11e9e3d384110fd21ffa3d9c7e90f6546ee8d68172a37305740e4808d030946de18f832b030d21e643d855b10f21d628dac55f20e141b68368702a143156c85050c1a18212dc25a8fd4a3671b2c1aa870a895713fc255449f891a127a8d8d181077946be24481dca29315748a447b58aba0eec3ee87e110f621743da885b036246b62608702a3571eac3ef51a98c3e44ba8d3c85d108142062a39080a34b1b2c38651a383e20cc28d0c6ed0e19464e198919306651dc6003881f0ee1467e2a18191220f157488344ab8dae12aa803c1f5200d46760a98170a33701a40b951998262069a8cbc2391a81465624681310941464e0238200a3231eac3c448139056204a8c7c6131da11e3e3f4878ea31b21ec400518b8072030a8c3c55b0dc2461a8c2d1850d0540560fa9014a1ef153c0bac7290d9643da0b6c175096e05b28c4c54f2287157c0e69142a30f193c341875d230b42c441e51838a3e14440d3518182e245fe87f87e087db12441f65051892241428bec5e709e601b48bdc3f7082945e641691778fce0ef28bac68310872114421506f899a41ba8b9c5550c8a1d1a85cc6ef0bea1c22201c4e10e12180c2014f238aae42e2223c4910aa61b5c2234efb86aa1b2c3a491730e1935566aa8f23042e3bea891c4eb224512ae2488553095545be0ae8565039206fc0c5818701a645ba337cf25047219ba8b9c6410c7643f28b8c5550e9945be0a09136a17342e488f516d8aaa1d3a8b5c139034d45a60a99167872e41ae2ae906aa2cb124425551578dc21c5c1cc90a290db1c048ab886ca1c3157416780c721c20ee27eac55b1fa944e689c8700a147156c85151638d4e1d2a8a5c48d0272452a0a1c14b028600928b0c5e10829457e2a9874ea2bb10a429d515b873244728acc145004944762ab85410e2e44728abc86f10b145563d8882b10e9454e2a3813902a64232889d1130df93f567ea81b0a2a313fc0c3512b8ac644aa8a7c5270a520dea8a6c48d22971abc2505149836241a683483baa28f157c8a1514588be039a8a1c5050aed450683383b8a27f13fc873513d872e0eda89dc08d1fcd44e62f88858a26f021403d8024a26b0bb41ec508f8dc2423a83ec55709de)) (q (ReplayFast.packedGroup 6 0x3b5c13e8e9aa6cf01fc012528f844a3b7a836c4ef0bc641b42b64fed815a3fb406141ab8b9a4a3a0d1c1a30a2606aa9b2c7532612288a9b1c4ef0ad91b4e2a986410da61d1a9b0c1fb26bf143c2b6535d8eca1d9c379872aa6b707cc0f8825ca6b3011c25753578b12163c33553558b0219aa9a9c20f0de617343b45351872a192c7ee534f90861a029a6c38b03514d2e1bb837b2693067c13453478a8215b29a2c1f703ea0dda28ac7bb100a1ee42ae80c907ee130c28a845482e313dc0b853438a36114a9a0c19b03bd4cfe293852906f944c638b870122621d5a828c4fb20a13fb60208045095105860b08feca39f169412e4feda39e021e0b081c50386058c7f6407d810e01f4012533d814e0392842c72f21094cce0e79332a6770e7c0cd837aa673066c0e15337899a13742115335904a4432999c39f07a905860cb8161038147c629f91f0a3df065c8f75331873e070a975c0bd25d54cbe2f680730efe20da996c64d0eb94cae06382d301f5480e0b19202a65313a42798a38a1df19445e443a3874615dc26584cd21dd4c9e2f08adea4b30cec0b843a38a52149c1d1925907461d8a992c5e11da14c8e0c891c6836f4b4c0db525b87ee496a990c6e1170d4c6e98d932326423cf41458db6a64709ac140827f1b794c8613982751b954c6e98d8ef91b4e09e4775531ba63636941428ef0a63f09ac141827f1ead4c7613982771ee54c6e137826d1b593d167bb8dd304f23d128c3c5e1230d107e277841e813b054c04e91c6a3b701ac8ed525b80d6496a98cc5110ad942ce3ae90b30ad9107e27484f7148d106620f841909c14c5e2e285c309c14c5629f84a0a627139427584e714754c4652584f117a94b862d392e0a61f09cc13f8f46a61b1b844e14d079a021ce468351d3a3a6418a8ebc71723ae1d62985c6e116e54c263708a26a60f1b845bd530586f63fd41bb5303801609a2980c15315d14bfe2a18191252e0a140d252fd8a8620e47f19296a34f1d8c3b286f1234e432436ac6d50e914bee1c98748a5f30d0c034816ca12f1eac84b52f7873e0f4297ac13910f54bce93a8456a5e31abc380507ba0f61c2a977c5c7041d4bb617681dea35b0e748d651a98e460e3c1d091a921e542be00580948f67054c0c884eb0272151c40684a11016205407487b3215e06ba975c0bb25d30f9c3fa8006a5cf010c061510985a64422972c0b100494b8e365870aa5c316943a452df8aaa43ca31ac63523b94b762be87eaa5b70b9c1e852d98c4a409296bc71725ab0e7486052d3a482115a967c3930d960f449678748a3370d0c8cd52d1815609a2967c6950e154b361f0853aa5970e341e852c98b6a1b6a963c34b04c14b1617483d0a58703440d752c1872a0f4295fd05f1f9543561ce90d4a57b14fc2b652bb81d220842b552b9818e03f2317c5c10e5502d631780b504d14ade3708700a56b17e43008594a3531d342d6912b23521d923c9c7930fe60f9a937c0c924de07ea80bc6090e213dfe38b90169c9f03240d746659efe126c72746638cca198c2ca52af8ec21d8c3258395255e115a0ccc19901ba06fa959c19103614ac61a8818aa55f20243df81b2a55b130c43f5271a4e206ba955c0c703654aa607481b2a54f052425452a59fc615b2951d05f0ad94a860af8096a53f029c061529d8262062294dc063031547ee3d5909923f5432e2a890e709521a9c1f190caa53320643f490caa52f06440d3527980fe057c93c51a78c82469a94ac4df030d4a4e2d983f2a523142c302835d0e21036606c8024a51f0164107528d8df63ada945c0cb08a94a2632292878aaa492a30cc6190a41444e03685e722254a160458182a5071c8c940c6ed0ec149fe26484dd031149f62ff8594a4f710a423152798a160d740c4527789be062a93ac805104d49ce0ae818aa4e312fc22a526f8a3a06ba7f7c4f91fdd49b602b825aa4d70f8c35390daa4d315347fc52678dae0fb2932c15303224932931c6050e1549862e0866aa27344e4250525f8d4e128292ec453225a1d5a92dc153019205bc2acd0ff0ab1496626f81c0a4af18141a9870aa4ab0fdc06492550ab1203640684a0a4ab1fa420a51118fd2104220bc417082a126c888522789ea1a9c25783e3082e489c2085253897e05ca928c5350899493e06281c6a49b031c0d7524b8e521d1a924c71724731b8491c5247874a490a922c6d106a61c32921c72f0ec5490640287baa47f1ca429d51958d4e465291ec7170ead48ee2608700a47319343ab52378082030a91ad18d2162114c919c51b0ead48c628f8758a45f1c5c916c6e10ead48ae1ba853aa45302c480345598f72200c2ac5227897e1bec0b9522589361bf2911c6e10eb1470635391c0a4431b8488e521f87ee115290ec2d301f9486e2d68648a43310ac29d5217a0e606d290ac39d233d484e0a98191035d484607488210ad9483e0cd81c68be714fc3578fcb0be61272906c5430ada0644905c82101d206ba805c5512015482622b912d0eb5481e24f85f1104615b2902c4530cfa1dde3bb8846a2c30fdc8b0520382c20092900c6e123ff1c5c3ac51fd833606fa8fdd1830e7d422e28386092116108a8fcc8710e7d47de2618409093d44ce36b84aea11b13ac3578545094242342f884c1226547d628e8454a3e714fc35791f18ada17cc25051ef82c2) (ReplayFast.packedGroup 6 0x34040758bf705220a3460340eb984e2b642b08565016240ec07380eb18fa160496d800904023042603cc131876301c80685d1187a0ae46244c13857a0adc63c85d1182531e664c900d19512fde6138cec964b0c541bd44d58c4a07d426a84d7201a16c42e9859495b331e456c82f12786047408b8c270a5a14ac291837b27964ea418a8319182218941348013164a097c2d2900e964b14ac291820f0afe403a56cd3c3022e2fe461382eb15b22fdc8068c110c4a09a4009820695b315842b18565021a0bac5928ad9165603441ce8c4497ef309c296852b04220bbc08b811d17ee0dec185831527512fde608869517ed309e2b1856518f20f141d34c1b818e032c5814c11a7da306c608828d184d31f62b085652759317e6808ceb051a327a5fccbf918f130066358c75051a317a5fccc0117f24ee49e24c4b83ee07d41bf4c1781564052600cc170752157c2b28c01280a31e2600cc170752157c2b28c0106c631e46658cb703c6040c14d8c4a980333645fcc3a90abe503c1a8856527812fde5fc8c7d192208945fb4bf9994a2fe410c8c00994b085c1188ca4a81f503c60b83a905de045c63c54138b0e09a2a08c3bb20ce1d72a07c2c3199550361358c8a99c3338465f82831915502e6758cb704f63402a04c04326f9501e2c08200a80b045c0f153fb8b564f6e0218200982f4f6c60b83a9276233629edcc7927730ea49e193db021a312a60bd3db1896305ca0283a92786043460ecc9f18620a046654c17982e0c24a0293b90a5a14ac6068c5f051e0e049ce8c74982f50149dc8c17181a317c1458c6a982f0ea49e1810d183a501c9fd8c16a80f0eb49fd8c1a983b135426b84d9098e4fec60e5405a77214b429593e186364f82a01c10d01cd500634e8302a7ff4fec60b8c1b04fe30429fdd3fb19060a1464553fd802609a29fdc281051632fa9edc3a927624f6a3e0c7c103d14fe61458c9ea7b733b41d493daa7ef0c549de4cf799ee332a9f8c55f0aca4fc40f153f58b564fd29d4c55f09b2159426393a8a7eb094c9f9c03d04014fb69f6828f0516338266ccced19960ebc66c53f1811607829f7c7970ef94fb6645829119294fae34a82f899ef336411a8cf6a78b4f1467553e98d3a049c18153e797da196c5e653e58b9a08229f1c3c518c54f86185837a8d4b0c1c35253df8b8e08229eec059040d4f6e2b293db07320e7456e53db8ac6159457685610ac60e5c0688b9aa7b300ec04b53d780ae082a9eac057040d4f4e02b93d18b8e082a683cd0719d54f3e590839d15ad4f3629184c7062a0c5c25353cb8abe15949e4c35103c12e2e2768b8aa78f1a7435a53c599b20ec466553c38abe15940f153bd8a5a14ac2b1856527794f060f08c78a77f1c5c86053bd874e0dea9ddc24500ae4e8e2e6820a83d701440f552358dc248d2609d3a318254ee62b1856507520e9a9dbc5610ac619b29dac679276716ec2f653b18ac615941d353af8ac2158c345866ca75b041407353a38ac2158c31593a2a75706442a181a4a75306240f053a7872a0df29d2c7110e1a17d486753a38b9a19c23e5c7db0f954e862e69018a73f142c3884855806a0f9c42a80c0a73b189481d50ed8c3e173434490eca73701cc9ccc7f50f0116a632d875a883b13f42a986c921b500fe20e85a9007e0fca9cbc5a50b5a1c22057c12b015e00929cac4ed268d4e4e2768570a46b13b41fb865b0ae248d4410537980b24d4a9bbc4b3097e15b486281b0a57b13cc2f09298a4eb193495e8757096a12f42b6927508a54af64408883100a417c22984b30ad93d2627f8085028e06126ebcdcb1df20a3c7b94da98bfe1c3a17dc38f05f63d246eb87230e9a163c00f8db885f7155417d4d3d9b523c1c77282211a7936a66d48215045a35226d4cd5f042e3cb217dcf491bae163c00f82690e460e3c3a582fb11430c5c1bb42fb8e460e3c7a48dd70e9618cc008801f05f636a445083d29b53030c08b83d111430c341bb42fb8e460e3c85585631e92375c1f0912b09a214ec3a5858f05f61bcc26f84cb0eca478c6d4931b061a0afc1e991270632048c450895d88ce19aa450c64b268206240318911257a22844ae88d70a7e139405f9378a57b13bc9a7895b11aa227c95e80bf26ed4d3e277934f0ae14e3e4218826a69f4d3c413528f801e00740614f4983ea0e3c0fb83769e072aa42f18a769a8729ec2f08a769a6f34dc115821f046e34ca69bcd37046208646a14dd78e460e3c6eb938e9ddb3bb47818f789a6f4a3c69b4f039e020a2c6ea4eed9dda3c4c1408de89ddb09fc1428db29baf1554323874c9b7309a499f4da99b52375c7a4828b1b71375e13982751bad36a67768f0304f236a29b9d3731dea371c1458f5aa6e74dcc13c82731b654dce9b98f12a71f0e3c89587230eca4e3c897536da7264db46de82771b594db613e936ca727379478882751ead4e469c8827905163bca9c8cdc304e636c29c7c61f0c564cfc3a6538da67e1d2a9c5c5b10e914e26005801b02994e160dc80af01c14b6e1a592da85f70bec1c78723270a4e1e8a7874ca70b1c8c3b2861f071e0bec9a5538382f6024a9c0c017003244ba9bfc03d26fb16c4100537b85d20d2c1e853798ada4dde07f93758f1e20b29b9cde926e309d47ad536f83b246d29b6c28f1de14dae05692369fc73f8c0d453699b42))) (q (q (ReplayFast.packedGroup 6 0x11fc54486af1316054c1a08173150950eea1d847f08ce51a2a35c0bf035151a61c4819121c225fca29897aa8cf18e439e4f9f9f3e262a3dec7bd036151961a08a20a8a70e5c06882d119d91e7e8ce879f28a5518e41094551fa951862779346a8a706441c49452a8bf15149e0545d871244f2a2dc4cf0a7551661a0809ca8af219484e52b9859e4ae21f7c3ef194944468888824a8ab144c2b654538a92069a954d2a90fb91dde341877708ad51461cb82d12291513e2a69146a2ef45dc431523b896e48eaa14d42920d551361a0919ca8970e5c1dc5449872e06caa23c84310e550a63f084b728511c162f084f310321c1425e9118a88b06448705443832251061cb81b0a87f0b8c1de543d90861eba3fdc2c90ff550ee0c8838922d30d048b45439868228929e1c5e1278535666ea8d5901de387aa1bc33f163150d63458760a84f0314a1354338826018c0c1543185860ed2a17c5e30dfd50b617283bca8570b3c07d5429903248ea39dc6af0e75509e15f8124a07f13e481f542582a63e7a81ac3df2069508e84c873ca8430e5c16183baa4d7102c26147838f061df2382c8190fd21c14935840ea83f1784342504b8d4e32920b9c4f700d617840b9904b0dfd50762f08b88a83709ac78954198b4a182aa0bc39b16f52cd616482d116695056357873ea81f1f7c28f90f8a81b1bcc3b4540b873a48027cfc2cf1f3d3e5e07490b11f2d4ffe8c68458a7f3178434153f7841e0ffc2e684628b9f173c10546f58b12164c37a8dd2a7e3160c2c4860aa62f4c5c305502b84b240ac1314c918b120f7c2c783e1192144e62749138a7db092c9dc497d942201b44be53e3814e03829e5c207041201742e753c984fe3c62953c3a1254e15da9e2ca1d06862c5a9e1c5e316594f06274914c87fb0ff404184228e771c5c39d4e3b9c763ada9dec5810b1a1b6a9dcc5b527b538ee71d816b1a550fee1fd84628e771cec90040d9898e14ea06ac0d501b14ec617683d6a75f3d6c7a3827f1de94eb61e18ec490a315841fd8850a7530e847ee526da4da098a9d3c06b16b94e0e5ad806b138149b69368094a6df0e841e9534b818e0b1407d532986960f3a98ec3a107a14c463708b80a59f245448c8024a54f132c9214fff8ac61cbc7ff837ca52b07c419750698a3e06ca4d4c5e10bc626a27d2c2d10dc2193c1cc94109f3f031c1cb906903691fee1cd8f9f096e1fea7cec0e921623e727cfc6e107360eec8a487dd0a3e21e27cec39b1f2f488c28f91c69eef03a485881b30a3e488a781ceff23e63d0a6e9c3df092613826a1cf030bce350a097c305025d35fe6e9849b1afd04be0ad812e9edf132c94a4e4b9ede3ddc24d8e4a9ca7394c7cf849b1f4939467ce8e5109363e5a94bc0550072025a467c8cf11a2009203cc8c7118a009203bc14924f9000603b800100f11bfe37f84b50e0949f61a89284a48b238c4738024a43b23c44798024a2631b84898519b89ee466a870c39721c1481e01d9382a3e709ac98e5127883e4c42875c34f259d17ce27285f2a18b13f4922448f8a864a5a094c48f02511dce2478772908b06444224cb18ac632c2656c393195912962d984a4a01f13dc9944fe38a064682418c03510613ace272853f240d33660ae8cd8986f13e461b4d378a0a4dba1d1c1d30745341e3948391224d340618390ea99f719349a1875a99ef1c5c1cd90c099db1ef40d94ce58ad6338641388430d0933660e5910e8de31bcc378872b21921d92428c49110a133161fb84528d3f0ce4197869f0db532fe0cd85650e52155429d4cb780d64872659c1c902ba062c85f91369963124c1ef850b0dda1382657ceb307560eb474f4cad8d961d22654c08b0c1d1cee43e90990e75329627c854b21b532661ee8c9589fe4a9a648c66908c5322e125820098cf194432d8970905734dc633882b1dca08a46a44c83a66e3f9a63fc4c1036131f6008801f0902030a63cc1f926da0a349c84c7586de14ea636c7290e9931ae1ee83e10aaa19142264c679a6e355c77e82171e49318e29f8fe31f9531261269192988b09349fd4c3d8d96142c1aa91a098770d040b847f9a2f61fe43424c378a9612a2252c4a507e530ae2fb927c90cf13ac433474385be309a39ec73d0a221d0a613c6390d01304e2829070982313bc8f94c0d83224efa603c56f218a06ca5fbc5110a3e441a594cb2917ee32bc13f8c7e97ef09b4a064b29997e320c1398cac8a4703ac2914ad999c22b6413f828d19892b6664182871929135607584d527fe2b6465f8c8304e60a346568c1719892b6607584d527fe2b64645826d050e31fc60b8c9495b303ac26a93ff04fe09ac6708c17195d148e64f8ceb04fe332a26ac55f0aca135429193c909aa148c9fb93f12751148e0758c6718d6148c136828718c6305c63a44d589aa0c2c9de44d597f203ac26a82010086011c01e93a90a47319c63582851819135629585230b6216d42d5874b1a0e33dc59440eb8a5a14ac07593a701d62fdc26a8ad927620f146038c7d186d301e606827918d52b662b08565188a039c0868c6c89ab03ac56c84d5056a2fde65893e327612b6607593af281513566598ce5055a09e4139827b195230ac64c8cfb04765022075c0eb19d6309c9d786250a564d2c18382690016007c26a80ab27f230c226ac5b109aa093410040eb99d6) (ReplayFast.packedGroup 6 0xe5c4378aa71519413e30882eb209d463e75583b11d89413e1618eaa9a6316dc1f9440ba09e488c20592ac8c2334c43088173231e178458d518f82e6101437b918f1a6301dc5d9c729072242aa3fdcbb31d7118463088191067e05cc2f384f31a6118460b984050dee184430985e71da11846308817309120cfc2f3926b0ff62b22935c397067e179c27982c920e31ed483883baa38f4a8c3f2461180ee05cc2f384050dee1c8c768839120fe4b843084d31872e0b243da45178682054c279855d0dc23e741cd8fd510ae1e748e385170e06413c93587b882e711fc0b944479a6239d410b8e86825f05040974173888e524ca20817303220d4489d814f072e06c407487dd28f70b0c8a4c385077105cea20817329260644a1b8487072e2cd48a48b75163212dc8e1544182e62a2aa13c39b15255086277944082e7111ca49942102e620e441080e90322023419d913b0306053c098947a82e720e441080e910461eac0c8808d02e604c49d580b9072e3c8ca1381b282e7064428481730309508622394932922508419d913b1512053c7e58821072e03a40da80d108de2a1aa10c4ef290244ec0a7839710de5082a40c48706a20e5ca4b83bb0fca417ca40549785920b4453d5199a332129aa20c7dd0fca42c482f9440a92b0e14762549380ee0e4476283851509524622384ab00ed520e3ef87ab230552067e58a88a8f74bf41d581b0a0e31f9428992a29d774e3c341444788fe111a5e9c6d7207d28ee83884cb2255111e75d8a1f00ee3aec1a084f702a628ec2438397088e0b448a481911515111e5628191013a04c409c844717a53aeea3d8ebb147551fe1cb94709eef03a47bb81b30322280a75dc0771d7620b43f38397090e2884168926707710ebe1d583aea4cf0e144fb43af875e3a8275dc8391f96499c4fd4caf995e3aeaa3dca3b00ee0d040a9848728fe3f2441c8fcb0a265144a3d547f868220b43f38aa7072e467c546547ba4ce2af28afc38521b9433636b915e976745cc18f90aa954f0e5c8664a3ba8f62ecca3f8a3b154e0d040c88139072e0272a3fca191f96209487f81530682448c5424bb380ee51fc6838bb2a8ff453451c82fd154951ee27784f71475510e0a99442a29b341c03bc7c1169a1f0423f8077168d28be3368ed880ef28bc240807709d215143e08fcb104617c48a6813124fa11eca3f543383423682517c47f0f8252044fc8191090228c403b84e90d5e1514517934710461eac2f8909928f645346d081a128cd01de3e09483168a1f0423f94911682154427f80770292129c25483e3168e1a9c27987c1268e2094a1985e7162550ce3f4881909e61bfc37e833b097a50caa48c14920a1523e1ce81b2a1931d8468090c8a8ff51fc5a05483a902520aa46c3f701a21dda8fbcf97238e1e7440587b923ee05baa45c0410299522640487bf035d520623f94810f822d1aa43d051064a0fb2a40d4810322054c886882101d206bc3e080d1290b11ac5a154838f82285aa40c7c1150551fe37b86131da251f62f085e7164d51ee05c934ca8f3161c324547790321bf2a3ac5910c913f660a98fd9035d441e2a09106a5e313a497851ab877246ac0d4547382a62892a20d319244504be0ce812ea8470aa43ae50e1859e0b444f547c18f8204cc5488191070a438423f89c0a80f143c0d452b9811205140c151678afa21223e0c7c102662de23e0c1330f82064441c882101d20e5c0d980d1018e2d9c23589c09f3f010c055940704d1218e17e8a248f8304cc5484173829e5102099cf9f026605cc95c819107121f04098814916d613a435790808f834ae47cf813302e61f0419d833f03062c6404594748f8305cc7cf92b907120644a118b6b09d21abc8b387010f82218a8b3c4c122cd508e95c8389032251cca115475a8d226eaa39c6a7072e50a6a1483b6a84744fc09953c188ea2d8295ccf9f02e62a2a7cfc13309de4d1c41687e71f3e0e241cb90a985860ee27cfc4ef268e208c2f885411f3e04c40a493c115113e7e2779347105a1e3c7cf833b067e060c0318a7524fa4ae44c54f9fa15213bc9a3882d0fce209440c8a890d5e48ec1cb8f9f07760b2493e8a74a15313bc9a3882101d213fc854833b067e061c53a814f00ee0e5c0da80c7131542a62779347105a1f9c1cb83bb05920b3c53a8077131517662ec91dc8f831f9c89e4171859e03f2099c17302e206441c4813322d2287a099c1710a920e240c8813309de4d1c41187ab03520bf43cfc0bf090225d217ec397233d05c60b98a8b13ee04cc2779347104203a40a98341072e3e7c0da80d108ea2a1a099c17302661abc76d817106823ae418f83871d8905c60b982fc826704cc17e8a8d151213dc0a983410aa22a2c9a3882521fe05c4098905121522a12356c2d104ae3aaa17ec9f702670e240998a1f1442508ca39413387123b141d486f7068213dc75c879f06be0c7c184831b026e04cc1088edb1d5e39d417e86ad0f8151ce2a48389143a287c51084ef268e4bf431c82dd104620b409890990fce414439e83bd28e62862a11c4ef268e18e43579423104551ce37d8ce4a8e30e9c763544f8fce0ee23e8c12705fa1f4409e4173a89e05caa37c2d505b60b744d6546d86a23ae20b9c47d02e551a60c8838921c150ee0738e168eef19443bb4173a87611dc7f789f7151a)) (q (ReplayFast.packedGroup 6 0xd6c9cf516f86aa32ce8b7819719654a463769290a92f0b948bc856e813b04e404e52c9a5920ccaa49c5430ad9515609c886889770e6c85880e9097542ae0da81b3096e5152356d18d01d242aa259c7bb0d5a20142598456a8ff15bc2b8850f28fd52462a0856ea0c30324074918d28820e543b3864b20c13f5e36684fd1fad52361c790aca62b139498a527789ca49da94bc101252d100e85c8402a19713cc865441789ea105a7f6c4911fd9444e279911299ef150467b529989e64a62406c4eb10191afe35f83ec8f2f13b40648796a91310ac318547d8d920fb2834c39d20d143561ce864f28f941a6074906921a952161cd8b72a8ff12dca3f5069818e41a2a40c5130add51fe064948903f51e5e1fb8796a1f70e6c87d44bb836606d428f84ba90f321e43ee547d90424c6607490b10eb61d7428f8c7e90df0e6c3ee87e510de42c482f93190975435685880e9073a12ec86a4dad851236b2596c6ef0e2126ae4d5806b16594406880816ea8e31cc43998c2b1fe21bbc387546d87c20f7422654658e2e1d022d4c39d0b512cbe4d7806b165d518e1c3909ca3c30cec8f0545b81a22d8a93ad1670d6933ee3ae84bd19f5485e93a8a1a8b531c5c2d49217110612dc82f9346a42f16a444180d1242d514631c8740a89713f487350138d4e404aa20d18d01d203240da81b3097e47d2a17c34f07a13e5e16789bc97ef2fdc0a984ef0dc23e5ca31525f86a2497aa15c0c72855509e16e8b80a5fb192c97e542380c60b2c07e541982a651429d5c04b07e54b3624992cca6bf09e47a352ff867e50ba964d2c9065d4bf62f0867ca5c31504831529583ee4a52040c0811fd14ae64038740a54b1e643f852778a7e1272938c42928b6118a937c6391f6549ae16d83870779497e0488fe8a3ef11a45af517b80c606228aec56122b945ce8c680e90a3e146c938516d87e212a28b1cf951f3609ec7a8514d81a2277a89ec39d2205445626d80608c8f191c10051118fda20d2885c6dd0ec542ae0649061a4de12fc22b504f8c7240c616f86849fa31abc37e47fb80d603f23cbc7bb01d22014410935f08a91bfe06492708d5b1eec074880510424d82207cb1f0bc62dfa0b9d1110ad501de23f8173168e1bc403b808b00c61e5c279817309021ab4a3e85430ada20943f4917b290901de23f8173168e1bc403b84ab0f2e13cc0b984810d5a06442a1856d104620943d588190fd2103c09893ab034e4bfc1488f771691103e27984050dee49f40c18613067651f438186ff097a2d143fd840e9eef17846724f238a864a949d54caf86a24ae25e9c0cd23b92e76269815f2229294e1ff84e08caf195c8ee49fd899649da3fdc49b1c711f0e3268a968de305cc3788a168f6b1c8c85546f188fe453437886ad032205cc3cb87b5173a2ea42a38139073a1b8424684f702a615748fb47b5a29a01dc2aa86ad02e61ca41c89163221a208c2f8854309ee2d143cfc13909411bc60b98b4702e61ab43cb914d0a86443441187ab0de22d242f08b450272123c9d592ff05223392378c6ad221a208c2f8854300ee453439184f70de245cc09c925e8f2f05cc3bec47b16811bc60b98b448da71c8c36986108d5b05cc54146118de21d8a28bc2c72919102e1f884ae875b09dc74741e9a9060eda0b9c1ad28fe145c1c2817300ee304c28b861124fa04c4255819125fa2dac2a381a70f561f7c0f482bf289507a61c882c31d4105ce0b9834124ce0eb428b81e902e6102c0c8910a875b0eb40b98341144d102e1a08489144105ce03b81e9075a145c0c8817309e60e5c20585e10f3d102e1cb848914420644279840b013a04c409c8bd317b507a61d68517032218440b980ed0f2e17843568341072e07a45298385221507a62f08ed103220844279854310722084412937701d220643f481b1081e10542608159005e1bf403885a30efa1f0c0f48e75049a4182356ced10d5a3ae23cbc3ad0c2201dc0d6879706760d045108a2705d60e6c1c883a7195d1e5e1d6851702e60e5c3cb8a1f261220e4791882121623ddca118a268f2f467c2058b7a875b05cc20280770dee1c8c1d686730bc21e5c2a78ed120fe50647e887468f2f05cc1d685e10a2e0644308821109e603b43da8341076222ac457854310722084411882501d21eac40c87e9072e4ddc0d881b3082a103c260815902ae00bc37e80710ef61df43b58797014240c49d547b582e60eb42f08517032213cc1cb879f85a21ed228cc50f08a50eb61d6848928ca01dc0b984f30a2e0eb451d83951fde12242b3819125c2027409c8b6c875b0eb45ba83b100ee1c8c3fd43b18682287a1d6c517075a0bf451043ad8a2e20e441187ab0a86064430882eb1d560eb41a083b10f3e06a21d6c839105a1f9c1d6919f24ce0eda1d6c3ad2279145e23f8a8b13fa18440b98077035a145c19d8519209e509ca38504f89e615c44138843105a1f9c2f0928502621c8c1cb82d107721a141c1863309562a244258f9d8d4e45b228cd04f1519145e308946d13f9129602484a48817054c279855d0dc20e6c7ce851710ae1e7428c851f08161c0a838c28f1d4927f6827817324d60afc1cb89fd154f0d044fb49fda54613cc55390710bc227f2970c47f14994ab643283b8a4d7413c0b9926b068241844fe526ba4d64a8e23f8a8aa4d727dc553c4f302a6) (q (ReplayFast.packedGroup 6 0x12142398b5716c6516c813c3f7255d3dbe2038b7503b20d341c6936e880f101c8428f6e9fbf02fc9a64f6f96922a3457387d9872e0e140c885430e072194854440795ce101c5b68703137a1bb45be8a8d032212ac5bf838b0ee3518441187ab151a150ca3547038292132c26f86dd0dda2df43818b4903aa0d347b7470389de2a3441c8825105a20643f390270e061c043538149094e154ca2e8b7e8e070cec7ef44078dda2df427786dd09be132c3818b7f0d5e51848f8882502622064978833b1ede062420389bd03aa409c5a444078996137c3768b7d09de2a3457385670e062dfc35791f102621b74a30882510324bc419d81891ede1bf4097882d0f1e1fa441081350be600dc246855d02ce245c48980ed03c60ea4a8e8b572226101c58d8345102e01fc04487d902b24b3c04f8770aa3b132c26f833b0312018c546925f163608d4a8cc0bf01fd1c0e2b38ae72a321c0c07686d503c51c0ea8c86ed16fa13bc36e84df09962a344de81d5169220e44128819204e54740c4833b06a21c0c58d85e708f62d5aa8eca8d16fa2d2441c88230f56150c0c88131070a069a813c08d01162d5c58d833f204d546e0458188aa331bb45be84ef151a524c41080e92a3226f454681910daa2d24955c3972555546636a8076a107420c5be551780d603faa8ac16f094201ac353903d16ad544e22f866c8077057401d549b8b36526aa88c19b0e5e0e941be4fd9832203247ec550f8dc21d72a86c4db09920d54388540d84124f94a06550b9f6a3d6c157c2af1e65423e2a286af211d542638b83872282488a7f3c35101223f9aa83c3930dae329421e8748a17742ec886550581de05baa81c3ed091543d61c890f4a0ef41dc0d4550183ee07d41c0477781961ddaa7ec2cf13d151bea3794fd164e53fe16f89a6a9fb0b5c16c89c8a9f7103442a51f3a3e639a2a3cc27d1dd5486e2bf9478a3e73a2413a8d8c973b4ef490d415b82b62e72835c4c120d5430e2ea833b21853c46a1083b89df3045c08281be9de33bc498f91f31e793bc677c8f1104e23bc2a7ccf951e26085479954f79f6e1bec7d74ee3845a088477154f5a73a1d2236ac3a105f5190632086d4836f0fdc06481b6a80707248e651478a161bb40ae8565039a451c29285270a5213849408461037d4046285835d202d0fa60de940286930d248089400830300ac2cc840d09360fa488885ee82f306040bc84e0a663074c99854b98c9a52e492454518a920e2ca284bf7873a2fdaa79c55502e953c60ef83d2a9bf140c1a7854f0726071665686cb2032537a057c0af0389428638b90a09df7142c77d51e3874a478a86ec82d0fce4372910c4ef2441471e8e383b8a2cf0e64329c7170a8213c4a6e856d223a208441186e70dca42c484c875b0e821cfc329859d22ce1adaa77c39729d553b63028708a9d706441c487bca9d307348e654a1a43216528c3c2d1230d00ee0e6850500765282a73c3411f4953963769246a9c71bb4a4f403b80760702918c355218d439638b90e521624282437c7dd10de219485884b5246153863279318a9bf1d2c385870d0b861c9aa6ec6e10682428aa6dcfb329b33c4ca6bc2771eb546f61cd9319237905ce27683f702e5406636785a50e151e4e1ed87929c1b3ac47068e9f04da0a1c14290189c1b3834735828d04e60a2c80cceb71d1a305c6c84e0d9c1a364413c81a105223a3471a8eb70c4a011c19685b104020ba496f86489c1b010c80c820104760b9c73e929f1fee38341568e8ca03316042d88eb704f60a4474692d11b21274e37687669357171c80c484d8b4621324bec97d135601bc03489d292fb25f451c484d893640cc42686ba80bf126c819884d0d6d017602f820b00ba1382a6ac6952091534e009800b012d4e467558e1701e23682049c0130016024a9b6d36d27220a4413d8da4a9a3049c09f54cf9d8a3b1c1df8eaaa99b0e6c434512983ae451a0cbc4f52251042e0858197037d532e0ec9146a993057c0e480d7037d4a860c392a103054a9609f92a507d5217624d869d10b904f6093813ca98f35a42068faa885f198ca4f84db225e10bc2314015802a006c07246798cf219ec7e154c58c9a52b2905c191241615baa61c14903055306277920c980f0644603512183aa02348905259839e0e7c88783cf029e4962a5fd37501f552f683a903ea9770e940cd92431fba137c91481c686071f143bc81eb0af60c0a9ccd39907cd02be285835b0077062c0c38055007602baa5cd12d08ad52de027802901de01caa5ac143207d375e02a8095001603926d6cdd71b5952ce25b84bf082952c60cd872f21d248a41be4b25864e2c92a57d35326f2058c0e3416989ea12fc0b48414a2cb13fc8b248798e2e0e6c0c883890f7a0ee42608878a95b4634858947ea95715141c494548c431894310837ca953142c38654a79dee3c1c10f8ee09baf529c6eb827f050237926ebd4a71ba20a2c6eb54a7851a0a3c1418dca9b5b529c6d68da70522375a6d6c2871b59529e77f8db1050a3c4286cc72321b11bfe8c680e90dfd52961cc9102a94707340ae91fca9030ea403b547f88ae07ec25e9232a823196c1cc82cf282111663568821290251fa0dac1b5036612fc260851d0a3e1164896845aa157208485554a182ba07340e2549f8e5e1d82a4ec0290b2e526e20683e6a933) (ReplayFast.packedGroup 6 0x2a340298a21122e244c1f6830716ae04c403580f902da05bc05e80bb097e05440aa8169000e10442cc87f507d50c1e353805314420fb42a8944b16ae2df40358cf6809305c43538915123213e4652903f00920c1c96b8b4903a60e8c3d38b8116fe1ce488792032a2603745b1865b087a3b4a300c0df02850c1e3538ca5207e04c41f18171151a26f448a8919060e068c3008b6301ba037ca5a47a783a646d2183d113137905c6353830708b605c2323c7a702d9116e81f8131194a0f8c2a58a8d00a628844de819b26622d243238e6f23060fb42338b5716c613d403583f708221fdc3ff90b10ea22f4c0b7920f09820e541d28b810cb6116a737ca8d0712341c5bf4647994a0f8c4de86010c43119c5b146018f5a1fa40298a2107da2d5c27a806b20a505c6183854d060e2db43008b490d4e26f43108b7d0a06014c5108565122a24640b8833b067a1c343858b1b09a21bac2ff8c2b0856066ca38853a82e32a340298a21027211dc5ab806b02da1e8c3c6846716c6032c0b84621860e2db435386af21ea2dfa300c6a703a618047fc8b7d0d5e2dfc8da8393099a1d2c29c81be8c03074c35385290a9e06fc5bf86af16fa0d3c83743078d4e2a340298a21137a2dd42a184f10ada209487f864716da04e475983e30c020e7c183920f029e448c0b7833b00c601ac0348b571636422c5be86af0aaa2dfa300c9bd16ea2a340298a210272150c278856d104a43fc41185f11692079c8fe814f09be448c61d833b067a2df4a8a8b1a860f2db40cd8a8d00a6288409c8eb307c6150c278856d104a43fc353891512320e7c907814f224605bc19d806300d601a45ab8b1b21164cdc5be85f90c021abc7f88b7f071a1d3c1bd8621060e4ad267bd227026205b40b786fb02d1191e4de86a700a628845ba84f1151a150c2b6882521fe191c5a4839f241e15445e9c14f099a014c51084a7026205bc03583ed16ad1c762a9853a8c8f2dd454680531442150c278856d105a1f9c1d481e70336070c7cb839522922a32203c19119ed042e32d8ed8813f066c0ae81c90381014e737809f1f2e014c323409f825e014c5ba8505122a246404f81d7080e2b9c0ae94a3217e042c06b91590309101e0eb8e6f080e2e0454688792902420c5bf409f9cde101c5c089bd013e2b9c1cd80c7151a06440d987bb0f1a176e05f80fa813f39bc4de805316ea14141d48407170205740e694a3018a544c2ed809f16c5176e02982e188ce2dd204fc65b295a3a9c3c382f701fa0d4494d40539cde101c5c08a8d0a8615bc410882d231a42c43f38053018a12ec573809f1f2e0e648a4409f818a036c5b1865b28fd014e5468e6f080e2e0417089bd2a3a2b9c1cd819100a633dc5bf405389562db427282e1137a101c5c08e6f151a150c2b788251032208c2f8882101d2245c489812f0e520e44a8e8ae703224ddc25d90fb03624c64029871f0e3a053c2608157013e047c2ed81310276195c5be90930dfa49dc2dd859b17a5424e35390288caf142c1aa81888bb713942a190931e46127c01a80a10b46195a04fc40717022a340c88e6f0a8615bc41090fb0e3a1c7c27288250fd2245448b8919122652045be850b06aa062c89d90c700c6022c89b8b5702622c6c04f8411082a424c2d183e50bb64772a8ec15d039247f2a3ec6dd29510b861708ae702ba03b47378a8d0a8615bc41687e7241e0e547cb9148a69b155493842e181da101c5c08e6f151a150c2b7882101d2159c1d481ad07360644a2081b103c64c645b1814f096e192c170934d0262061c264927aa69b2a3405f8f2285c339bc54685430ade20b43f3833b06a20b841dd5311819652b2170c2e1163545be285916ea5af0e145464ec983220e6c1c481a90f5203a485892b3098247fa737cb4907f62dd4609c54d2995191e23f8b7487f7304c54685431692101c5c083fb03aa4b5c5be9363104242c43238b7f245e488415e8e168c8f547c3d583fb25ae2df4277840717022a342a19363069a208407481d5269a33645738e6f0c8e44ec0a7951c9cdf075404582e724fa049409880b91e45191e5ab8a8d09562db41c184070a862df49b1882510324c442778b1b0c26179c37e8ec91e4638e41458291028a39bc3238ecc9d931a9c098849b06724024764534d96fa07549a68a8d034e04c49428183163602345ab86130bce0e4c75f52d799b22b9c5468543269a101c5c0947d25ae2dfaa3ec6cb25bd1e46044818887f70fec4de455b818e523a1fdc3fb151a150c2b68821080e2e0466c906915cd12c6368916487f7547c5468543269a101c5c0855b096e12c425a84ed09de13945ab8b7d16da51f45bf87170f2215bc212882119b203a48588ae71c9e1d5c5b1864b07f5547e66c8ae710461edc5468543080e2e042b684b72a3b0e749594c1398262d229a6ca8d032233645734c13818a2a342a1840717023364573839d180d101e2038c1319b22d22609c40702ba304c5ba934d137a066c1d281c7018a3e5c546854328bb02fc957542b88be307a8bcc839067e45e29a6d403080d042e0ae81c9217e042c89b52afa97e15ba8bdc3bd01fa0cec8bd5113817e2a32802c0c501e2071c7b7c3950771304ea748407951a2b9c7b78b490322101c4de80bf25564014a1544078e5e2a345738f6f1692101c5ba819103ae304c3e08b7d0dda))))) (q (q (q (ReplayFast.packedGroup 6 0x1c357914b102a17c4407875110b221c40dc8b4903b64a9c5c082e120c5050e0a186c588fe001a032ca8d071215240298a2100ca5332310c15303220e6c7ea442f83b63fba0a1c551085e2dd40298a21151a2dfc2789347104246342148b63085a14dc2128007122a24643108ae705c21dc45a486c516fa0d0485d8395028641445ab921f018a071c266916d2405050e0a581432406035c0e346c589fa1b4421890da8c43014c5108a8d09e210a40a9945b241910be5468b7f0716014c5108a8d16ea13c49a388230f5618843c58ae7091e4834098830716fa10bc25384cb00a62884546919f072a13c49a388212162490ca058b80885f03140298a2109e24d1c4119099122a246435386c50db24b845c0842f28b51e2e0298a2116ea1dc45a485650922126448b8913033614ec397916717011dc600381cf071a3b12310c62116e9191e1a791a08c4312440a784c100a628840a98ae70aca014c51084f1000e066c29d872f170244741ca86018382116e087920e884f0dcc91544158cb62e021f8c5470f3d0b861c58a8c83730d0491d8c3a82e3203c28f91f880cf45fc0b640658a06014c5108a8d026204e45b6854b1ff5001e0338b4900ca001c0298a21137a11dc5ab84f500d60b845b6846716c60fdc0b88b7d068206e40cb816d026230dc1f184110c2a217c91d41b980ce2d240298a2106822d5c1fb89bd00d613d40328a8d0f4643fc30a87e1082210548be83e30baa2c6c61b8ca5064a052c19686d724da2dfc15f81a587120ef20b8c06508ee2d5c1708b6d09f2119c5b183f7137a014c510806b0a9a05c427a86d1060e436c09883e30c8d05c61708b6d00ca15347eb846716c612440d289bd00a6288423b8b5700d605c40338b490abe001c48a8919067a2c6c86286d10dd61bb4377845b170216540dc86291bae196c6b942e1937a014c510806508ee2d5c03584f50a9a019c5a48007151a151c09c879f101a204440a880f097e18543a88871082a05b42ea833b06822df428181750e222dfc376883b170106964de80531442019423b8b5700d613d42a680671692001c5468fef0aee2db4281854702721e7c5be881506821d440b6417180ce019400389bd00a628845468ae703ba1ecc7f78b6c80cf019454689bd00a6288400381a515ce1ecc5b6815300ce05c417087b90fd243fc0b78131186e41441f18b5708220fdc3104171937a014c0b88a2080cf014c51084f500cd0b8654689bd00a6499451041a580ca0e8c0e9839f0336070c5c08053144226f423b846716ae2d8c0358dd72a26196c6964065800e014c5108a8d16ea150c278910d104617c43cf8b6d0aa220b43c789bd07e206941f6806516ae04c40d0806b095e03fc21e843f050e37da0d2c3f1000e014c5108a8d16ea150c278910d104617c43cf8b6d0dae02f61c58b7e80cb0b84032800700a628845468b750a8613c488688230be21e7c5b68551104a43fc3f487ab137a245c48983ed17a62d5c035816f02da12fc0a8815502d210442cd8427018a02f40d2818f073e071a05ec0bd0a0302ec3b587eb07d5109e4de805314422d5c0358a8d16ea4434416878f017e03e21f8c2e100ca001c0298a21151a2dd42a184f1221a208c2f8879f16da154441290ff0f5626f448a8919073e0fc40989183084e2f4c907950301ba1802213c0070da21b5c5be907d16fd0fc61708b7500a62884546910d1046001c2a184f10be21e7c5b6838d137a0c1c5be83f10dae2dfc83e851f0ee10fc64de80531442001c5468b750a8613c488688230be21e7c5b6905116ae01ac03282e1073e154441290ff17a612bc6b3920f07e2025406f9502860f1b44a2542e180a628845468b75221a208c84c87ab05c20e0c5468543000e26f41c88b7f017e41da170cb49151a0e1402981e71d8901960298a21151a2dd4886882101d226f49328ae6800f2a340298a21137a001c5738153032201940358b5705c22dd4886882101d2393c2328b6285c326f40298a2100ca05c6035806788ee2d5a032c9bd000e2b9c0328b6d00a628840a986a7151a0fb45ab84f500ce05bc098903f060e2dd43f4933480cf26f40038ae7151a06440298a2102a61e74074924c80cb2a340c880531442054c09c84eb02de1e7487f80e9104a393c88682e116c501262a381390349001e4de8171000e2db40248b7500ca019c5a48a8d00a6288409c80c50d4e43d45bf8389151a0b6c05f80fd2322068a033c6a703a6019c8928b7e80cf1abc9348b7c80cb01245ba800716da1a9c4de8053144201ac0348b57163614040328b4906961e9c5bf86af20f22df2032c9bd00a628840358b5700ca01245ba800716da13ac54681390a8e05c406286a7122e244c03388530f0e1e243c5918d0be243fc24f87f70b4612fc0a8846d25d62d8c8fa81a480cf014c510806b16ae019403384eb151a04e42a386a7122e244c3d487ad231a43fc40787f7093e12fc0a8842690a705c40628852884f168c2368b6308aa109c9744853937a2a3405f89bd1f2e03ea3fbc053144201a458d806b16ae2a3409c8c3b22462df419d90788093014c510800716da13ac546813902e203144de891712263f2c759882d0b461e3c05f80f910a6019c035806503260654974400782e203144de804916ea014c51084f1151a4434412882d0fd243fc3c784990d4e) (ReplayFast.packedGroup 6 0x167c0f584051916001473344a5806e40ca002c713064e00dc718400183d610146458e670b6e402410884a51d1a000468f93f516c608fc74a8e891cee165c33d85bd050e17b4747883306520c3c3e287791d323a2c34e8004800312947468c8b1cce402410881eb080a000474c832d06520c5c7188e8f1d1600ac0b58287024e3a2411d8e7700a22882252cc8b1cce4024124831b1d120a1c74740019916399c0259009042207ac2028633094a39dc11d8241122a3a2474a8913050e19ec37d8e8f0af20c9c41b8e310efe00ac0b58000894b16746458e67201208440f5840500a21294718802b02d601d43bd87810fb60c0c745830f1d1e0a1c744824d1d2a1bec81c4303824e0c0a252c59d1916399c804821103d610141938e8f050e3a241268e950df616f43e5820483d7322c733863316da347c35b879b0422093411d82491d2a39dc74685970b7a283c74985b700960fcc24c84a51d321bec6c583271d1e1ce435d81eb0f8a21226c5c4a51d321bec718816b087e2a341878e8b0693049c1a444a5809616dc1f98499094a0c5c7188e8b005605ac09394d106061e52507c6b71916399c3cd824d1d2a08ec73b85bd16da347c028859704923a34108802f081a283c747881b1d3234c619683171c623a2c0b58127144301d4181877a903710342cb86fb0e7206042f78e31106a0c5440d93c71d15283e68f840d005e1c4e19383291c623a6438990328f37322c733863320123a4c3cd8e950b564fec1008a8d008e0ca47188e990e2640823cdcb6d1a3e322c73390091d2618cc206879b065a3a6419383211d1e3a3439c82390e922cc23cdcb6d1a3e322c73390091d26103401786331c621ae45468d8b0e265272364c5510d911c4e1948e091d311ae68048e930b3e4ee474c849b20661fc43b68e091d1e1ce435d86b90df61a74746830b1d151ade5b68d1f1916399c31989151d12244c1438e8f0d6e4fec8048e951d260c9c18d840d046e38c4746818302d6283a35bcc8b1cce3a241438e8f064e08446458e670c66245448980431d120a1c74783291d3216745b68d1f1c6200ac6eb8e931a621264187831b1d163a34093869d02d604fc3ca879b06061c4c73b86b7048228826ebcc8b1cce3a241438e8f06523a646eb8e0986020c3c7454dd79916399c74482871d1e0ca48108e9896db322c7338633007a2db448a8e8912260a1c7478dd7047e39dc1508e091cd7040494f4dd786523a648048e93061e0c9c7458e31060240825b6cc8b1cce00f43198b63049616d42db8e991d2634b45468d8b061e0c9c5b64d2d822634b212ac25505dd35ce04a8d678026030a696d4d3018533de0539046800301d4000804f01da4a7c7044c8b84ee3a6a61dce6b04ee3a325e9c7c503d52e063fa878100e92dfe9cc807496fb1fb41f34a8d951a364c6c5827b1b352dd67338e7104f639b21d6cb75051a0eb25bace9704e63b025b6ce311d16126c180883096c700f46454b5796ae399c1458e8e96af09e413a8e6c8f971f2c2f74b4984921c2a58dce9504f23afa573ced5251a3b32546ca8d1d2e09e47604a8d852209f47474a3b9db63b4437d8eb894431bec74a49bd937a362c1358d86937b0a041378e66922f3684755826f1d35245648a828904fa3a2248ace9704de3a92489cd8d1b3609c46c5461d811618723c4c0c9032202fc16d80fb0dff1e1c3c486ff0f56501a429c1d700ed20561cb945890231f843f490ff101f52cc0cb480d827242323fbc19125551e9e38a90748f4706441c4854325591e7680484ac8eab0e6c98c47218f7e22143dd880501921934a3f46f18ab60de488b46e99cf239a410b8d208d93012c9ac46c583ce078c0ae920e8d570e6ca84461d8a161872092c2e70116049232cc3f708ad195632d92088c3b0d740c545bf8d5e1b848eb44c3858a546224fc56b0cb620848c690b12466331220ac543017e0b6c95743e5870a50c2170c139093d06562a9812989221b2420e84350e8d02960f086f080cb014c5108a8d014a019409c812883270e9451d40a5814a1b145ba41438736467a052c065014a04a66838b6c817b0b0c1de40a580a628845468fe500a628845469335000e02942358b62814b02945ab847b000d0296546854300a628840328915123244342aa88230f56029428e81a7070a2d248d48175170248d45be40a580a62884546910d10461eac410918d07ee150c278880f093e0f9498a85a3091a155c0328735198a487c3b880a5017a064c0a881290a424bd4261869d0eaa187437c85bf0e421ba2052c0a1014a012205ec64b00ca245c48986590caa47743548b7d25061052032c00700a62884546891712262dfc2a4814316da04e4275806516ea0b8435986ab017a2d241c493471042208c412918d0f5617c484c90ff2306069c0d1849f0e8214740c98195006a11ac23d8b6316ae331490f86170ee219648ee4771809e05540b740bd96fe050c5b68a8d00a6288409c84eb00ca2dd42a48007268e208c41287ab21fe0e3405e848f034e2b9c0c781cf073e070c0889258817b02f454642e182862db45468053144204e4275806523e22dd2032c54d02862db45bf800700a6288454682e116fa1d445a4877103a22b9c03294ab17020e543c5c6ed24851dc61708ff916f91d460ed8ff885c32a340298a2102862db409c8b7f0a92)) (q (ReplayFast.packedGroup 6 0x326261dc4ff18752dd62af85031ba50eb61d68b748603073c1804dd783224b52606c39d181914ae298852b09c136ee6d58dbb04ee376a6e4d4bf0ad9367639493868ff74dd43fd4d998ca22e6a07cc1a901f236560c7924e8f37054c3cd4d8f8a061c2243dc54320da130443d4d8b81e238926c4c0470401347e1c98d1e96372c6c6cc4d4789ce17847e84d3186461c22697cdc91b5609ac6dd4d2d82924542694d347096a47fa692c64d1db1348e191938b040134868d191929a3f0d3c1ec4d1d84b24bbc1314d1b85ce4ca230ec15d0c39345e2aa915c8603066c394839f071e070c1e9837b06020df2688c56b07ee4bca684c2d1109d218695f8882832b1ca40ca485f832250623d2c3f70c9a4d0c916461580d6178488c885f10c218543d2880e99f708547b4437986f2156a645c3f105c2168c93a445d88ba19b2624c399230d30ee0a484ac8eab1d548534b6da962483a546c149060d2886368903e941f42c48c6864d19f524561cd891480770b94a1683b906760e5401d49158c9a1c8406481b492270bd4755484fa2821d6a424c3411019206e37094108fe702fc6d047f1a11246d23edc3f70c9a03249698e4e8f970e5ca5547c5872e02722acc0c907ee054c2ac81968f3713d43cbc06b24a91db60f981f104b51c960c888668e270644247905d036106360c683808d7703243cb944121551ae66a98d45042634e235bcc49066118be39290288bdb0bb40e783d68bd3075489a459d805e526a2bdd4bb072254422bcc019004605946e944a59e5a08ac78f43eb9dc6351a1dfc1d527610ece0d78821069312dc2b6430d8dda274c3178762813b0644275809c86030c34a7a42fb87860bea158d2a90765095627880690596032c07e87870f1a46344139360836f151ca2a405f832206da002d1af1fdd000e2d286870c9100066458e7500063b2c002805f000209c475585b7061e40241088329064e09f45b1824d087e34246c88d991b3e35ec6c786fb02d60d22121c16b005601d202fc003000209c413d8c8b0c66017c5ba8ebd1d420924804400399160014001805f863639d2001cc8b1cea017c001800504aa0c9c1948ecf1d6a00bc71c816b04860c3c75642438936167c121425580be00bc002859f000209f41388327056236446bd816b06520c3c6cf82551b1d0ac6193802f0b3e4fec194824d061e3a7c7198ea91d3a05ac12ac49b0487049c952405f80060014000827d04e21c4c02f8d211a123114694405fa7ea0ca47678327061e38e41218eac80070014000827d04e2322c0018405081a0ac402f831b1cd2361c68d83c702360952158c3271cd2361c68d811b0082030c94f94d31c0a0ab42f6405f80061034202800104fa09c4645805f1c5a345c71a8d7b1c66092c01e93ed0226026c04b92a11c7a015c28586fb1c5e07ae1118b1c80bf322c73a8003081a1014002800104fa09c4194805f1d5234bc0c08d9e80bf000c2068405000209f4138805f1a4a3a7c6c88181849600f4696405f89360014187803700061034202859f000209f40c081eb00be363a0f5c6fb0936010c08d82431a46092c04b809b2542015c0af90c709fe07ac73d4243893600dc2cf805e8303126c01b859f000209c474e805f86020faa001c005000209c464580031cd20ca4193831b1d5238cc02f8e9e8007000c002800104fa060408d838d05dd017e37d805e830306046ca83bf05de1204178418185560acc1588d891b3a4e846bb4003800209f46458003004e00bc0c085ed0486361c68d8113253e0ab47024243830217b413e827104960ab42ce418184fa09c47348d21047e17a41568e78800700140008271191606042bd85bd000639a473c823d047e0ca474f84a51a41000e0c085bd0af6001464585ed0486092411d8e7d0652000c742424399160004138827d000a06042bc85bd0bda013c2bd82110b3e39941218c3b07ce1fd43c0807502d638b419580031ce515e635b8e750b7a08ec6c485791c0d1ade2de857b1cd217a473c859d047a0ca474f84a580063aa20c0c211000a000413e827119161ae425286b71cd217a473c859d047a0ca474f8ea90df606041938e328d6f129410880050b3e1c4c35b86bb0bdd1c4e6458e748d7300142cf800104e2322c15686b90d772df441a46b98422167c2f786b91cd239e411e83291d3e1bec75446b99cea1ade124823b1cfa1bec1948e848bdb17b468e823b1a3517b6122824b1cc917a67348d8d1c1600f473544a58422000413e827119160ab4252859d1d56092c73a459d9a3634846848d110af3010c67b44a5a9362f4c3f54005800a000202fc0370b3e1294426805f0fe618e42bd88370bd107ae1118b32800b09ec76240038df6167c017823907ce1fc43f9876d106e1ad431c85788003322c3198e6703d610140008e9300063a342ce8a8d1d1e0a1c74482490d720c84718400380023a4c2cf81eb080a322c73380050c66322c73381eb080a0004749859f0bda1adc74c8a8d1d1e4fec39c8e950df61ae471883151d161a7435a8849109e1de43f983e70006500235cd3fb1d2a00dc35c46b78b6a00141008043151917b60008e9303d610146458e670422167474782871d12092c11d8d1f1cee00bc0288d311916399c2ce8e8f050e3a241268e95047639dc2de80011d26092c68f821110363a622cec0011d26) (ReplayFast.packedGroup 6 0x233c49d89490d5e14f2467c0070dc224044678e0711b5233e00388a987324882443c3f91c121c540038e33128225344b98ed51152237229ec9010b1e162444343f98a7a25040cd80070dee2404008858f0b26008c00f85890b06006446686db07f2380470a88db1bfe233a70ac6e11c0f20e441090b10ebb196c1cc875c9c032404003819b128214f446683f90b261bdc2c186db0b1e162449d89491bff1abc443c6710cb63f1a1fcc5930dee160c36d894d110e25944b98ed511ba37fc0ae8edb07f207244534dff929a25944b988dd1092230a63ec49b1cc5318e370922f0eba0e644a4495592aa253a5bac6c52671250646389410e5e38242a8890892831cbc704853d000e13bc2b688230be223344a0914b125125064588935874a066c00f801902ba500c74448d187121abc39e48cd87c2124c65f48a9871241f2441c65b245d21b6370886d10751d461cc908e80bf163c2c4866b2751001e00390751242318c48088830ea222a44a686ed0f16527c63e8b75072a192c241814f0912232c49a805f113122a63a88921210e24c2444c26906f91d46631854d18c611fc3a88901110622640648019000e007c0718c6308fa1d4c480858f0b122504333864d1c551d464908c6312021d44a658e2f111223444dc88b90322054c23e847712b61f6c4a748899242318ca6587511202222444680c9111a22a400c8007003e038c3a98c63120200442c7858908fa11dc33388d5119a0254326806b1a25222663189210032001c00f875101c624046ff87512996222409c8011004638bc0a680d11c0537fe0088c631242532c0118e2f029a0064003801f0ea2038c480875318c6163c2c4847d0cce22c406484eb0272496c700864d1ce51e7e27585470f6e1ee42f890ff0f3e399c8914dd38abe0f84249854f247d220e4908c630a06001c48080110b1e008c00f8589003211f49678c7d1262199c1cd855f1ba622c42bc81530dba4cb444190732566231a6e9c64d1db224540eb889498fb24842c785890dda19aca4f4789832206ca085c3850f11001e0858007122125c60008ea4800f25c463e847d000d31f64908c7d1c5e24042c785890ce6539433389310c9a00440e68023029a398c4589079118d31f6934892092e3042c4b84c63821624424b8c47f122123d62a681d11ff123bea5690e291db02347f448eba0be52423acc38d285d1aee28384228967034432d839d096606d2085c9210d76042c44a46bb9242042c2b38dff0eb21aec476893111d6240432d845891d7159c08587590d7623b448088f511d623bc3268c7d0ade4c4441048eda10e078a475c47911d613b4065865b0cb246344108fcb268e23b235dc019003e1d6400880230d76053c92289010196159c0088023003e006463e920b00f11aee480875901960064085801f01c616241078e070b1e32c43388e150ca2196c15c88f512e21aec23c89568eb3042c00f801902ba1d6407291fc8eb30f842498cbf12521d6473c893087f313941c4856f105a1f9c41190990be220848c6849d10961cfc39e80370a3e146c38d87190b3e318c802921f08aa0fe43c947a787ba154486d87a71c111d6666c856718fa15bc41090b10aca142c0ae8dd30dba1c5c3ac83950d8a03140088023003e006403c841511f937fe45889211bfe417408580110046053400c8095003e23fc03c890900d63a126ffc47900ca13c448089210ace37fc63e856d1042042c0f39087126219349884dff82160044011801f003241740a68dff00f241e609c89089bff007c00c80e51202032c6ff47378e6e460a83bc0d1291d414e81988c28217042ca7989288217042c82989010b5224c2085c10b20eb0044011801f003249121d5c8230f560eaa82ec3dd1fc10eae97a83ab1ff5414e2c4858f0e5e4a04240866a9fab0b0c3d1410b9202163c2c48fd529ca19c40858930a0730e3468d4fd58b1e16242408fd50dda19ac8744fd58902073c480858f0b12199c47e83e1092632fc49480110046007c00c807912621c5c0e4856718fa15bc1c4882321321d0431988b112620f842498cbf1faa02e481c4fd583920044011946d0aa20534484806502723f52823c38928c940e688688230f5640e40988139060e242281cc1a3071224a2765c66b1d9540ce0a981912585405e0cd93308767150c0c880c909661ab41d94ffb8a8645aa7f2c5e31f5d21ee1a1887a9fab19347314fd18d5e076476d49598d5e25627cbc0d11c553b564b286af12e53b4e4ad86af12dd255635789549d9f1abc7e34ecb8ca2385275ac15d22753ab61ee86d719493aa609c8e5e9d2b3a548da4ea79eb63de41388fb29d3f154464c4e9d87ee4a2a74ac4cb26ae4242747cc37065a3292745c73f213247221acc50706b2405a744c0e5038d3a1609c8d189cf7230403589549cdf163c2c493b10cd531e663c936c9cd7484495948ed87ba0044011801f003223b420e921c98fb31f446985490a8e39ba63ec5411cd531ae63e8c6a8c3b072430e4e6b8a8614fc7354e7982ba32c273bc0110046007c00c80789ce711f423b89509cdf0f744b5841d12b139ae1ee80110046007c00c88cf083a236a733c6a706763f8a71ac33d287d38be1ee8e2e9c671ca47044e2f8da232923e0c1e10f8138b609885532265382e923857898771b4461d4e098aca066c9664e058a96))) (q (q (ReplayFast.packedGroup 6 0x22c61d294b0914f150c905453d89ca14f2452c549208d04960ea812485c313ac17047f183a61fc244fc6ed1b1d000e30f800287e313ac1f8489d9922001a44dc473000d22362a88fd688eb11d4003488988ce001a201c0070805221e39790c890ff0f6c975486d8ac249c240ac19f1ffd20363ab912d0cb11f1612d817d04b91f06341938f1f951ece2a18e6a8f5b06447ef47978fca417c2b746e9870a51aa35cc039253d19be01c80ab022a030a333c3290f39199678382251dc116fe14182891b0d089e37485bf044e39922dfc21d04361ae22d4c55122d916263328f8a844f089c73e450d8a1a16243378235046635222c4c50d1a8a3c7c11b8f2c8a1b14342c4821d043e357a2c4c50d1aa608947b4450d8436088c1108d56894b129428694a70436088c77e44a58b121294113822f1e4916267708edf046a3b92286c213043233ea27dcd63042e3c2a271c5650a76134c0e0445995f22bcc3578af6885f446c26f90e887ab0e7c06d933885ab0e5c571405f87324282029c2db2291001e0038e7712020f5402f805310722084074819111fa06e6068944882170b548bc40e386a2546a029c00707aa042c73b805f0322014c07181b9129223041a0842f0f8a2582217c8c109ee0f7461b8131102906e602f88fd000e39dc02981b90a1a22c440689088373001c1ea8e7707121524085805f00a6038c0c883dd186e329409886a7034e1eb440c90ff037222c2071c1ad0f8224f2029c911000e042c494847d00a611f42c986f70b06381436d847727e2242447f86af09c5017e02f8911021624a4071893107aa16a448040e3885e0f5448093a90c96116444a93a90742038c0ea834d1cdd10be02f891081c7240400383d51cee017c45884fb122102564ac896a80bf042c00386f70b26160c2df86db085e164c0858583000e1bdc2df83dd0db630dc0988e050d4e11f402f858f0b12199c73b83d5003206b400f80e30322042c0038901002211dc04a87971136227c45384f30bc20fe437094768f2f03243d987970e42193473d8d128f2f22f43cb89508f67255c461879789e6496a390c0c929721c8425f8e4e8b7f11dc1ee8ca51212042c494800707aa042c73b89011fa20f746528011004605342df88b712aa253c09c87b31c7a076c44d45bf87ba32942df847d201e0044011814d0dee3b4c9f885e110da22e40a9847f0f2e26e2436c6af118204e492d8e3903b622922dfc01107ba3294011814d0dee16fc23e93f110da23044b781390bc23972436c01107ba3294011814d0dee4fc427188bd02a604e48698e5b081a39722dfc3dd194a1bdc23e895b27e2138e2f08fc089670b6c355410b98d601942df86d511fa16fc36a84b307aa06b408580070b1e01dc00c801f01c624042c484e301923b2a271c3d512022274271888c8b7f042c2c785890b7d12ce085858f0b1212cc2dfc66712322404692893089673a54085c3d5000e240425985bf10da2444463887f0216225243fc8c712321bdc0088023090a214c9f888ff1d5a22c40a685e11d522422436c4b311f916fe25983d5120223f427188c689670f54480886d0966001c1ea886d09de1b5448088dd2926208407485bf03aa414a2dfc86d07aa1b542df890090db163c2c486d50cce0e3c39483d510fe21b44b6854f1a6e076c46e874b1d5a230c45386a70f66259243fc9670a9e34dc0ed874b1d5a22f446a889f0d4e1ecc4ad486d920219341c78fb507aa06b400f80191f2e038c08681031f120a146fd45bf8966229c633845889f7054c06894c089c7150c0688397180d0f561ea90750336007c00c847f09f6138c47e44fb81ca4cc2271c00720ea13ec271819b1ba616fa401cfc718fa3eea271d07509c61e9e26f92468b7f22c44948931068213dc1ee80110046007c00c8079109221b4825890889c741d400f801909c60e9488d920f03a20392286c3411161138e83a84e30a1a443c47e450d83a623f2271c0070dee41d42b286f50aea001c37b90750aca1bd427c84e30336374c27d8fcd072a24a448488b112620d042df44fba0ea159400386f702ba13ec1ea85050de90f561ea891089f724d483a43f9900621fc3d243d5a0ea0fe466c84fb000e159c2b286f71202007c00c839f07aa073c443850d01ca483c3d388ff09be0e3491a8889000e382c76a48898b1e007c0cd872911111e9e3d3888787aa073c1cf819b07ba007c00c80e5241e133444344a9a1b60cb425448db862a0c5c25743d5873e007c00c933901ca0e7c99c830107ba0f842c7801f0b060e341ea810505da09a4324933f0899233e32d94ac910f163c00f838d110d13ee27d86a707da13ec00388cd12121abc49448b58936361227dc7a7071a13ec1cf819b07ba163c00f8887910e22d46dc84a8916b0e3418c9304910f0e341ee858f003e36e486d47a7800e22c42778909118e14f609c91f087f341d400385650dee24044a083f90f4e253446788b50a7a232c88688212162196c63147a78ace250400383f90a7a066c443897311ba0e2441c882d0fce236c4618341076e0e543d384cd1f9a071c08781e68f4f237441c853d12e60e2441190990a821e9a46dc0070aca1bdc467c15d09fe1bd2443c3f90a7a001c48088871042518441c88da910f42c444189288a7b154c71943f9800e221c1fc85930dee160c71986db1282) (ReplayFast.packedGroup 6 0x3bca653ceff04f63baa652cef1263e0a347814ca184a24fea64dc34f25c53246981820098db0e3c6364c8f801e00840a69294991b3d146468de704de3d62646c28504da37124a8c26f04da37a24a7c94f191a323c1378950991f32347ab82851b853236143828904e236f238ec4910e39318e0008c8718c63a92643c0011d2d318e1358e708b7f318c2df8e710502366a631ce6920e236324a0c94118c532162a984ae98fb31f47804c7f8c3e1a1c8204c6398c631fc147947898ff369c13b8db6801b006c00680c298fb3d1c13a8dd48c1b421c1d0860d203a1bcc3b34c7b87423b1a453c4c1114d2cf659e85e116611ec643a87b1034502160ea8085030502060af808098eb1cbc83f48a58aa213f486d42138a9221e41098ec90f6e426414488a48427064410940af8396057405791e698d70b4403246118e5e184238dc5430dd2014c20a818f18d5186638d86190e8131ae06291ea869306240c1815d03c506be3c3878d01d2209c1a481ae98cf1cbc1c04c6392823bfc7a182751ba131561dc87dd0fca42c482f8d2898870b3c61fc399186745049004c0786a20cca5ffc269016a067c29d4bfb89be132c091812103152fc653a833f151d24d649a900317e12fd66dd827d051e3bba45cc2f1094a24d445c4bf1867a288a3c8c3510f212cce28386ed23b128461cf89bd871a0f4a4d5c54923f525ce0e6815d246125b6285835523490f261e48eaa882313d43f490ff24a610421f3c59f006a0f9a4b3c0b101c924d65899003163921760008d9b1d2e09d473848338aa24572418c4fd09c120762d5824d0c1d1fee2d5824d0c19107e893841f09ca13ac52747d7a53e002499e45158a2a393a3cbcf791c4a1e561508f328bd7425c7fd436587be001c23a80e10cc2118a18fc7fb0607150c2b542358a8608ae3cb90d6843f1bb42818fe30b4e1c4210ec5490e2a149c3d59099034e470439f421b8b62473a109c39b03e731fc8ff4127837a043c0f1403f86a636a2019c281006609bc65a893503e6325c9ce822a806700cc1428ce8806700fc0f9826f196a14cc26784d109a61314194831b051200cc0f78493024e174c9ce823f03120e441c6836325b2071c24081dd18ed07be1098cf2824f133c268821a80670a24262803f0652134418d870f04de32d401981f30922133c0939009166607bc10dc5b10926080440e85d283df314c67e849b19dd049e144831b065209bc65a8365007e07cc10d8cf318a633e46678cfd19aa049c2cc85eb03de20ca10dc4c5007e0ca4268831b0e1e09bc65a81f30a66133c26984930ba64e7411f818907220e341b192d9038e12040ee8967137d084e67e86fb19a900fe019826f196a00fc109836506520c6c9fa8289098a134c0c487d70922314c6018cef199e33f466a8031093605aca688a110f2a09041818ca6842700fc14280578512337a01fc693050a09bc65a92d9072233a2019c05704360a141448033126a337c18d8cd480670b5c1428057043a084c10d821104de32d424882350066313410f8c8717ea26f4184831f190a326c01f85a50c4a1244646885d09361cd44dc84810c9108d69bf896c80af015c655422b855230e20f7c7792801015e02b81ef0b8e08a410893d4845308d4115822917fd08d65fa8237191d07be108820880af08d44b9826f196a08d424980570512300a02bc28517e209bc65a82350926015c1088233046e07bc18d828919a907be0188cdf19ce334466e830b13561f5c6668c4119b607bc09380a1009e0f6c24d876b0fd620c25f8c32906462ff41198cd08faf124420d8fea892707d424a84930c4a16c42ca42358b8e08d4119823719a60c6c1428cdc846b171c3eb8bff046a0a144b647d7842215fc9f9405783e609bc65a81f50926125c62a87d7180e171c628823717e200f402b802501622fea603c7d703e63154108897317e208dc62889ab17f70aa461947d7850231320f9c1f304de48a465a421f8426087a0f9c1f304de32d43eb882f050231ea3ebc1f305420a0461c41f384de32d40f9831b0fae0a146519229180d1f5e11e93e483e709bc65a81f3245220bc61f82a1194107ce1378cb50c560cec5fd81f9050a0a2491487d704d20d8c1b4801319be31040f982a11945301618b837a8faf09bc65a9229180a310a3e4c7d70f91310e4178caa980f0a846204c05853e0a846214bfb84de32d4914882f050230e41508c7a937b0a041428c88806700cc0188c4c8bd716ec11a86fb0bd507ce319861f03e525ce11f93d692df05ac602421f843e323a4b6cbfb06362ff20f9c495092607cc2e6820b0b2a07fc19a85ad1925259e0788c3492c3133c262843f0845256e34589598c3e19aa4abc491092e522a4aacc4f02d62ff206cc4c501b125461368de4929f253c4a88db704f6372a4a8c29104fa3cf24a7cdd11e8609e47b9494192820a04144826f1de525064a08db104d6370a4a0c2710506369249ac2810512324a378c1910e2e1bc248cc57f0b0219a2070c019003e0382480c389032233b247fc3bb20ce1d6a1f4c3c507d204340de88ff08e2078a47fc10d078a0bd246ece491aa205ac7a848d586e231d2461c12d0299230616782d113c122f66bf8dcc917334bc45c8ef704de3bba45cc28104ea3cea45bc9bd23e521be063914c8bb70b7c2ed484d873621ba01bc0371099)) (q (ReplayFast.packedGroup 6 0x1b84064880c8e4326e45b78b7316e20644032872116bd1f6e32684671561145638b8ca889eb36e423e85151b7213d42a6817516dd145627a8db903a62b8c544806503b2287436a930b032246b436a8b7289eb36e40ed89b903b201d44be84f513f622a455e8ac1157e421c281847708ce2b0c5528ab10e2e1934064879b0ab2430c40644f580ca36e40e98ae312fa36e40ec8a1d0322076c4dc815309ea11dc2338b7316a61f6c5af44f582a6076c4dc908707421cbc3b184770dba2ed423384f50a2a2f1a4beca8900ca36e40e98ae31b7225f45b88db903b626e43788b7292fb076c0e981d907421cbc3b1876508ee1bcc2338b71149225f45714a49871a1bdc1a583d10cd6307c4ad8581277a458c1c5860b29ed25f680786f713724f148ea897d0c2635bc9e18a491fb22f12092c0c5024936e603a8b6a920b2a942f089049b6f5144a2387429b633de41e28fa69b4b19344064ca98a9251448aa8fde957717843bbc3f705a61dda482c9fb14d22a943cd8ab091532aec0e98a6890cb036c00347b58a8615ba362c0bf05b646aa2adc08d19510c7e035817280eb01d454441b9a576156a03ac31f00ea06e443287b5168a1b140328b7316de0e64a1088048f6b21945a287b5168a22a4362c56715c64734a0183a50d8a26e4062841491532dcc5b888a916dd1ed61c887b50a8611a45b98b6f16be0e64277930b0cb642ca432d4f3168a21944824b9f87323152482c90513720b3c5b98b7112130e645cf4905921224148b78ae2973f0e2462a4865a9ca2b8a11ac399046906e603a81b9063d042e1c2810a8e0716ac2da870e83731c0c5a28865173e06445b78839104203a40dc91f690cb2d141c88da50f6a06442a1839710ca36a640280649b4b52145b98b6f11f30e141618f108e071c0c61e8b4511f22e7e5b8895f9102019247ccc3d06aa142c94894e30cc2197c32e878b2342001c1ca90cf12be23e43ecc2c90f451c0e0c885430fb20e0c1c88da5290a1c0a3eccda90fb22e7a6d4c1910a8642b46d2948510ca42a46d3c38916e12e7e0c88b9f17460e7432793191042524c25b84b5223e06c26d2cba309c62e8268dcc6b07710fee77683bf982e329a05dc463000d01d618f8da51a3601d466c8ae280eb36945b983a916de0efc1fd8839104e210c416878f104a206441187ab0daa2dc427783a11206241c2a18167071a369c4dc82d3018e483407e92af0982055c0ac802901761dbc3b587990ef604fc2478da90bc2178c03a4da98d0a1ce437e4da7869a07541e943bfa752192c3308b5f076626e41a683a1077d346e66c8ae31a361d4c1d4948d07f62dbc9858839104242c489e4da5a10e2dcc66c8ae329e6346e2a18191073a430438b8b70981b208ca494b178e2e47fc3ab82b9054e3c9a440c39705a21e8a271c54318190c7e2718a1d063e2dc4544910d105a1f9c41080e9168a0e24481890728862b8c8b38b7329ca2dbc1a082c3034918de26f84cd29d917b613093e104b90c7e50e84f116e24d1c4138843104a43fc40c88230f9a20840748a89071a0c7c5b9908707422dbc31b937b00ca17b45719511110209944dc82d31a3517b62788153233e48342f682a5057a4fe45a94637a10e2dbc58b91bb16a617b43d38ae28bdb40cc6d2431f89e24d1c4119099104242c42a08a89071a1c5c6eb8ae3073e17b444089b9063e2dbc31b82e90eb10c7e9179221054e196c15e8b5f063e11945a945ed9512150438b8dd715c613c49a3882521fe20644119099104242c458b8da716de17b431bd45100c918d631b86349b4f48bc8dd865b16a636962328b5e8bdb2c5c1cf8a89071a0d3c2f689b900d20e2c05f8d691bd2024e049918a9b1f118c26e920e9aff3f7c6afc51f28a1346e1c58639017e0a52440c1cf1a35138e2718a89143a1554886882d0fce2d141c8888116e61ed4032817516de0d048af4881a21a20b43f38bb300ca2d14408c399100b0b748a444e38daa20445b987290aaa159c0ba841f291a28742718a89039e26e41cf855502ea52341c98543221a20b4413878f108601945b786e11abe0d2c40282bf18da18cc327934e900b1ca40cd837b0aaa193c16991090d021754319924b062e098c03184c289c70e7c0cd81c309c6031421284291b1e2af455f8ab10c9a35fca568805104222042b685112471363e062910d104246340328b5f1aff19340fd48118daa20445b94d5fa78a41b458b4811943a2a2490a8ae28f4f52eca8845df817e068a280c39d29c1104605f82c51ba9065e3d3911a826f0e24a1687e30f1a1f8487f82e500d620440cb816d01fe10442ef815102aa04dc2804d578c9e0b448de4d4587223bea59fc077284a26e2408c06b1022069259ecb3d167d2f4610c8d448cab1c5c1ce80d10ca9228e327865117a1061628281cd02ba06120f2c1e51d55222e451888b0712225a6a9c43f186d35266b48f1304623eba697cde91f6634a613e8f5a9a4b036ca8e4bf597ea3d3c6dd82751e110f560e783d499571ca465590f29a2707541ab928499f701442de932e8993132426585d299f31ca41bf4cd392a23de49af8dd4999f3d046e782791ee1333613782851ea932ae294837e92a325447ad82851b8d0a666558f3505323c72655c297053e3d72653d3af194e506c7bc4ca7a61e09b47804ca59de23294653826d050e) (q (ReplayFast.packedGroup 6 0x1ecc2ad924701b6096e3798c1e83830e940cd872f0752026404794af04b60d7c2f6860b038210bc08381e48c17023c1d2819b0e5e0ea404c94af04b60d7c2f687b30c161eec60f86f324851eee06d811f2671096e252825b16391ece1d2819b0e5e52bc0cb837d0702079c184830f04b622e4081855a811f023c3a3c3a90e4b065c0f38721821a156a0e0c3a903ce1d9c26f81c10a721d92331ce371d7a126c761460b8752043a047c3a9011e043e0f38196811f182c04780990e42198c087842e8e431c840f2c1e521d11c8604c808f0cc717049aa901c811f023c32fc3a51fb9023e047860b81b6156e92381e5874a137c907408f8b8207943358c1f0e5a023c1878381874a066c1c0408f813217040f2866b0b02182c047872d183e0e940cd94af18ce0c2412c41e58b82307ca88409d83221c8204cc099013a0792115c433088614ea113c1e3254102763768355273e1a34a71409983ca11f40f28099013a1b2c35381ad0dda1264a7192430cba197c1b28395219e089c647833b22a6156c1c488be844f0e0c39288bb1faa22fa04ecb33262606b437684992486089c6808365072a08ac19d809d0ab60e24a3987b314a1156e85e8a1e845708ac83d4099813207921b2c3e106c9106633080068633426c9a3422b83ee003c01081f1029a0cd204cc6ed248e089c04c821f87122baa04cc6ed248e490c1ca80990676087a113d4e30cc2001c39786ed07221b2c0ba86410a52312c443421fa17a2b9204cd4e30cc2001c37683a9248e078432f865d01321c2c47190ce81331bb485a94e30cc2001c32f865d248e17ec302868f27ca026486788868133005c00781f111be026411341e580ca079411584190dda142c1aa87110baa3f8c360821f187a527c18c855b03220b9432592ab22ea1eea2adc6ed293e1e2c1ca855b11e223cc3318b030eee11dc57e455b85ca192c1c4855a86331bb4a4f83190a160d5438885d51fc61b0410f8c3d0e8e06444e0889511220e2433187f7a8a626da3a3c6ed293e192c3c5839513420e24168855b877245d43f143198dda142c1aa8711043e3f8c0eb912908e6149c294876120fe156c0c18a1d0632307c1bf44198a161bb42b1815d228e450c29284e108325432115c22b00c91cae395928084572f1c3a381e5075253940f18c3d09ca151c2b6882101d232a411583890fee2baa115c2e506aa13942a3856d104e210c416878f0a161bb411583950ece192c34185d50e1e1a9c36786c1109604c40c1806301fa511447388e30cc6032c5704ca9933622044e04bc78e8e0794a728c3d135626ec5e2d44515c91d1e03281e50e8e13942a3856d0dda527c32588271086142c1aa87110baa0b44341496d8baa1bb416883b9072a47143b348c18a6606fa3a3c1e50a161bb41aa870d0d9e1c443a3872f20fe156c16886ed24860e544b688c113570e245bc48c192da2de41dc87df0a160d5438686a7135604c40c4814f29d62b923a3c3550a1639e44868cb283cb0ea43a381e529ca077493441e58e8e0794a728547143e13942b683bb904203a44ba87f7140907963a381e50dda527c3c5864b072a443429e8065105a209c35387e710860b441dd91e10d05079646094e507520bd40f24b3f872e06da50ec32b063a3f8a3e5c46514311d1ea7287468f3f18cc2ea867e8e8f53cc23f8747140a019450f888114491d1e23f874700ca04e42a38ae5221a2084411918d0f562bac1c481a70a3a11ec2358adf15c21944662474782a60eac3a3879f28851d1e3e58b788757054c0c8919f07564432391c54f25061c8c3658fe3113e1d1c1a9820c88b70e140db43e5872e0e4e3d587df1a3506660cc80df00490b565b78a1d08b613d416a81e1178a2b8c1a08b3e85ab2f1422d813708e20d0416a83e507261f7222dcb6f143a2f1c1d2813708fa13d40cb924703ce137c22d4bc7826e2f1423e8b7306820e645b5838521752d4e1c891a6920f19443f9c0cb0cb104de5b7813709ea2f146dc890716a62b8c23381cd0fe52d4e5e284f5026e36e448394e915c5241e42989b9070a5112481c0d700c1217e1d28b74826f04dc03241938336153c2af83a522563f7426886f308ce47b209bca1d16de2f1409b89030682217c0c994e716e5064e0c9924703a21b7423b89b90c2a2d4a42fcbc50682217a481c065143a240c5b7485f90be2b8a481cbc506822dac886882d0fce457a09bcb6f143a01945b88bc5178e11fc09b89b88dd315246af86e8826f0d044838903026e11dc5a94bc7978a0e241a08b6b21ba44325e2c4f516892ed6858805e96bf0fe43f4897c957f06b40ee81329563054c524c2d129dd25f627b806b22c1241617383d8915307641e941afa696031c0d74085828a02121c9c0e9072520361c683d88fe719b476c87f18fe2196c3278bc48fe343bc5ed47db8a6a14dc1bd439395c640cc5af41c5872615540e247218192409a27ac72109ea36e42a687db0fe21ca41c7847f14d21d344dc84450fe51f6e6dc84f50fb649a45b747db8e4236e427a847d08ee15349538ae3202e03142338b7116e64c2c38b8b5300ca36945af47219b7213d423e847724d215340d687211a6e1ca41c7847f0e9a26e423384451b4202fc55e8905157d1c866dc84f508fa11dc934854d254e11fc4dc84670e422af45608abf15862a9455887db0e2e) (ReplayFast.packedGroup 6 0x2d542ea806d082602fc24d81a2926b0e241aa850b0c0a26ec1cc82cf07721f743ef90b1213247fc809883a924b0e6486b48ff8e1e1b748ad48f3a2821d72440cb7b170e13949a38755905a1f9c41187ab02ba1c6c4e1461d8c3a13ae07e847d09d5177e0348b1e89d713ac5d980fc89d703f404785470eaa13ac2ef8b7913820e6427282cf1101177e3aa84eb0712177c50f839912ea22ee1678c548bbf0e2409c85df11730e6440845df871226ec1cc82cf07721f7c3d585de89d713ac5128a1f07320e24408c2c318a913ae2a384eb10222de41cc82c311030e148e3481189d6151c1c4881110cf0e64432c2c3238d20461cc871707120b0c427865b27811d562a38b8716f6289c1c484e5268e04e44108823231a1eac0d3851d0902270c234847916d23a745ae43ab8cb6387207ec3ab21ee03f21d5c3ab00c912661da90670eb90eae1d584991f9620b43f3808f10223f2c41687e7100a1b961cb8aec875712647e5882d0fce20441d580fd0e520e440cd8c4b0dca12647e5882d0f1e1f9c047880507520e545ba89c3018a176a372d51d10ca45ba24cc0fd0756023c3aa8b7b07520e6416883a70932078c17a8ea289331b2c1c8835516f62204098833907520e9c327839909320e147d186e51ca6246423793aa8eab0eac0478b7b0a8e0e141cc815d0f521ecc098851f2462072436289ba8757219c04783ab144e22e43278755140922e650f83ab8272219c04783ab11030e143d44867811e03f4440854710ce287c1cc82d109ca499c8e34867811e03f4433888196f60e147e5882d0fce0b440cd83910e521b2c1dc839506fa1554440924b09a64e749074881816a32fa3c3c14f25e91cfe0c8839b03310eae1d58a2680f7057c03d818a8dcb2b9416e88b923790eae5bd83ab15d90fc6319928681fb019404786e511020fc439f89c1170e03f457590690fba20420ccc3850d8903f609783550a064164a51815d039a25cc1ca9273028a018c06280fd0f0e283c5b389251252066207ec2e501f922468ca832e8e7f019439f808f0dca22041f889c3112251a4576489186aa0b941c4850320b2528c0ae81cd072a03140c583b900c61f8c3c680fc82e3151c0b843f180ca0fc451283f1011e2e1c433c3851099019e19e806900ce50b21f8c06507121eec1f847b1817e1ec4a2843f191021b9404789c30712023c2a38a270272224419d833d164222ec353817190ce05c41f848bb8e1617543048b5d0eee119c5b4489185ca06943f090ff08ee4e9c0b6488180ca22041aa88bb011e1b9444889c116f23f2c41088272162210ca5288f1a2121b742ea939e9177023c3728b8711231b9c44848b98c9a2d82448c06516f63f2c41181931385220637280650752079c16e8912909b04e43d447758e1a1dd438847a985a20e643d99483077112868e984a08dcb11fc37246e787121b9a39fc71707121eca373c7170f660192372c08f0e7e0e241c18b8716f213947e58821104642c42f886e50dce2bac3aa875b8c9e0192373c50b2a3a07240ae835503163ae4084918e8dcb151c0328923124e28941cc864f22061d6c37386e50e3e322a39fc7a90e7d12ee27287551f96471c41082a909751ea62a387a9073622044268da891030b0c43c8b788f532dec0328881170d1cfe39f854700ca2b9457684e50f511f3e1cc8aec8f77193c1cc87171a111cfe39f861d8a1618740ae951d03920d5409780d301b63ad40c58007252e042489b81f103ea22da39fc73f00c91ea61688399238d1cfe39f85470f52069c09c8a25144e287c3dbc39921c91ea63d487ab2162208c7e58b7900be2dea3d9c64f0732342239fc0650a3e066c2a3873f08d6151c3d9851f0a3a289c90b8a1e8f67147c2a384eb0f7618041ca87b716c21ecc5bd47bb829e41bc19d835325ea2cd45b08b7b0cb60e6447f47b785a2471a3d9c64d1a111cfe35387b310ea1cfc5bc853d14491ece82f88131f960fc450f47af85a20b2459d47918d2e0bd220cc389170502660688e24811f10640478099070a1e44a748ae88f23511423f89be8bdb1b0c6804419813217b41c2854716ee1394161850d238d0d7e1af841923d11d1e16894fc8bdb026404794030bda0e940cd872f295e26fc0ae920f0dd302fc305c3a50cbe52ec33087d71bda371c1558db48bfb05143c845ed80ca0264047815d074a483c06294030a8e0b445bb945d137d0e4e187894083cb0344813408f8132023c51141938f564264374408f8326023c04c8ae9072e2cfca2194ab07061edc5c185f121b21a9c1f84193811e11f4047819303ca0ea414a425ba48e096c32f429588fe0bd20f2c09917060e940cd872f295e04e4047809900ca0b441c4872f0c7211fc4df80bf03461ebc3e7829504ca54441c0831107260aac720408f8132288c0f287470132288c04781e5813207921afc72f16a5023e1d2808f0132288a047c139011e026424c841f0752151c397819b2a0252bc5bb856d104a43fc1af816f25ea018c490833b126a09842fe861086bf0ea40a7911b0902079a047c08f01320d7a286c39715d10d7e51181e596ee0eac574408f87521c9404741c1823a042499c408f83360e94397808f01320ea4a5781c106be182c21781e503ce041c130850d16390d7e1af824f0bd9182e1d48099011e1ecc305922910bd182e1d48099011e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x841498b8680431b4427e849117f21bb42bc8473110e005c01081650806198494089d30a4e0e54253813110d222b22b7cb7b09d71b4427e8bf90dda15e4239890d110d111e1d481e315c62bb402ec6d109fa12445fc86ed166615e423990c52172026c02e8447110d13865468db888e713f436685fb0e1110760338a8d00ce00ec0948473011e138420e821f15d611cc2758aed140a2394470865289d711cc3e744e18076019c094847315ca26ac19ec4e109d61b74862833c89d7505c0c8906b09c10cf619e8a1e89c32de45bd8a1f0e2e1882239c4750dda158c27e84910da2415c38483550bf6221c00b802102ca100c33094e2888f07c422388de828f051c2d441958cfa481441f851b21f105ce1cb94568253019c546812900ce00ec0b98195083b0a4c51283f582862e1a149c407144e0e2488688230f56402c247419595d62814032854307121b4427e910d10461eac20e882d0fce2fe471a8ad7218a1bbc37588e711c614720b9c03b0252019c0b9895f10c505ce57586d102e60cec502910d105a1f9c63581a482e713f4376870f140a01941c4910d104e210c41687e712d904a60338129151a2de40328ab1143d04a601d8ae481c7123c38987ab096e3032033c08f1b7100ee07190f7011e04a40718067007611f4368903f02620e142754015802a3f4a033c47d16e21b9c01dd4e500ce0734a5180c5214a26e45ef847d0712258c4b28bdb00761f748c6847708ce2edc5e487f10cb1019e440847d02e638bc0cd94e50aca289c368903f0262152c2488503170e24b4032838900ce2c841a9888d096a1c3ca3885f70d4a1472071c08f01c606546dc40e3811e36e454680e3011e04a414983f5138228948868053905a1f9c02943f58252038c047829307120fd41cc88ba87eb223c449916712e90a4e6dc8a8d1b722de41c48293143d038e0478881032a038c1c494e5170d038e04781291102038c3d94173a9ca270a071d4e501c605cc062815d0336159427e849112622e1c496888d0aa211cc25a8b6907ea13820b9c9c307522dd45c3839521ae23ac3f240e38a865394248819b0aca24c44e1892d111a154425a817300ca038ca4b451d892222342a884559fe252821fac3f508a905cea72817288ab150c2b7882108aa208a25ac6ef21fa3fc490c4455a31a115410ec4910a3a109410e853a88e745743998ff121fa294a1dbc5510d7d04a647a8129011e36e41db819508e612d41c48a24896b12d423983991022289225ac473143d1076294818f23310ede094841d070a13c42a1886683d307a41db441d811e04a46dc84b507060e245bc86d1033612442b287290aa6107421a8fda896b36e4149c19b0aca0e6448689110da213f487381310f5201945d9829316f20cf438b83b7a1460edc26084b5230122460e88fee910353945b947b3a9ca2dea3d7c2ad1eb511ce0ae81c9029248c219ec33d163104a647a8128832b15940cd81948253023c09494e508e62a340b9d05d0336159436888a507da0f8c5bd8543125a11a41498a2716ba2da4590806f02e50a4e3688551111a13f4248860506a651c4387853b085643f2094c08f0252500c54684728253023c14985550aca478c0cd8729025211ca149c08f29ca0a4a300c389170d0a4e0cd847309221544235866d111a1594311829314be29643d78a44852715940cd8473092222342a886230f6613c42a1838505260e54a1391c6852715940cd8473092222342a886230f6613c40cd83850c0211cc0a784df20160a4a3d9c66d17d22f8c5e587af8ca218e47e146238c46192239fc07517ad11ce03a8bd8852731ac8d88b7301c70cec82a408f8a8e038c239873f011d06fe09881a281c71ebc0df80e30f662e0c8c48ae883f307e414947b3837e0e1404787170f66213623e80648f5f0e1404781bf08fa038c4408a2288e70e1423941858c9e28ba06bc0d7030911ce071884d08e626fc0df8489011e0e6c0c880e311221ebc3de83b909821f7485894a500c922460df81d724fa04c42754473909a038c4df80e315d204bc0df80e32a3a035c48e818583ae057485f8473000e0612426c84d01c626fa426c84d091206fa426c08f01c622444c0884d13d1224604781bf01c6220452a839905a211cc521936511e5220609c84eb8f5201920c2d137004a05140c241bf870a06fa25dc891066106fe0df808f09ca151c43341bf81c62dda07ec39710c9023e071808f1709038e07e847d01fa13ac0df80e3070a22041cd854711fe12ec2418b7891ff151c43c8ec9042621f484c828928c92206241821f0732120c575835515ca139484f911d0d4e51f2071c4eb037e03f4047848308fa038a3ecd0fd2749038e5c38aed01c62dec59086e50fb1038e1c483a916f63f2c410882301d21eac247813101c6053c37292b281c7142c07181e3246120ee2038143144906fe07e84eb090606fa30ec4e510c9120e8d986cb07221a4c3a441bf89d603f430e815d039a450c29481bf09061224285835512e649cc02a93d924c60caca4a461d8c3a13ac07e808f110224d42728fcb104620b484c87e710762704029c39900a520ee1c4883b0d4e23fc49289a505922e7a47fc3550a16181447f493596f20d542858389126a26ec1678b1907320ee43ee87df0fc242c43d590990fd247fc41d86dd096a12f435391df0e1e) (ReplayFast.packedGroup 6 0xc9c3334407a2f200121c0c72f070102161a6808488071cc4352410182021ae21fcc84900090b862a382e087eb13d454c414789fe051a1f7c8390009008637b8020872704448a2433d87121c5c2a480050736480443e90990e820cf4144887886370c6c691433d8a923b220adc4d902b5023e468808e843f15849a6421d8a921eb200ac0151fdd075e828832b07d906963d58fde81e303c468a401588fa005202fce2505423de200ac065002a07340eb800500be06944e08aeb170e24545b3846d18922d6a0d2c05f002a07340eb854b22ca1a9c0d2946908ee0e242a4800515da2b7c37087170bc213cc74541a59336087c4e1405f802a07340eb805f138205240028aeb032241440a48c3707c6152c8b286a716b6178494c87b92555063e2f084f30825017e00a805f029230dc1f1854b22ca1a9c1728389000a0734828818f0bc24a643f0884107724d44341418fa88a2b7a02fc0150e5e0e240e681d70a96157c2488467029230dc218853b031e1fdc4cd405b872e266a00ac05b002a0014233805f034a295c5e68bed0682206a0d2c05f000a11dc0d28a5f189228fa0d2c34126421854a738bc280bf0194002846708ee0b9402f8a191436289c2f0864d230a492202fc2e5000a13e423384770a960d040d287dd0fc242c43828b5d24922d4202dc3a9002a11fc0ee800508ee119c02f898313d6277c4f889d70682016a02fc0050712017c4bf89ed0682455a02fc00508ee13e423383890336152c2af805f12f626144bc864d0dc21c5c92483f724ba087443e405f80be001423384770336152c2af849106820e4c0d282bf0c460cf21c9c54b09f21f743f090b10e0a276492489d0867b0b0c31c8f8680b70cf41fc4015875211fc0ee83a503361cbc2a5849100b6457400a433d8a9613e43824129832245a4002c00502510c7e06380cb16010a4e38a90cc800b341c00241fb86220c4c81f400580421064002405b8abe152c248819b0e5e14ec215842d074a540470484f9046a480c012920f00b63ff49c0805f8db20fba002c02117060a4c002805f033611f403287bb03f62e14a748a228427032c10941fb8a9612442af87bb170a1cbc29d915d084a2d94065865103f620243c78cb708ee2d6217ec3730a750a4e002802115d251a45c14005800a00844df889100bd001602f854b000a44a4149400580422ba4010839703220ea402f800500ca288c1689301070a1ef2149c021137d08d60a585a8843f0e242a481910736211438b86a7207e04c482d42138cb60e64167892511e6213c3ee84bd0a364ffa0dfc5490f5642640df94bc830b196c3f9417381da113c065943a80cf196c477405f82e604a4033805f095600841618ae917060e5c3d1417380be05cc033812900421d4c2558bf9046a13fc0cd815d025e072485f94c91e921bd448e802482e70e14033802102e62e1402f9403074a066c397815d241e03140c2814909fe150c01083a9295e0b0c1dc91c70fc613b43c68213017e03dc031875f05de3db43338d551639084e82889d4830b023c03a417380ce017c1ca809f02ba483c0628021082a26fa094c021011e2dba02fc021025205cc02f8a4f14162974203839b030a023c01081439a0e0b5202fc021043e017c0b9814315d1017e10f8173011e008416a805f1612054c1cd92b30f7e22141098be50aa61b5c322924a843f05cc0948021161e0bf45f341738042288c0b9856500be066c0338729011e008416a855309221b5c1c8924b0c762ffc1be8395070a13c42a1886482e704a40338021170600840478389170a247c48d91668253019c01081290a1a05ca094c05f0752087c14981e70e5e0e940cd8b75085e446c09494af0cc2058c7408967052e3a42149c05f08ea087c0338543011e008416a872f074a066ca8086d305860a4c20c91c6852713c4511421f80ce017c1d4810f0042023c16a8a23221a20848c6872f0336158c248855108d2121c29d8b6516b2109490f82bd1989061652d919f161905ce0108a230042467c5744129874a1c94751405f80ca04a402f817300cd04a6094805f00ce023c0108137043e12ac0c282358832008411a89be830b34940e48184843f00845c240bb87be0f8405d412980be019c094806502e7023c0108137095610642a1821f032205ca10fc02115d104a601094030cbe156c3a381ab074a0ea417a8f7b29760bd47a382ab1e4d017e0108a2300ce017c886882101d20084a218ae880bf0ea402f81e700421d1c489405f811e008409b8d070252019c02f802114ba296c52a82d11211017e010910d104242c45c2806500be2e0a094c72f032e491c2ad865f0de6036c08681030cd6307c30f951107260e02033c02116ed00ee4d18aff0eee2c12010c02100ce00ec2a584b080770084033803b07523fbc23f81dc80cf008487b80210076023c6d38ae3288a11fc4dc40218042341c033405d87324272010c03b083a023c09484e100420e2402e821f03220e6ca3981b101d220843da89aa80bb00841c483a903c60174149831f14be0fd45f4431f8da213f41c4947317f20ea437684eb166615e423990550a860cec443888b117e476c4a9429387121cfa02ecb1100ba2c1a010c021052636e441d875306790a4e57186d115c62b942a18a0513360fb4452846915be0f8c18f8ae08043111c6dc856f0a86)) (q (ReplayFast.packedGroup 6 0x840c794dd05260b52018c03107de20b43f38053072e51ea029c05b00a60e64002805300620fbc41090b10eb6543a029c08f072a01c401883ef105a1f9c41187ab000a0174029801500421b9403282d1027e12ac1c88137070a457c0ab839102b23de4126812324fa3afc098810a82b3155404585ed0722238c473839506a2056412c82632056171c70d8fcf057a36b465285d11ee905660458351024649f463489fd026220543b381a3200e2d5a0abc3a903c60bd41d7413f80ca014c1a8803107de209c421800500ba00845758fdd2486192c26f93f915be02447f4875f02620cfa085c6fb1095016e047848100ba00541d481e300b605cc083c46915c1029e41687e70179023e01883ef105a1f9ca3d4071870a017401881d115ad00c61c28031014e041c029810b0956023c1a88211002a0e5c0c880051216243c5b585471766019416883e50f7a0ee467681a7029e12fc260815702b21f840668131027620643f488ed0ed62d543bd8070811f00540c88005286e0e5c58c8b6b059213a4158819901a24f0403240318586005400281070aba06441cb890b121e2de42a4890129d646ac1dc80cd019e12dc25c84c102ae1f743ef87e10f5617c484c8819034e1864018876f0ed61e643f5813f0d5e505404786fd093a1c642cb85d907cd0e2600a8ae4820f005402e8ae4814f0e1400a8bc500bb029c02e83ef105a1f9c083405d814e014c00a8399070a00143a9815d033604bc02e81c9217e34941bc94c9071232bc486802487131b84a1b838916c101761618399070a0014370801500ba0ee447987dd2162488c28f85110d8a278423489da87130b0c24c4379800e036c23a889c821700544dd40a780a6029c1f7882d0fce042c04f839528f5042e085835107520e2417a819b07de209c421882d0fce00142a1838502ba00541bc83bb074a1cbc42f937900ca0b7440283c9136a02447f48b2504b10f267bb93f90c720ae44e083911e410eee1f7882d0fce208c3d5871a8713042c0cd83ef104642642f88821231a00142a1838502ba159400a8021075204bc1a88379074a1cbc42f857b2a0203141c4889513820eec91480b5016209a487485810b0e132c26884db0d4217f42a880251372015494e945e87770e940cd872f02ba0df463383110626497c4da87630996439c23489b9136e505428d921e876b0e1405e438987de20b43f388230f56057438d43798eaa0fba085c3ef105a1f9c41187ab000a042c0ae871b13490cf62f38bb8814f014c19e9403002a0b0c19e80050752066c1d2872f10be52bc1bc82f5137602fc3d383b50712029c6ea43b5861252ec1c04389a86e3daa1bcc3790679029e08080a725ce09621bcc19b074a1cbc1bc83a9002a217ca57860a86f3005405f89ba86bf15447f6433f982204da19ec01516f5041e1cc947a80a7041c0298005075200540f0807714090b8e38b9450820f0014083839911f20e140838399000a1b8400a83b108320b0c52683b50fba42c43ae8469148107a63908196820f005450f8a2707de20b43f3800502160e14029801507521c9450682c3077a0cec0cb83a503361cbc32f855b020e48a4815837d061e319a029c2e312ea07a402983ee85c707a417183bb07dd0b8e00a83a903ce065c51341e9802a287a0e8c2c9080d035e0a58551081501c603880d683630de49114199867e470a0c9c1f1263505462f083c8802b11fc161801480770e941af4015870a0054394854f07520e443a687911ef1005601d815107360cf4002801500420ea40cc88530325066600a803b02a206c42a3839b067a06440cc89c083630cf45b8419385aa116c512415183260544575854d2285064e1c2803b0732005401082d502a2063c512405da94a419c02e418f800a04e41a081e882a3001401d801500420e240a884890ea204da0a8c03b071200540028c430ea226e206bc4e90bc248940c7403b800a064c0a883a910a600ec06b89c0832705440c880d7083a0e5ca3981b10f7243fc512800509d204e4a26415181ae00ec5c389c102a22baa06bc03b01ae10740c980050752214c23e800503221abc1c4839728520cfc2749081026201944d282d114920ee40a784c10fc2497c40c8d471369064e06b819308390736171842e83270e241cb819300ca0b441dc87df213218e40474193872e0fe42388a1b01a20b0c48040d781ae107401d847f07f2064ca74899a832725d4502815183a2065a06bc41d00760fe451389c315da24b4a8e812f01ad00ee01d841d0322151c1cb81988077107401d819315d603b40e690e1070a53a4512892302a1073639783a5033652bc2ad80ed0dd1064e20e803b0326073423e844705ca0192223c47d01da0ea423380e715c2032c17a8e1e839b0e2400286af0399064e0c983f9140910be19f917725fd064e23e83f9074a11dc50c81930dba490a0c9c00500ca351c0c98858807718045c3842f01da107400286af08fa0734585847708ce2bfc2f0803a839b14140ae81cd1db646dc7624155a2ee1c020a8c005068204e42a384e923620ef4260815102aa1f7c3f091390f5617c487f90f10d62068c170816d081a21fa217c41d170e0fe4513441d802a008423e813688330b44a528399237d0f263268683107a463485887a4802b341c00a403f8d9e00fa1e3c3c707911056081929e8827) (ReplayFast.packedGroup 6 0x187c32480371f5e01cc79985611bd2028c6758ce90aaa10c47ad82bf1f56531c2cd8855055603b40cc82f4806f170401b4561893a35a42248c4528123eac7d7823b0b3a3ccc3f585bd17a513ae789840b018205d46748ceb088a11046f493710863187c3458bff0e521cbc48c8648855f0ab41578e2488431ebc712440b89d605d4060840b1ad2092c09085a8881710847d785791e6605d40608fb303da37a46748ceb0b76389405080ef08163eac218843b055a0adc2b08f5a8b7705d40608fb308423ebc0f68de9245234a22bcc175018213ac11d93e489d73c4c0ba80c11f6610847d781ed080f0a3c6f443db8d220e4ca1595130b92491a0f6c5970ba23d6c0f6861b0af23c4c2038211277240247db8fab07b616ec6b493bb1e6616f427545bb842240247d582390b3a3e543f5832106161de472b93e91f19101e2e88f5b0b7635a49dd8f33055a101a2ddc5791e26010c0398f330ba23d6c1568cf71c4901ce03185cd0476082c804804d1f56531c2ce802f0fea1e0403980ed0b531a4417945798ba2535a210c17501821084799855d1bd23ecc2bc8f130b560934694858d8c5632422bcc1750182108479985470abb17447ad842f0ba23d6c157cec507d20aac7d340c19f6a0abc0608f3304a70aec712939d2a1503061298faf02ea0abc060849d047650248048de91f56531c051859b10aa03b41f7c69705e503061578f13018238949ce855c81830fbc78982af018215767ad8275048b11146f440c184a60abc0ba939d1c4a305c6f480c1048a1a5c09082f281833ebc6b48d4901de030421e94c684a705d4129950b02ea0abc1298f331f6a4e7424c441da7ba3892157cfb502ea3ecc157841d1eb609dc789824b16c615fc9eb950a883b10745b1900d0b023ccc81d849889d7088c7ca8321061613ac72b441d9f663c4c14784af1bd10abe7da8fb30c2e05d46b4855d083a3d6c0f6827d1bd231147d785970b760abc7d594c70a1a00bc3c9821104724ee47ca8fb706161a747c642afa01208ec157441d9ad23ecc0ba900d1e6615e47d78597044a143421d80b502ea40347998ce919d6235420e457982ea4034799824d0d32126408882f28abb35a47da8fb302ea3c4c2d0828f1bd2157479982170af23ebc2bdc50d0ade12622bccfb5042e3ecc13b8f5b051e37a424c817508aa095c53a445599d633a422a456f808a33da22ad03b0b1e16342c38581016a04140fa80ab0d32110c17a88d508aa0f4c0618009270915767d98f13051e37a42d08fb508423ebc6a4843f0a1b35a42bd8faa89d73e34810869d25b912be08980391fed10860ba8253848e4f7a0bacf790ade13ac1298175095e16c401e9229084112be2578f5a89d7094c0ba8f791f6a0fec01e85b10ab9126615d8e2488430804712823f0f29101e0808e2484a73ecc0ba82530a1a37a2129c66f1d4d08de210825282eb3de46b4856f02ea08da060c029014252dc3c180c0841b0a8c7da922909d505d621e84451f5637a44a8802f01ea05d47da92291c4a028406087850fde16747d7820d0f2905d62228de9087a3eac22084991f5e1a4c203862521be171c12081752091083634385c10c3e090410684650cd508de7bc8fb3046e12fe1448de8846f3ecc2b78f791d4e10fc25f8fab0b3e35a42bc8faf046e15eea63859d222212c22bcd3fb0482101a14bc2971eb515be1fd84e08ac323547d344d989b23d6a2aec201047e101a2a9c17d03cd00de39a824d103a1fec1009009080a1bdc36580471f563edc01b8e568a8f37a41478fb2888f37a42238fb28a1b0a247bc44eb85423892129c68d04a513867bc8fb305063c4a26cc2971e6512fe2e88fb4897315fc10544b18cea4eca257c29b052e3894799823f274112762d88b6284a7170412991d0893308dc14e8f5b0c4a10342cd93b5106e1dfca5b903b1c49102e2cb94fa8147028c050840b1eb512260818ec4890f0474762447385523ed2236c2b51f69116e08d8de8889f048c76242c385863d6a223c28f1e2510de4c489f500d629da217c2ad1c49107615c8fa68833039c1da8e2488174e74712440785463cca1fcc7c315450fbe79983e785763ed21f2d4c71f5d0f263278388877719b47da864f0ca22f2a1dac3b5018e03444e343b5933a032c57843af87d238921c4cacf0ca22ae21c2c2751bd10cfe4c680c9152d04fe09f897685870a747da42b19af6365c24d8d9e85270b7c0a8426380023b0212cc2811cd9074601c8d7280b73c046ea805b18f9069e0028b12833336c4762405d80ba08720c7c0c7138505ce0ea83d882b305647ca4125817204920acd3ad1f4d01768aa805c82af0a6c712413f827e269c03789c4827f01ac0348b228253193c32d8b9482173e5405ec3cd1d89023e0028b4480e300145a6405d8a92418a029c005168d00c60028b4e8043001456e4015942e00161c2803102520e1400a83ef105a1f9c0188005068202f200ac389002a0fbc41687e7006200141a083b4802b014c1d2801500422de41c89511016a32fc26984d116d9008601880050682014c397819b17f2059c01083f905aa12442a8853b016a0e04a88831106260c2418784af086e10d45fa405ba02a0a3c7c34053800a0054018838505860d0402d839116f60e647d280530c8a019202dc015070a00145bd8c3f16f1014e0188167000a))) (q (q (ReplayFast.packedGroup 6 0x33ac6748029005a082c7ad804f056a3c4c17981050709013e0148ce919d6017c016820b009e3d6a105c62503da19242aa8174809f3894236802d27ca017a016c109057e017c014802d273a3d6c0d58fb504163b12016cd690052389401680ef048900b66b4805f021208ec789802d048e3ebc1088d691c4a013c014843d1f56531c140410985363ed41298f79021200a214dc2530356017a129cf7900be3894239821b843620bc7ad421b9c4a0a6c7bc410b82a613c49064109853a4e747ad405f80523ccc02f81090d16094a084cf331ef20424799805f1ef2086c01482a10216389210dc0290d0e042202fcf330052017c10d825384a63ed210dc2bf00520adc9ce82af1eb505663e4834480bf3ccc7bc81091e66056402f8f790052086c085d229194e042c4a8421b805216943068c7e82b30b0c0ac8029273a10647ad41598052086c7bc82c31e660ebc9ad826106760424014861f08be001ca89912f0e5e1d8c1ca8158875f3de401481090c3e117c93042c39c4a3ccc1f38f330f2e0ade7128ceb19d200a422084310f5d0ad611d8208855318942d88c9085034e6c2ce4241a52a433a0bac62502e908f600990ae841b322465e8281183105d63948bfe82af05d465e410ba58e502202ccd811bc2126c6f3403989a6062201bc6bd0c5d00a60148fb302ae00e48068f79006e174425f40379f6600e4014810b02ae40347bc823d1f6a00dc1ec83d10552389402c84be806f00e4014810b04823ebc7d98157201a1a6c7bc867b041a389401b8005058a0a244e484891bd1042e01493e5005200e40ab8fb502161072106cfb5021740341548f7880733c4c7d9803905063de201ccf13021600a41238faf1f66084401c81568217055c7898fb3041a042c15a8faf0073101c08d8038856b4f7c014420d9e263ecc147845b05dd042e789810b00510166081805884170acc6d8410b821608b4117820c82af00a40ab94db04763a9a0abcf5b0052082c7bc82b52742055a15ac20b05863de2106cfaf27a635a2105c02927ca3d6c7da8ec505660ad41d78fa680b301640de93e283db15fc2c093fd041506660048d6680533ccc0148f7903320a8471284e11ef1066601484d91ef100a60f68f331f6600a415f820d1f5e10647ad844f0cea3ed41ed8e25056e0662227c2e900c900e62cb85d11fee3ed402280390a19106679982bf055f0aac0cc420d80523ccc7d9824d04ae3c4c1578f5b080e17447da8455093107b60f68f791e66083424341ed83da37a401484190ce6111e22782f4883300dc00280bf088e0bac2348691138e10647da865b0cbe273a223c44f02f107b62238fb3005207b4089824b00723fdca6c41ed9f5e3ccc2cb821103da15ec7da44e1a4520422223c4471ef23ecc25f84471ef23ccc1508e2509c2121c2448420890f0a5c7bc44479f6600a41268f13088e101a093cfa7024e3b12223cf33090e19cc223810505e9111e2238e24890f02e415f8037090e389408286990c4e05e42a192ae890f3ccc223c55d07cd10be26f9114884302ac97342a38ec252248974179932600144e44029805213847bc8fb31d4e0a247cf8de882130a8c7da4029889e00a408484211bd23ecc01b842f088d00a62408179021200dc00284211bd23ecc1478f130052121c4d3834f0b41121e05f803682f304242108179088e113c6f48fb3006e10be80480bf135a18e421791711361111e210844682f312047d984211bd204241478f13006e05e401486210aa63e54a7b85b516c500a63398de91e663ecc01b8d6900521a647d78597201202fca638cfa82f302fc4d741099e6605e408485c31ad2171424384eb0b8616846b445c59e6604242e18d6929f2121c2a945c3842e08941108f131f5e3e542d58ec509d6043471282bb1f6a16343d744eb9d8a0bde1e682f682f33ccc084817909d6121c6b444eb842e08947898faf09d63ed4762810d093105e679981791ad20bdc2e186211f5e088c08545c38c2e0bda0bccceb19d2085c11282211e263ebc7ca87fb0b8a170c76283cd02f2079a084c48102123ccc30d8d690c423ebc11185531f2918862d58b628c37089430d41099e663c4ca7c8217043235a47d7868f1f6a0aec71281090aa73b141e685528b432d8c9fa85b50e15141e27e85071fd510be2939250838f05740e34421884210bc2e88f331f6a1884179442f8b423ccc7ad8105085d189e5d280051589168621082f28387079c0e14421884217447998fb50b42188608284988b4317447da8fb301564b9c0618f13008a00e42d08d69042e143430dc6991f5d1086a6d804319ee10847994617817a53e2305c5d1275118064aa8cd08bdb189c33442779e9a3e4c13b8f0487d717b41f58f2a8bdb17b410b8ee31e0917b669d82151ab917662ec8f0f1a7608e478245d98bb208b41178d648bb33e441188d5c84130824103857f001208022e6c28f1bbd16ee10382090026504a2d4c49110610b2616489888af34fec100834f0d9e1c2a167c2cf05920b2c4e442cf935a0b3c59345619a621c42275c5ab2039102e26885310ec105d60198c18827b01ac59840c199ce336c24d8c4e814707d47f8407382d604f201bc1750182102c345861f09d612742d88d690c9200dc7d78073042208941008f3300124e8a039c40b087a05d4060840b09d612746b4868b0b62) (ReplayFast.packedGroup 6 0x343a04ec6990e15017e0a880c9000a017c08484670a9a450c609912908ee1cbc04e8407083a271c4e581910dda079204ec0c9000a04242338c13168611dc0848c130a9a450c23e846700be03240a8872f013a0e0c0e6854d0212450c064800518262b7204ec00517562bd45c68b950dda02720a8c0c9000a15340848467182644a423b815102aa101c4e389cf07ee19541c889cc82ab04242338c1302aa05e41c8821a82f304242338c1308fa03240028155172a2e6c378815082ab03240a88383039a05440648191000a042423e8c1308ee2ebc5c68185248241da0a8c0c9000a1534084846708fa450c6099129083a2bc457a8391000a2bec1508af8819304246098a830a9a0424894898b08ce2a1c064815500be11f41c1806502a21f741728a8f1ede1e2a064c1550a9a0424233847d182644a423b80c9152a2a5c19f8aa307f20fdc22b88090f7e0e740da40c982aa1534084846708fa450c6099129070603240bc899113320b7415a40c985b607ec0648d5715710326064891501ce0e2433682f51c3907ee16d8acf156a0324073866d05ea0eaa0aac05f0212119c2a6847d2286304c8948477070610745378a6314da299c0aa86ed08320fdc53182e50f16527c1ca864b0196115ca27880882ab299c1098a7280bf0e4442681fb00be00142a6810908ce304c894847702aa101c4e385e10a2d055642681fb00be04242338c1308ee0e0c00281cd173205545c441fb80be0014084847d0a9a450c6098af508ee10642338af122522aec4ce41cd8192064405f86ff0bb5017e02f810918261534894898d08ee2a5423e8a9d08ce0ee20a8d44126a21ab202fc39100be0424233847d08ee019416e8a91150e2a140e6863909e6178403187f880bf0e442a6810908ce11f48a18c13225211dc1c181fb029230dc81f83e30d4e054402f8ad513322abc567863905ca0fd4a0f405f87360a4c16e805f1866113a149c179159a0b6c61941fb82a20e0c14d81fb05262b5456784c1056d0a6e56089b9088e2b0a149c4e903f62b544cc8ab9155e2b3c35785451a8e03242f0885722e63a2a0fdc39b211e265c55b891503f5054620e8a6d05ca0542084c47f02110a0656880051761086e55b8005173107ee5d68005159906fe57c800514e106de16a8ac082e31564868879a82130e342a681090a0615dc0ee94e5021243dc233847d02e227dc0028a3512ee28ac5188a370c9a1c5c6db4171821205c40028071136600145a7884d000a0e0c1c2417188fa119c0b88383036e26344cc87bb132506de2338171036e2a4c1c187bb150506de233847d07060a6c54e417187062a844cb8ab704262b520aac5e107cd04261c6839108ce11f40aa81bf0a9a11dc1c181fb03ba3fbc2bb81710996490c1ca8a83021225dc1d78a30821306dc0848af683f706fc397847d02aa153423b855f0706491c0cd855b0cbe134436e86f30a760314a15842507022a0c0fd8171043628c45198a29146a28ac6a38801243d086e5a5810982122d320aac467000a2a3c0df847d000a115455f898b000a27dc1c18455000a055410d8a6c82ab0d0400284770706156c32f9247018a192c36e86f328560e040aa81fb091105561a084f7000a1abc978815510ae0b948c68ab50cb22aa20dfc467053a2d3c23e829d08ee121c38b81bf153e272c5d58b970c9a36da0dfc47707060a040b8829313661c5c05f81bf107e21f40329239283a413a149ca9513f2263454b8b5f15390a0638b838305021514a0a886b216248bc1fc8139052628c21fcc3f91539121e51a89cd17622eb45cc8b5f171d0a76233847d08ee0e0c14e8005155e280c569899915722b3c4be83410ffe1f9ca16429d88ee001423e829d090d122655e861515490a761c1829d00c9121e5668ad115aa2ab4500899716be2ada239c005151d11b69008b4a88bf0ca49fa870e888f12cc223445b88d2220c5154455800a2a42227c915156d05465398a6702a22992223caf3000a29a220ec99d000a261a20ccaef000a2992203c9c5000a263a150c2a1107a53140648adc852725dc51b8a29052628aa1fad2bd10810f9e10e943d209d0ebe1d78a3287b704a46cc43b995762a5a1d7ca29157628aa1c2c7170f6204c409c8a2116890b0e0028a60852f001454241cd8a0a153400283830c720a5c0e6873d14ea21d4438887310ee0d443fe88131032210c3f383b9072a0b0c282945f0262062423b84df150a4bf43b342978d4e1abc8b28a8884371cd400283a9157e086c14b898685870b0c54485e10292432a14bc2e5000a0ea40b38341157e0ef423b87e114ca1fa487f829685872a140eb8a88843700141d4821b13fd0ade1cb82af8c720b74a3182af0f790ad632691bc855f144ca07429d8e2e00144c58639053a2a1a153c3830f750a863268742853b19343a1883d107e463485890990eae519425e851885372b3c1098ab4852f0d042f0806b101d0a0627486af0a8a1282129c00505b6262a122c883138d086e0028a01157e27ca0b8c2d507e9049e2a2941480bf00144cc800500bd0426357817080db0424034806d147904264ea806f1301017e4cb86ab130d013e5978a12805300a401684468053013c014805f21da3ed47bc802d054e049a02fc04f1ef200a4799939d052d013e7bc8e2508e6086c3cb402d8052042434b810900be)) (q (ReplayFast.packedGroup 6 0x14c1c68017153e04fca30401780a60e3400b80db221a04fe41090b1071a005c07e810f9106040e2348b4281fb0e340298b4a81b728cca3088212162116a029c0f9151a0e3407c801701b62a0c02f838d03ce1b4427e85650a820e0c07e910d00a6208c1b1836721323f341af94650c6e18cc20982ef0b7d036e1c68a8301fa13c488688250fd2066c07c8565002e000c1bc838d0da2124447d81d7060e22342a8846916820c7425a8b4307ee036a07ec38d142d03e607c8075071a1c5c1c184e5037e1abc5a540f981fa040c03a838d15060e344d983830a823f2c411882d0f1e1eac38b84e5037e1a9c285835502ba02fc0d181310cae03e41ca8361223a0cd436e845e81f305741c180bf034604c432b806301f1040e07e801700be0e340f38a8300ea1c5c2a0838309ca3f2c0df8823104a1a9c3d5909921fe519400083631f9a053c26f8637142e04e497a81a302de0cec05f90b5027d03f62408016814b05544e14097869a0f5a029c541221a000404b401780be005c029838d0149014e00b800300be014c1c68ba9000a2b22029c38d002e014c02f8a9b054e189a029c05f002e014a053d0d51f95005e1c6801700e20e3400b84551541025e4039464802f005c04b87b700c9025e0018017004300145494017871a01945418003002e2d3c38b838300422a340f28b448043000c5a78a170042443200bc38d002d008640382e2802f1504001838300ca2d3c5a5871702a1003e569807313dd000e0078003000a029a007c0210dda000c00283a900be06ac00b850b06aa025c948800f295242d4195822708ea231441440978356000c0028a9107060b0c1cb80650a820b448e384b7055d005e0d58021000600143c581cd072a2a4400283830a82005c30e89fa802f150400284f101f9000e1c68003021e017c010850b25220d5437694a9216a0cac00b800f044e11d447d8828801f003c0088828802f1bb41aa90b52522142c0ae8e79030e062441481c9002e003c04b400380be000c5a340e39c9a3df424d8f8480072d3401086ed021e038c2b182f100062c4c28583550e1e0ca40fd81e9094900fe31c873d212a01d2001c0210dda175400186d1293e192c081400381c61754087800300421bb456e803f0ece192c546810380ca18e403a8fcb104e210c081403f872a0d8410d8a8306aa142c1c1803f066a117c0c4814f256603a44108fcb00e9086e1aa850b0292104c19a41e989a64f2a080c4e5171500fe098803e81c70084001805f01c6078c08783510dda040417a878b06c6318c22288b68203142c193845f0305038e08780210dda0d4407183292951038e010810f01161bb41a894a9065649e468e812324f900fe56e80e31505000e087815d0042142c1aa86ed1cf2084c01f916f074a43a490782f924520e041888313061e195c38781010006250201fc10f0042142c0ae85fd0dda39e41aa803f0e1e0cac189927923de0e940f48380807f043c01083a50426142c376803f1cf20c32109c1f703ea0e020fdc3550a161c3c19583290cae4f5425241e983ea4b9442d410f871a043a0f2c53f0c724ae47e541bf8a820c620bcc06f0bca105a087c179142e06ac010838303ca2a840df910d10461eac08741e58356008454184f1268e2084074878b072a4c8c56e41cda0ae0c7418341b59f964e3c61341aba9ca00820c2c6510f8104ce0c88ffa821f06442478ffb02620c1c5d04103858e19fa06dc4fd20362292052cba7000a2b1a010c0a500421152052c02100b70e345a6402180b60084547405b80b602948e68102814b036c02d8021071a017c1c19461105a1f9c081815d0392217c06280a5021e04cca30882d0f1e1f9c1c1898b04a62a240a484ff22f504cea308823213220848c686af1822049c39e81310a3618e492f8065150a487c2348a86821f2fc493582c90779040e06d84ef0a8200841c68383150603f607e8a6081b70084053c05f1515016e05380db03361cbc1d2805a81b70e3402f810e814f0e34052802100be0e0c0f0813314d627cca308341014d016ea5781e900b50296010838d15050086002838d16960e34010872f0ac6017c1c180a501b6500c0cd885f018a06140d5810300e906aea308823213220848c68549000a505428f851b02aa11e423489c5243e271a0d2c2c5255d040e248814909fe1544873853b062602d41c040db81b6120405240db830a0084002838d0706518441187ab01b6107405f81550346147c098907d0d4e44fc22c40dba8c2208c3d5838d034902961c68021014a500c8e6815d248e156c32f94bb09960bd40d5838106120c441878189020231f44a0946f00061f12052c38d030a02942a4800500ca0b1c31c8f770ef902960c2838d000a0732029c38d00a5016e02d819680430e340028b4b014a1204010405b874a156ca5d82990206034c02d8380804306141c6805f03ce06d40cb8020814b06141c681e5014a07a40cb92470ab6197ca5d86f30206036c1c0866b061e187c4a040a580be029401041e5800a017c0f38197039b06d457a8073083906d641c88230f560696002821d136506161c6800502f3017c5a3405b861e016a052c1ad014901ce2a4807282ab1524a3081a51045035e35386af01ae13d20a8c63902134ae4a3040f180023b5a039c7b510461eac84c8d7e805700ac03940c981e2) (q (ReplayFast.packedGroup 6 0x47c0d141f983ee07c414941a3804a40d4481416d96262d04166814b8ad6179475d4143878e02f208fc56527ba23049e5410fa86638fa07bcd0f1bba08e46fa40db99b2005204dc491106501ae1a98298802b0c2400a401786f2226200ac017002a01ac04d80db028614f4353928881b700145a7910d104242c40028b4b021e2d3200bc01500b642b400a806b0136036c886882521fe001436888fd11f6005c18383ed06760d4c0988b4102da01bc58940db80ea026c002806b023e01ac00a8139221a208c3d581a3017e001424089b2802b036c07b872900d6016c00a90290d4e1b5c29e8136823f0e2c5a640f781b6478c035801500ca00145a7910d104e210c36582c70c9e0fc434040db80d6016c06d838b00e1036e2b380291d8a047c0f3409b802a01ae02d806b01360ba41a592f68137036c04d806b00b61e9c5d98b8681b701ac5d980db069e0cec04d806b0a8628945c19363104a43fc07b89c10a862c7c3d092f916b604c409c905109e903de2a19363104a206427881cf05da052c887878709e9036e1cf819b013601ac02d823505da03dc12a81f905421ca406d8d0705920df43a48305202a0aa4005814d053107e64e080bf0566177c0fc42b386862c7a12acbb3144903de0358bb300d6026c1cf823505da095415f89c1017e03dc04d806b08f22d6a12aca2521d6288a11ac39f259507e66ee80931ac506fe6fa8ddd0df637f20a8d4f71f2903de18193752a2d026e02d839f00d64dec0a8839f00d6016c0df82ed0f4e443404d80f702a201ac0df809b073e03fc02d910d104242c4917922110460bb415f82b9056608d44d2838b017a07e211ac34307160c7204dc15100d606fc176809b00b601ac3d3839f268a2e1449882550469026e0a8805b00d606fc176839f268a08d404d8b1d11ee09561a781ab002d026e0358151037e0bb404d8255137d026e0a8856700b601ac0df82ed069e06ac04d42358ace443441187ab09ea04e429e86a7046a26fc188c0bf0716068a11ac05b069e026e3858603013506fe0a881bf28c20c4441185f1229613d41cf805b0f4e08d407bc82521fe2c8407b89c2846b0e7c02d9345039e0de48878161099a08d2188c1bf073e03fca30882121621b8458b40f780d2466c0a780f682971d4c1cf805b268a066c0e783790622443c99c816106761334069814b256e4c14353830b094e12b499f8045202a36b20dfc39f0eb2016c0df87a7170906fe0a881bf00d60e7c3ac89bf163a095612a846916c9095632d825482a3016c3d38151144d0c7605e8f2a82a301ac1cf815105d203fc18e82ed057e016c4ba9461071648844108823017a42c40fc82b3245d0c762b3805b05d2288c506834f071600b42d094f882a3016c3d3815085af032c0d2c543017e06920a8ca2702a201aca3088212162220c2348a1a824f0e2c0934151873e1d6451140f7905a1e3c41187ab017e054416b8d9501ed0c6601693d51e663e9c14f80bc861f06ac92b41f98f9a1eac05f81f9061d026e04d8313871600b2188c1cf07a50c3e2a181a90346147c098830f20f902f605e8f78861f1a9c14c406b80d60c2602d87a680d7159c03541098a820422172c67307b50b761d88b4685b7010c2bc42d580be3eba164c05b1a410b0e2cb84b0856f017c45442b580b6301a157c05f26dd0a9e02d92da8543016c320429d80b60cda14dc05b06650a6602d83388527016c198425380b60cba113c05b252907a69e681e580b6148a0ebc05b09a903ae02d80ea839b016c35b418d80b612ea0c3c7330319000e00192c882d3000c34f4163871e32aa0a8c5491fbd036e35386d7030d0086886882521fe1fa440c88230be2208427885570bc244640b4802080d7019406d816303d201ac0f2910d104242c402d86e10c9e440c3ab83950a3e1c540eb406b839a4434416878f09e2089c4f782d302a2130c065806b179e11945e04227a21a209c4218c9b195a175431990311385073688688271086073410dc64f193632b42ea86330cf9058e06d8163144e193c163934f0c6607ee2aa8c6c82c707a406d81fb14ba058c64d8cad0f6a17543198ce083f7150c5118c9b195a31fc31985d50c9e0b1c7c48ce505e6182450c41e98602036a0f2d10d138620b43c782d309e2054426180cb00d62da42328b5c83af443441187ab0aca066c1be80b50e3a13d402485eb058e0a449a741cda21a209c421805b0c9e26fc16987290d0218cc86684f51f3a14f20e0c13910f62c820dfc05b2665058e169898481ff4f741038163241d036e06d82c700c903e61c58ec481b7019406d80f9144a13c4886882d0f1e270405f815101fe4e0c065846516cd03e607c910d027f208c84c813e83571a9c36881878a7a13d20a8c543017e372209fc07305c6270a07eca2501f301cc4ba40db839e016c1ea839f266619b40e0802907163b6445193e680b70e440014021891a04e41708817081205ba001c021000a000c548402180b6000e02f8003071a0082029c8d3000a24f2010cb47000a2a2a00bc4fd0922066c2b28551111a12d4201870f0bea1472001c00300a6005c01040538006005c1c68b4e802f0e0c45c8017071a138c5414017870622e400b838d15b9005e00b800300420e3400b8003169d005e00b83831171005e07c8017029213fc38b838301fa41f435390e6802f) (ReplayFast.packedGroup 6 0xd40a286d509ea3f2c41185f1019a054c8a582b325e903361d084f51f96209c42188251032139445588af141a28942f186af18221bf409d81350dba130437186df0ece483432582cd019e033431a867e828b07045134103806a13d47e588271086209487f87e910461eac41080e90322139424685430aae2e145118b1d0daa04e40a9853d0266484c5c1919d0e6e05bc0bc87390a4208cc11c8b590cfe11442378b64806b019408181d5069a016c4828103069a016c27a80170a8605140ea8aed15ae00d41d0864b079e2fec3b3414583aa005c9b78b0e820713d400b8aed15d2281436a813918222baa010c10300410496689903902620e5479181250365040e08184f4804302ec27a80170a8600840ea84e500ca2ba4370864f006a2b5c81c8395216500d62f182cd030a052c570846f15bd008605d84f5002e13942a1856d104242c4502853d104617c417085a30272209c42187ab00ca2ba447086e100421aa432782c7245a147c38f9183009200d414887930bae19fa09bc01715d5040e053806481bb0e2c01440bb89ea040c09b90871386150c272834f024e3f2c41185f1025220840748191073a138ca479319018a192c05d80dd1a8a270209bc481020501be1ca84e50a8615b441080e9216201bc0c8919f144e07cc512406f802e2bb400b8aeb09ca150c2b6882521fe0d3c00b8a05223a04e418781ab0dba13040b78ad723be01bc56f41038206421c27a81271f9620840b689c2824f005c4cd410382060d3c84384f509ca150c7e58821104617c40948127026e05140b6c50100c90516285834f170e24c40e2413780ca3f2c4138843104203a484380a7144e2e1c8cf9213193632b415e82a50f3d049e09381d500b603e2093c10300ca13d484380a71f96208c3d58a27071604ca081c4f5002e049c081813682831b2c0fc41378a160d3c57588e311ce0712094c1f703e20632093c127002e281488688271086421c0328aeb04362bb2093c4f5020713942a1856d1046005c843909900ca0b8c5764101a132150c357838b20c5037e1a685e881bb467c4ba40a18136023204fc40f170502367e5882521fe208c2f887ab104203a40c884e5027214f40a9921300920b8443d808c8137178429e80210df243c2046c6a902de1dc405094b7006a1dec3bc876b05fe1dca038c05b1d8900ee27f875f0bfa4d9a00bc071002e00c4109803a80e3036c2b380150202500c42f81a501b600540388100802f005c018872f0336016ca88809b04b5005e03280db0062159c00a940310be03140468017026e13942a1856d105a1e3c2ed408d8062005406d8071a806023a018c0db011a00c200bc08d01b60054002801729ca252c2418070802f066c00b80ed002a057406d85650ace027c06e8cb10dda217c10990e90b5211842e583b681bb027c00a808d01b600144a584ab0345027e00b80ed01b6159c04f885f0dda016c458409f811a036c0028ba3013e005c06d808d000a0b5c2328b9a813f023406d80051296068c00a8355025e005c5d7854309ca15b44138843105a1e3c410918d0e52066c2858b91120e2e6c06e8145013d037636585d50e1e134468b409f85a61ca4341864b043d005e04680db000a005c8f18b4e802f539400b408d811a11e404f401781b6001447d8016811b023400a809f0a12057406d810301be023404f8753002a057406d800500e2251c49f87b501ba208442890b10dba3dfa06fc08d002a027c06d80df0a120574081c19b0aca1ca438e8753000a41441f6809b085610b4196866d025209a478d8f6504ea09ac6fd8f891df20d7a06fc09f0ea6036c002801708f6225a046c09f08ca150c081809f03361d4c00a815d01b6001404681f70b1607d42c888971272072469291b9227624dc33883250cb6016c1aa8cf912863b3c4a3409f813e037c11a4101800a036c0a0409f824e11a400280db013e049c00a82350aaa1ca40cd915d09a210a406c8543020215b4413884302ba0694436920f0c960e5485986e100ca2d2c0b6910906ba1754365870e834b03140d2423581b600143a9814191f601c2093c245013d040e03380db000a2d0a06ec5430ea6036c002807100ce24da04fc753002a036c002809f01b9037e255801481bb005406d8543000a037449b8933112e15aca8e8821018a233a06ec7530119027e6928897011b036c00a8005046a00540a080db000a001c04680050a86036c5a586e11682127c5a1407181b600145a7809f01b601c204fc127002e040c04f824501b6159c0769221072a2dd406e80df002a04bc74f81470049091606d80050a86019c5a141278206036c0388717013e51844119099024e01d204fc0db000a2d2a047c0051365005e00280db002e005404789b3033605740e490bf1e9253240978024811f036c0818005169e091406d8005011e2d3406d8015000a218404f408f81b6023a122c0db000a005411acd251365027e04f82451395027e04f839508d9023604689b2820705040d1810301b600c20a2c94d0a16057406280df01ba00940a285fd0cae508c59541038a86019c06d80050205019e06580668347050400a835501b6001400a8065169a2d3c3da864f1042209c858884311e248f20a0c005002a036c4d983550a160de4659411f81960b2c6e4408d811a46e4284815d039242fc7f381450282))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc07a8d7881d33cc46a6822d1dd1037e2fb8b2c81ab3414678849b18b1033e14c812d052503360668221045a3cdc3fd8ee8819b35346b782150ff6350205ec2151a8102ee78b8f99045a35ba052d22115250286397902d06f9027e0878a90813735d46b5849b1a31025e09e89b0811b37e439c8dfc8113064438b8b77260e472a03fcb3700ce29f2039c067151d01a676883cd1f050176070889c801f019c02d806902920d340078a8d00ba0ba4689931d00fe037c0c8815480bb003c034834d00ce052411384ff002e026436c805d07420d94308405d80ce01a41a68a8d001e01741a68067029206442a182ed00e50176546814909fe0264353805d03220294a30882321320e2c970405d970a26fc1c5805c80ff138c5c2407383aa44846968097029e0e549df92b301d22084a30934709da2f02007c069069a019c0a484ff151a003c046809b00fe022412582990d4e01ca044c75f09be421203fc72f0742158c1a68a8d0292089c27f805b09220f3c04f86d90142022403f817701224d4c98b87c5062e453c1bd8c992059028604f872f0ac6016c248875f09be057c3b38d1d062e0ddc8a7862b17fd01ce0338a8d00e5027e0a4913e8137019c04c86a700e701940399461104642641c59466811b0e841a681d52986048404b407380e626fa007c06700d20d34546805b0292003c1ca808d03aa530c1ec81130199003e033834d151a016c1e981d500ca003c09f946081330a6404c829a801f06440078515137d02360c88543277e2e14a30882101d2063c3c4406980b6159c04680690696026c1d0838b063101a6046806900b6005c2b3809b263a4bb49b7408d80b6150c2b3808d067602840318312811b01a402d8191002e159c883810b072a023404f82ed05d2077c9b78e0d02024f3a04fc19100b64b04883408d80b61d6417694f080d3016c0c880170ace027c0ef80bb06760d2c1a7808d220e0e54034872f281a0e2c06a80bc811b150c0328a0d144625d483680c7114d01a62a18fc91042028400b93cf011a01a498680ce8177159c00b809f03be02ec07e80648177016c0c88543220e3f241ca8823079e1eac84c82f30206018c12580bb02620a64353838b0e7a06a41478e6c8207016c2a18fc910461eac1c58d27091e05ac70641018686031c4df40df89c6270a066c10f1d89027e04f834f0696016c033838b017a521c16080cc81ab0a7c73f40cfa0da0192050c4f102a615a204fc19101420e541d0809e8143016c05040cd8322150c50684f102a6441c7e4920d104e210c15282bd00ca2c749fc8b14817713c40a991011f91029e18a90e68143159c1e983d1023a0c4a04fd1070137138c5134099862a1e72037c05b01bd019e01a948d0043008403380bf0a8606440d7406789ea008403780350daa1394032801715d2150c2b688271086005c576806722121194993406fa9e600d2024c6cb19360d3c14c8d1f049a0bca01fce871c2e0aec76c4035806a008427a84e5002e150c02d834d007e01241d0806f258a4ea43258661017e02641d98b6681332b6c08f8b0280df008427a806f09ca150c2b6882d0f1e019405f932a80df00fc09b404989ea1394010803f002e150c575856d104241a45c3403f804213d42728543007e01241d08fdd0cc215b441187ab043a0084033c01705ae2b82024c54309ea008403384e50091019e01f8021002e150c5768067020d01262b688230f56087201fc02100e6019201ac03509ea3f2c27280210092289427a84e500423f2c412881910420124037803f067602641d0872f1446442c978409994464c24978403f89ea13940108567002e03b40ef8fcb10420124037805b144600fc9b78a2680df421c8348a268093209487f88230f56208407481910272054c9099505009100d601a84f50ace005c01080ed03be016c843834f013201bc1e94099802e2bac27a84e50a8600842b688230f56026409c83108133005c0398a08811b05b45c24021811a008402d801701361b549d4866101ce266c4e089b70716026204dc4f50042023402d809b13863f2c4118101215a270204dc0bb137e02362408020807f3f2c41090b1281648545124035806a13d400b81370d5e14f45024035802e2ba2010c021006a13d44e186d5011a019401f89c0811b02ec01089be806b019401084f5014e049a010c021017613d427280351f962084074808d013e026c032409f83aa0644092409b82ce0d3402d81d50136150c27a84e51f96208c2f88129025e021405083a10daa31ec1e782bf019a2c7c494809f030a2d9c06a846f16b6184c0a582bd1c21033627a803f8d5e00fa050cb210bc60b340c2846b16d1026e01a805b014240e404d806481430e845c2409b89ea3f2c41190991042064424685430aae00145c2891f12362c741d0872f0daa50345c18e0d0716514401f83471cfe186438c86b30fa6080c2be408d80ca02ec01080cd006a033c27a8fcb104617c441280a10daa040c8a5809b1246249c04641038daa289427a8c11027617cc35782111f96209c42188251032208407484e5000a040c260923b1a8e1bf41a285dd16fa1f52081d20d25660a9406882bd27f21f2c50d40a19f962094513892b125e0282067c0bb004213d401a8fcb10461eac5c28a230daa04cc1c58b82819b0334032403f871600fa066c10309ea) (ReplayFast.packedGroup 6 0x76c13e82f30c8a3eca09fc22d052209e47b18695027d08b613c8f511c9223747b08239034227d2113cd691aa209e4687421f80b216d4100800b043e153c80a8c6c843f0e3c02c83170b6a4fcc016806d0402002c9ed90151b3a0f140b1cda105223b5a09fc4770c2501b60fd8059071e16d4100800b27b640546694059827e402497d85b10402011c642800b28120e3c27a901500b1013e036804e827f402497d85b10402011c6429409071e1ca427a813f02660f149c6413f85524bea07cc4f501c703e40718285050e37bc6fb849b1b0504f618d8323071e002c3a4901506160c8c0b141338cc60ac413c8e931c62126c74c4059991a04cc725805904de391c24d8f5281c7038c14888bc826704f409f88bc81f3392c02c82891caa3ea424d8fb081bb04cc7608e6d05063a82065c62b01ad0226951848108fe2de41c5805b08fe019423583ba8077032c23f80f915ca00ec95180dd0dee11fc0108089143d03e601d81cf00b611fc07c8a8a807711fc5bc4007800e00ea10ec0070481086e00382a2842f001c9ae40a3800e028a109c0070e55080e00387d883e7001c87e40af800e02ba03ec00700f90756003830c82b7001c0ad41c9800e537a0e2c00718550706003902c82c3001c0b04087800e021a0dec0070e4d06ce00390ce8347001c3634173800e44ba084c0071fe1040e0038ff281e7001c7e740d7800e1652012c0070049032e00380cb002e073c27780dd00b60e7c23583d306762a444628a8702c2196c06b91308197008406580f302062892079c02113ee032e06e80cb01e61c5c530838b021218e4240806481e72fdc06e40cb81962a4206ecb8701ba11fc5bd40dd81ba2a4c00b8aec81bb003c549407f80fe2fac2f38bbc80ff178c079406f8a8a1cea010c02105ce0d5c0d14021869a01fc69b802100de2c62010c48101ba00840378a7481bb12ac03fc05b02e606cc0de8131024211fc17682e7057e01bc03f802101ba2ce203fc4f500de29fc53d8a79036a3044327807f210e2a020dec1d50242060a0d9c1d50242530a0c5c58528e902ee69a8edd04423bba037c1b300de0d6c0ea850b030608444fe818b017506be1488f091dce088469f41a9851a06a46b082151a9506a611682171e5d062e3818d88819b03341468d0d045a376a066cd0b1b4608846d54085898a134c0c5406f869a02140d9805b035201bc10880bb040215fc2d885ab035e3ebc7de8f9904f603348068f60835f0754108806f069a06cc05d9009010a08042d58c832986304c0d58021035e17942f18bba8143001c05041b3824206a20d7c33d17c102ee10880bd27be02ec0d7822f0462358a0d7d1971e1506ae1088d431596179455541a9869a068a0d2cf811ee20a446e741a383aa20320c9c50b0e1d063e2c4817704de05e66fe88b51be105de7b38e4909363d7a0b7c4c709ae1c32074c23b27b502f607484fb044202f2070c39501c104d6003921b0c92164430f872a80f301e47898db305223c6203cc547051a01e2070c135012b39d41398e9a80f30a2c6fc40759d3639d413a8da080a7066c67c4035800a231200fc1f50325006600381f525c900462228ca4800f231c008803507ba38b4003801f002e239a003c01f003213bc0038f23017e11ac44a401f802205e44884011800e004400f805308d6030a02ec05b0059014e01a80070b1e160c2a88176803300644904035911200d2024c05b1f6500d6029801900ba00d42c985830db601e402488cb129224ec00b80751db6304402d81e302323edc0d08dfc80f3006446b8005128901d6029803500ba0064002807512921abc4a2405380a600d6463805b00ba00d44b5838b003225a404a85930b061b6c7db405d919a01e40b780110b1e007c06180e100b905e603c81791136068a0bcc471000d01e646386d500f10386134800707c20f7c0704019803205be23580068093001473b4019803205e2011c28d1e01006682e9087031e017444e80190022008c2c1814d02de080402d834f034a012464d81bd049a0f420d2c583031e163c324858f003e09a400880c300b6421c0c7805d28da0e7c99f416f831e163c00f82690b060694324816e834b421c0c781a3919a01720b7c011003e030c0b78184831f004400f80c3000e0f842c783df04d2068c070c0e1031e118a0d1c58f003e09a400880c30b060e7c0d1818505d208040b7c16f079621720d1c6970eb1063e344869103090636134818580b6253a09bc13704c50066444801902f339dc03cc00511f900661ee80110046007c00c8c3b1222019c03c4177a8da11a4324416f8b1e007c1348c7882db142c822939e82a7054c7538f4704f63e1a0aac54d254d054e753826d050e3d8a0a7d4db029e3c6413d8ef4829f09cc1468f6282970da45944145828a0a341458d9a828b361c1488e70827f09b46be849b1b7d04f614282791c8a126c79f413b84f23d4209bc97104da321a09ace75299e09ac74d4133826609fc1468ea4826739a41438e70825b0a447c341279b1a364c13f8d86824b02c405a8ff50a75047e6d68ff71949029e18b80a68217402425441079cea3b5c1478da08207003c50240cb970e4854575408982a60222063c0c70196299a080c99500ce278a07ec98b002e26ea06dca4f1416036c4ff40f59332019c4f340f38bca2efa064cd590192)) (q (ReplayFast.packedGroup 6 0x181c19d824f0c720192127c05b066e330a0dbc091087a08ec02d8334829b016c0a680910b6e1254804833b0c0e09340f780cb04de06dc19c8cc2836f0a1c19b414d829a0c8c24880910b6e125426884c5036e1c4436d41b7812210f42989170829b02440db814d04a240220a6c091009616dc0db831b20120d44127847b12c20c4423b81e680af015c17c814c836f024420d81b683df32d4138844904d906de0f783150122134426984c50e1e402492f8281036e335a140c0910a62149421e874e836f124454881b7067a0a04033847717c90cf62489439169a019c19e813908ee294219ecc570df631420f7c1ef057e024419d8057066e0a1c21f8c18867710f4048433781220afc02b843f184907be048853109a2149419b9009207a0cec21e81cd0e9e07bc5c1433b81220cdc8048211080a331c65d8cb919861a74224826d196a124c2dc85f919821bec2cc85ef20461ad219bccd70a621494319874f012216dc2689009207a0ce40e68b6312c20cdc1488ce8866f30b419b8c22867302443198057087e305219bc6fb170507362d581cc8667015c60c82f9984a0a1c60a405785f2015c65e42f9850a0a44661415780b60dfa0a6c05b02ad024623b847908ca11ec29784cf09a21494262805b029a11342d882f9084612749f9826d012208fc65a849325b2174c19986d50cd90be602d8337049a0be417f832f196a09e461743378b6209b465a84930c4a17e4648414d80b611ec222814d27f60934210827084df337c65e8ce30cee01920a6c4450086053402d847908f607c424b84cf098a108c19b8271015609bc012433780b614c42688525098a4fb4125874f05f215846748337069a024a19bc49119fe335c67a8d0501aa1bec39c8bdc829b016c23c847b0922125c26784c5008e053419b8339088a09c4622842301220bca19cc337196a0c54190832d00b614bc2678525098a113413685b1093a07342114337892e011c248814d08f614bc2678525098a108422682e1092602442fc8422866b33fc6748287199109be1fe8f9e84db09bc60c826d182909be13c826f197900ce6648033185d0cce0f3827300b60c42198c4f5145a00144fd4311981631a41488279050a31cc65a8c650b6210f45b1939d17e630d40778311049a4faa188cbf318de133c2628c7108461034203427384e6010c2108333253e32d42d88c3500b631a41368c6501d20ab4630427380b60c44198827318d10c461888333884200046394331982e32d213fc27f04190cbe016849d26e50b2e6e082cb1bc50cae9c48298865330bc0ba4325993a327c29d427f982a09fc607431f80b63bb218ec35b20310c6e1a582008633016c65340e181c20f4a189c729027d0c466398c5d051a31a2187c1c10a750c3678a8deb05163e82184cc1b10de2682183c40d0b3a00bc5c043059ada359413d8d4e82b3056410243039d623a3413c8d90825704ac0a64301800238ea171c0eb02e90a7e57382a11c25085675b8e83053e0b8c10a93f51ce10bfe01392d8853f0a7c75b42e39d6e3a0c1108d2a853f3a0c1118ecc84ef134c2678497053d02ee13b83eb03520b8c05d822104f63b9a171cd3504f634fa139c27318b90b862d88d8885af337c612828b19250b4e7ee8763200e134440a42cd816a2352085c4f90a960d2c08542cb84da373a160c27b1bf10af62a78c6c835f03b4061412d9ef204b46ea40cd819a06a40d74095812a3b120d8c39d20d220849b185130a2206c2159cec51dae0a3473a42b1874a4ce20c9c72d03250a9603f8b3c840b088c102400f8e6a003a065c1f5019507360fc81cc843b016c10e42a387920192150c31f13ba03444cf4271996a09c4136827b198509c665e827119bd0a7e0308024815b02b4973427784ee0a7c777828d1e9d0a7e139827b1e110a3e1478c8119260a1c644428f851e09fc1468cc2851f337c1418cbc84fb35a46ba87391ae109660028aa6824f09f4093828504b109f60938ea1051639a213ac355040509ae058930484cf07041bf42459b423b5c1448eaa8073131401c40cb8b82032a035c6cb00d508ce5a380171505064e2b186292501014e1ae8192806300a45b18f78802b11ac00a84810cd9005600a847f09020194119800500622ea4122805b00a60e2c7da42458c9a11ac5c9423389020194119846b079108ce240801504662a8c235806505a219b47c481231db108ce00a8a8300a612040328bb50fba0e64a31405388fe005402982331521014e02d82450aaa1ca43a5831700a507161a981c50e15096e6748255985e0a1466442458aaa120405a8729197e11ac336805b0e961d34674832d182e01946818c59185e06841e44015860211ac24080890042005433681cf00ca0f2476c42418d0a4e3c2b842358ba6035a119c005002e2e9a116c05b19a5029e27e86d10536029c14c421f84ce009209fc19901860704055837c827b32d409e826d04d6322209eccbd04e63202036c113231501661438df2804f087c03680590b6a080401393db27e61b2c18b832d027a0e3c113813f005a08b413c8e4911ba3d2c0d087d0845b0ea46e38d851bba376413d816b1bf2207c3bc87d3068a03dc11090431b6904fe1c780590b6a4f6c10f806d062e04fc6d083c506ed04fe1c7813d00b20cb42da86cb27e64f6c036821f1a6e089c09f8ec51eb6) (q (ReplayFast.packedGroup 6 0x93e0328237846e3efc7de86771f0500560f0801503cd090626d81f30b661aea11bc6791f0e19d433d8f88846b398473186751cbd015e02b894e834716b4117401b803602d47fa819d0a75037e06f81a2845f189432441d59f7a0b541468f16825b07540964229849a2d2201bc63f006e1b2c0e24223859633346674101873e0dda043d29f010d03d607a810100ce01bc4f2421d89724f6a10cc4771fd5085e53f80171671084e2a888da841b0e2c5bc41bb8b3606ea0f7c4cf092a08d2085cd3d045e042a056c0390159077608b80f083ab07540edc289050a01220eacdf9050e072602d8de8837710342de80d50bdd06de3f585bd044a2f4a0c9c50b06ba037a0c5c1f103ea32920c4cdf51b6608646da417d84f63d9c7b086fb02f906066748c9d051a33fa0bec27b0e7205dc5ee413b827606fa0b8cf9b052237720adc35502d90556186815505220a346d741558b9a3c320a6d3db028302ac91b8298826b142c13a412980160802085c223047234ca050c0a10f8d035641a80a18fda167202fc0d500bd0186021831a80bf11dc2a680a100c2017c0948dad129e042c7f580b5089904a62a6812900c103562a6806101aa04a61e692a681ab028406a847f00be10840a940d58142017c3058ca48143018402f847d02aa0f3405085b107f5028617d83c3031640bc10b4061a10a1bcc030847d08ce25649d440618142017c39783a100c2182c169914f062e01e2030c05f07424d1403080d4814304a484284d100be158c050872f07424ea415b813518f24cfc9b58298826b1cbc02f82d3200e152c19540a183f2017c39783a1055e01842b982d280c3017c1d083d1275204a484284db09be0e8c348839305e608ec12581fd00c20282094c1db055d03ee13e82a50609035602f814e8197389c711827b1c3102e60a8808504f63d8205bca0712e9024613c8e9a810b458c00ecfc50df63ef2008d08708fa11fc17a854d010a017c05b8011194a36b42b1878b08662352008c5030dda004404887108023007438380110b6a1b0402f850308fe421c0428ff9016e0cb405c8c7501ad02e60ea85870e5a064c10981bb046e032c4a7804303ba056c0c440b7810a007402f8495081602dc2d380cb04e102de00e86ed0a061c441918cc90816021402f8ca508fa02dc23391e4816f140c23f86ed0e22421c23e80b704ba08a416782d129fd02de843847f0a6241941d28ff902fa0772048c3230039021628186ed272e007423e86cb026900d613f820d050a0a2c640401d88fe3f8c44f801100be007401a82510bee17fc10980850c56187c65240858022227c01a85f70bfe084c23e895c806b11dc44f847d0e5e4a0483f901f0b02257200ecfe3113e11f412b801d0a4e0bdc7fc401da06e4192008c47703ea07c402f801d0022007a00ed4e50e4611f4376850300be007404880351192152423f8467010a02dc5468938816f24cc273889711d21bb4042893706aa41844058128812323640028946803b16440fa81f1003a162c2c286ed069e191c09a8775043a31e41739236810b225c49b88e9116605c4499408383920d3c0a040578c561a6a01cc491012213d400180d50302016c06a8057010a020c01c40858122124406a8085022e26e462280430172015c15f81f109a213144ab814d016e09ec65a900d015609dc06280fb05ea1e3423e8711104e107c2b88cd705ba2f5205bc0d512ae311405b809100ae12440018feb19de33546798c0318a610340b58a38829b024402b849100063fac66d8bfd0c0233742068a3881070c54041408580ae021406a8491092e046ca45805701aa010c05b8091010a12441988ff70601035600184911fd602dc2978525089902de34b8295016d030612682f0816f024402b8491018202dc66b82e1065a09346828cf50df62dba060c0570006134426287110e1a2074365921a816f015c24e8039057e18cc04884910006107c62c80b71496291c51c80650bc20902048c05b012102de4b78cd6812331dc04885b1092a07c405b861f01ae1a2c90d85330a62149409182f5078a301487940b7812202dc0058043202a035424880031fd614cc2988cb506fe0c5c06082791842053460440b7812212742d881f10a6614c426784d10402093411d85d309260df41f48445016d035606a8090816f14cc29780b681ab134418a82e10476093419683270a6614c4267852506fe124c2e9868b0e964b62048c091062a035205bc0b704ed0356048849100063fac18b80d4829b126c61640918a5e149424880031fd61134041c04303e214cc2988497099e134c02d837f010640340558581004a2d8c67b806080af015c124805b0616010c1008581010714cc29892d106fd015e12485330a62016c185805705520dfa02bc5250922000c7f5852f0899000e00180570492020a001c0030107402404840038006015c23d847905e9015e02d83350122112412d4003829a1cd42488091092a134402d8083036e07bc02b92d9216a000c1b483d080af024402d8083036e10fc02b41b78122016c0a68735092216dc24a84d1087a2d8c12682e912c211dc1ac80290db606da041c09100b605342db832d062a020c21e81cd16c60ba44b08477005206de0db873919fd06de616829119f9020e048805b036e012c0f8849703de093c1308083004a02ac12d424f829a) (ReplayFast.packedGroup 6 0x12e00e830b062a16c404080eb093a029c02e808d137a0c44025408d80ba0f1404f4081861608fa00ec08106160c5c11f809b014e0234126824b003a0172046c30b062e08fc053900d013604cc9fa801d0556054415681eb029d00761c58171011a0a4400e8a8e8267017413e838b02e202341488f39044229d2053c5b125b218941748c9081030c2c05389bd047e03ac18a831102c216c4197804b8266020418589bd062e402402582a722ca4d02040c49d02461a5c179824d00b5012e18589bd062a07c4804804b07e60a9c0e08081268104ce2d8831100721a5c31140a786160c5c11f803901d60c541e2836906d60db40b08435042604cc27a409b862e0c2c18a870b0b564fd4053805d060e4024100800927a208fc04e84f51ca2026c19b810f137a29d41b4822102ee09e46da433782460bca183c317061608a411fd2cb06d208b202dc24904760ba410880a104ca09e4113823f03de36d46ee8d8500a205ac183403780b600da02bc05b00ad03e602d80f88203016c08040b980b602e2065c05b0195038602d80e0810b016c042422380b6088a0c5c05b031500d602d8034851f016c147418180b6060207dc05b01f50cbe02d832e824f016c093427d80b609f20aac05b02a90c4e02d83128607016c18142d380b60b4a19ac05b163509ae02d826a84cf016c133433380b645c209ec05b027900c602d80308267016c099433180b60f92071c05b01c5089e02d8226827f016c09f41a580b6069200fc05b003d052e02d814a823f016c08f432b80b64cea0a8c05b02a1098e02d82628653016c3ed432780b64dea192c05b11410c6e02d8dac8623016c99f430d80b6453a182c05b1bc50c0602d8e2085f7016c7d542f980b63af217bc05b0e990b8e02d8f7485bb016c7d642d980b63ed216bc05b18f10b5602d8ca485a3016c67542cf80b6395a165c05b19d10b0602d8f70856f016c69342b380b6388a157c05b06ed0ab602d8fae8557016c7ca42a580b63eda14ac05b1c490a0e02d8fa684870a0c024421580b60a52000c001042900b602d802d1aa209ec6b8402b80564fbc12142a180b60cca14fc27b1ecd0a7602d9162852b02140be9162850f016c3858151012d008e143802282c3016c0b08d2e837b016c7bc8d8b1bd101be564806f09e903ce02d8555037a03cc361874a81e7016c0de80f322e10a2637d8f668503016c9b9827f888a05ba13bc05b04a60ddc1e28078812b016c04a42758cda1322139c117014500a602d80288473016c9b94205840a392411d8e43055a380c1558e5907d238fa102c05b18b6316472b85d10c5636141488e6108621a2c2aa90248377016c1fd41b780b64dcc80a80b3016a15543948325051630c419440f79ae23ef41128f38805f05c401780f7052208e46b840a18422093411d8249036e05c4017c0a1005e0a446b88fb91f7a3ce40288306805f37c46fc8df51a1e36d42cf840d005e01445bf40a183760a446f88df51a1e36d402880a1040906ee6b881bb02d60cb473041b78b6206dc117855503a906de02d82271ebe3c740f781b70b3908fe6f882791ebd07be7b082791be9075601c85b105c608ba0d5c05b1ad106a602d8f78829f016c79940bb80b63c4a04bc05b01ce0a84712408f80b62542041c47d25b101fe02d83b5053e383c1488d7680f7023c4c5407980b60cb4776805b065a0efa034c23f09a207ba031c05b1882338c15d8ca2809f016c0a785d100f1003602d8069001a11f423b806500c6013c3098fe480c7016c0318069001a0b6c1a783eb03324f442ec4069801a304c23e847700ca01a40278083012e1114139406980b611dc23e86f70c263ebc4d482df05e63de2006cc13001a153423b84370716025c2228c6c801b11142a68c6d08ee11f4032806300fe0664006806900f60e2c31c861303563ef203fc47d00ca0b6423b8503009e184c2f182f31f0501a623b847d00d2140c03f86131f7a0a3413d8f1708423d82034c05b001a066423e806505b211dc031807b00fe013c30981d500d24ee421080b880f710fc23b847d0abe0b6c1a78fe129160a6412986cf00f61c4408584df09a2173a03dc05b0c1e171c05d81a906ea327403d427380b649ba027cc1308ee013a138c05b1d7d04de02d813682a7016c0a9426f80b605040a740dd80b6078c06e414180b609b40559237053a0da423e8141016a3fd41b9844308d21f5c5ba81e304e6300429d423180b6317a0fcc05b03f1050602d814100f107e616b828d0522303a0a0c05b0282047c02d816f0282010414e8ad9051e0dd403d41418d32016c0a7814103f108ae02d82b28283050402d83cd056507e62e8869a804b0094385416f80b6053a0a6c05b01b9033e78d828d1f85028e02d83ac812f025c50a4025846207e42fa85fb02de009427e810909020d7a012c05b0c0a08c49fd8025194a17d42fd80a3051e05bc149807b86e608aa012c60504624fec14c8041019e07e42fa85fb0d1e09bc05580252916142c0a6811700f509be0fc826f026a0424a44426f819e522c14c426d80b601e2118c6990259040e02d810306ee066c1d3416182c23d8c1488dc682c309e4160412d80b604b2043c161010d042e0858d3d04622f4469c42318462199212dc40d1ec106ee6b88fb91f7a3ce400e81ba84af048c078423984723ef2128c11305dd)))) (q (q (ReplayFast.packedGroup 6 0x764016940927b64fec21080930b6a11dc00680fa805b00bc00790091d1e13d400b8027006600b4804818505c22e740c74033800200bc0ec800f20123a3c00b802701060bcc27a90090066038c0239389040216040c64033804e16d49de820100160632017c017000200bc00e803300a3003c17f82f3025900ce00c82ae805f003ca04842102a600b600782f3002f11f4000800f2012005c2d8940905c24df49f9801d00ba00b416486c9079a13d42c4828502f100b6007801728120004154832500330f1411640178002003c00b85b527b600640c283c50649006600780170b6a0804005847d27b6009c18b8001201232447fa93bd0656077c64a830d078a04b200bc01702a61084096401788fa00040079009004e0f341e2801927f610849738199043a0abc00b831504262c7423c94d300ba0a740be80f6803300041e283cd001e402400e82c9053607341578581201a09a400992070059000600c8001001e245c1f793688033003c154800f0002402400c89bd101a40341798a1106d211f423484790d3200cc16482870b0209a4a69802e8067000400790090b6a4fcc016c02f00b90066804832106460c2c05a844d0aa203e41e0830c8003003c9ed858125a2000200bc01902a1000600b800f27b616d49fd82db281200b410480008033021414e8019053d00060008a3b163900b61e0830b055d005e0079409026d003e0078445001e005c210815280331bec05c4017802e0f1400784210032112c0784019801e006407580ac8033005c00792e7033e006421083c505d21ccc81280f0803300e42aa8c6d0e5203ac21c400f802e0064007824b00ba0084015c3c51b420a4413c8ed7014e3a6a00cc017001e0f1400c82e91fde093412582190072157c2a682cd03fa05840ff862318260afc1ca94cf0256016a00cc1ff002e0f1411d82e9049a0e840f891b501e6119c13a400f802e003c2af80190a9a304c00d9507045a02d480a88d5271200ca00dc0830459003e00b83a1072a07c4010839f03fe04b4015802d0036003c028841114e1014602880bf07160722028ca7300be488431e813514dd003e0ff802103e20144007805f0c7a04d40528a8e80bf08bc116405180420144548819100ce150c546814917de41440dc8bbe80a3008402881b115a90146033855109fe10f4254401b86962034016802b025a005c010801d00a2006c2088ac6803718cc1d08395045a0dc41b7939d0c4a06f400d838b00dd01465bc81fd03fe07c45bb8051056a04bc0c99279021206cc10f826680a305ec02e804d87162a2a016c34b101a005c1cf81de805704b4319834b101a07fc00b839f00420e841ca81f103be08b41b8836f25b2189409a898b003603d44dc401b845a02d424885510a760134618828505a100660c282a1002e157c1a582cd0ae6203200bc32700be00b400e8019002e019200cc30d055e1cbc169401780be00b41a592cb0496008400e82af25b200640cd80fd04d6005c31c8df91c5203bc6b84019805a017c1a592cb0476008400e82af25b207fc15f803100960c34194844d07c600e4075801b049609344de81fd042207c41d481df0056059c1a287d30ef201cc0b680870ebe057c00c80a1040a207c7948d5b1f1e01440ac408780ce13d454885f3151d01ce09881491d6613d2016c065010e01cc0164087808607c409f83130e664092039cc4519424b2a016c421011a054c0168043253e07c4189813f055e017c125824900ba26f40ef807324f60c5493f40738e5e0c4415785ed03260c5418b9165087e0854039802a805b11940cc8043253e07c409f87330a6a0abc351831300be06b404381cb1b1e074418b93f7087e0d2c18a81c500ba0984109821501b600b4102816b053902360f88043084204fc397808d010e19b420a81ff046e483c074810909ba137c2e9408d808607c409f83130e661cbc3368237049226f402f824b00ba0abc07381df0916023418b900107da020427a86af07162a3a046c24b03e208a4120901080bf07c42af805f00ca0d2c0ff81fd137a4b2c0ec81d30072093404b841508424b9c15783110626067c23b8315062e188c6a984f51fd6119c3368235011a200a04bc34b137a074c04b846701cd025e1a592cb049609344de81d3016e153423b846703aa0abc18a8317045240fc7f5805b02a2025a05bc34b259600e44de81d303b207f40ff805f00ca157c0f885750ae6058405a801b0142117482690070c5617240098bff02ca14aa050cc6d0142118c1ff840102120c3a050c0810c7201247e1809f87160a8a04cc0b70272031c4c5408d80ca0a8c09c80b7019619d471440818612228c715402b841a2a2a010c0210e5200ac322863f0aaa019411682c7009b33246658bfe805704b4010c1fb004e092c02e824d1a0e0ba40fe834b0422007439481f10aaa43cc0ea832d055e099c11383c5009a016c0879293080a3abc71f802b0605007618b92df003a005c010404b82e20aaa00bca91002e2de2010c30b009605841b489bd025a008409181de80430c2c025816106d226f40968317062a0084125817f2012026427a81790102023424d8fc505220a92046c2fb05223ee2040c2cf05223982010c04b02c20dd41b9812d007203ac01080b5087614ea010c05d0042012c0968161201a099418580810d3200ba040c0a105e5) (ReplayFast.packedGroup 6 0x54a001c43d000500360df815104f204ec14481ee800701bc21f8073025a092403984791fd611f421f806f090210ec001812d049a0034234803f000245940eb816100960494166805703ce01d402f403f800201cc23c8feb08fa10fc03784810876000c0eb85b7025a1a445b1823b065a128c1a481e726d2049401f400d86a6003203ac25900fd01ce21f826c80df000421f9009090210f4177831a80db3fdc0b740038922000c7f5406785d60502031c00105dd0186116812d25b20c7a016c3530059017e23980011695017639482f680b7000403b40578002071c0e14051800208ca027c0011505011e14b8001168100ee00082f4806b00040f3403380020784093402f800200ba018c00103ce01c2017c1e300e100ae0008b46804b00045a6402380020bc2010c001034e29d200ec1170455006600c831e803700040f08916803300040eb85b5045a04b411786250aaa1d145ff82550595003e0d08c0a801b1b440124001801a003c00c801d000214d429b80b502ad0006011800d001e0064010801b0b62000496c808f045a00ac01840018902000200dc019025a008c1d0800d001e00640108001057e0b9c176900900ca006c226846b0aa213d403382a3036a2a42011c00d001e006400e82af00420004011848125b1008e006800f0032007418680010652113415390088033003c00080191f3e02ac17382690b02018408c880c803702240004019800211140ee8013888a054a007c0010012003c1d092431fba1bcc08d800100260b5c235895a80270004176846b183d003e00780130502155460b800a802f30241458c4c80270004004811b04d9003e0008009001e0e7c0e79339020a034c03a9015020d003e000800905da0b9c0078013022e0474136803b04721894117801921be07b40858b1c8027000400480130236041a009c9bd0002002417680130129003e0f2800100120bb417382bf069e0f041e68143045639d463b8ec7012a4f3c90d828b0416305ca6a8188801b11fc000400983760032000c009001e0f34000831f0012003c1e6800100360032007c00f002e0024000812706960bca007c00f002e000434b8126801f003c00bc0170002305c115400f8002041a005c023036e0b42004c001001605bc0078033016a002c000826f005e002413680ab25a248dc7fa93bd04a612440f4855105f900ce005800100660e840278fdc806700bc0198035001e002c000826d0156174491b918b24fe0174067819900ca02d49f18463013e020201ac00f001600040ef822a806700bc0078009001600042b2819b030209b405592371fea02d4968853b0b0215440b4402f8016009e3948332801f002c15e800b000205bc2af800b0002304c23e854d00ca003c05585d1016a09a47fa84670b0e009c01789bd03a648dc0cc87d71aa6094c10784f506e614ec0318033188e0a3461c40338612026431c8c52805f157c1e282cd098a15da013d2cb051e0b32007c00b001d008e01182808017006c000800b137a009c1408555036e0b2c16882cc804f002c4068697001626f400d80010472004e1b481a30525002e00d8001004e00bc00b86250066486c0d190df05320a4c179800104d2004c005820f04be05ec46183ed047900ce00d8697005f000418f40278aaa000414081e50036008e0ba81b70595006e60b801780020a02006c00d002e090c05d401780464f22006c1a900463e1a004c02700120034174801b203208bc2228001047100360138009002e1814321863d001a1db40f99498804f000401382d5063602ac004819923163472013c001004e00bc2b2819b016a09b40c092d1088618b2017c009004e02d41748001009e09b4118818125a202ac22181990cde23542c3923727c6083c12f89bd0c12077c245927f24f5009e000816e803700240008729066618fc140855503ea43cc06f84c5098e05d200cd0190c91002600482f30012005e0008017003200d418d8c1d259640641668555045d006600b8001015648dc965836904a5005e00083188013000400492cb002e052c1b4836b06da04f416a84390459005e129829300f20c6c020811e801b4b2c1cf81df1019002604e86c1001a1a54345863d2032000400b820301ae13242dd82070012004c0618238802f003404e800103ee07d413b80e0801f0004136400da91a00041368001001e00341cf80af002e03fc04980bd042e0e2c53a401780020174049826c801f07d494782d6801b0004136800d000201b4055816e801b0274000805d001a066410386d1017a29d4033838b1671003602e908705ae16ec06693cf028a0f140aa4001801e009c000800d069e005c00c8039078a03ac2d082db0036026c053830d005e00942da832d1922061c9a0869902b500be00b800d001e0b6c028402d8e161c4437781b28037003c00c847d05e5006600780190b56080400b800b202a4fec0964019802e0034007801900360aa4016401b85fe0d3c38585b50402002c00d818c805b0d3c02b870b031a16d4094401b8c56093a00cc017001e3e7a00bc01708fa003400782db002e00040f8809b005a04041e281df030a0c7431e8134802f003c00682db0002005c00c802c802f005c006800f004e486c16d834f000211dc85b870b064a0f1400d402d81360aba00bc00d001e0b6c0b0400d8002003c0138017005e)) (q (ReplayFast.packedGroup 6 0x2c0028011802608b2002c00d00124fd4002803f006a05743378039002a11049bf86250b621a240348010802b19bc0964011816a15941668427033609ac027400b80160c64337812680170034005801508d2245c01d9390801700340d780ab003500160058005001a11f400c846700ca0b7c31c80170022017c2f08059088a3e0200bc06505be002c00280170cda1d0c171883d070e4634014401b888a04da006c00b001900561228037122d0036024802500ae009c002804900aa00940328057001a016c00d801f0042007400a843d088a01f4011819700650076002838700b6003402b802500ca0014024802f005601442a08d11018a0344158801c80430afc0228007006218e4025804c803f016c0068057004a007c032401b804a019402d8057001a006c00fc0210bca00b200dc04900aa0094032800d008e001400d8045003d006e029800500920094032805b058e18e47528445006e065c00d40538dda012402a802306ba014c196818280974e4c413884300a21a02024c04b004a012401c4059844600dc02c40558baa00940328057001a016c016c00b000a0b1c31c8685107a211c8c6905f272a00b402683f70ca2114c287819480a31944017404f8aca23549074047a64a017a01dc0b100aa0182014c907005d0056339831b05aa00a401d91e50029010605581ae8003002c00280010062011c028806c80030104000827e808f011c23e8076803f00c400f804e808302ac0238041008606ba020c4af182e02ac023807704d201740338047001611f40d7803500da01040ae81470cae4ef201bc5b1006d018607680e4807f03b401f403581da00d202ec0ed00c5003603d800c80b711fc006405788d60032025c11900190126091800c808f045c00640458242003201dc115001900e60058060806f002c117400184960002018c387000d009e00b8a2e804b120400640238116003200fc38b000d006623b8046802f012c032400b8aaa01742228bb30016155400c9104801f3ef46b8840d1f71002e00585550e521a5c17b400b8076003c0058256801f01e4023800b05021274003807100ca005c007803700be178422281ee801f005c032800f008e002c14080212812179419a40178016015a007c1230075002e00585550e52305c17b400b8aaa009c0ea85550e52009c0128007016a405405980d90c4a4e7401d80650046002c0398123008a2ffc38e84d323fa4ac49c4800f00d6017ca4080310ca230a41458c96801f4e2400b806b00be003c02d801e801715542e8862b276e1ca45ff803b0072002c0fc804880174edc2aa87290c562ffc01c85d1001501ce235803a80af015c140407183e207d41404059834a076c02c830480df04841258062804b048401d4005952200140124049800e0474038402980de0122003c0890052001c039811b00fe00ea039c089010e018c1238073007500a603a8029010901de076803a80eb0234014c029010609b2014c08900521a5c0e48089035601d402b80070112023c046811100ed023e023807988f600ea03ac1ab01de003403a807900f711ec023407981120034003807a80eb015c044402980f200a403c808900ea011c242803a80eb01e403a80890076001c044807b824601f203cc00700ea02243488049011e06ac03d807905f60ab416c80d5058501d60b0808f011216ac12680630b1a053c16c82bb00ea0a52047c08904764034031808f0246098a047c08904761a5c0114007811e0224003803a811f0224003808480970a8c002804a811b00ec044402d805a00145594089810e003416281a8810f1204042c47f0051020e21e869300fd020623c804680ff11e4198804680df01bc171867b05b901f615b8271081a0be203dc2ad035608940a74079800e0cc203bc2b3081a0c02039c073029d01d6086807080e71a3c16c82bb052a01c41f482b9050501be33b8675058100c6018800514cd0006000825080db0004a02405780020302025c00105c9011600081d6807f00040f1403180022bc2017c001168500b60008b92803f0004531401d80022b7200ac82b04ba0082006c00100f5000e006863d0892001c01f8002801b001c21f812c800f000c00680450152001c0259008800f00340228007003a01b2006c007000611f424080010336078c0b1802e800f007c00380030a7214b4299852908fa11242d7863d0d2a1a2c5ff80572012092411d8b6305d600b400a80010992017c006831702050056000805f001a0cb41a48015006202446d0402d8a0e00b202bc52d0a6614e42948bff0471007e0f881f500e607c40fa816e800f0004003801f03e207d403a82d700ae01ba03ac01f03ea07c4039c4490471007e00380030a72007c2d7863d02e650d200fc007000614e429685330a52007c3488765059a0b5c2db821a80df09cc1774057800602a4022804b000d007e00180a9008a001c00f804b85d6030a00fc001000e0bbc08b90090146011400380030a7214b429985291fee0b342b7811305d607043b185bb085d001e00f80072012012c21f831a8097000c224863d007f4d24116401f8316112400f4007800200fc31e865d08f2000c29c85370c6202cc2c0852d0a6614a423e819b11aa06743b484df00963fac00381e1087e0912025c00106360374022807d07e61d7c0f0814c807f000c9a4822d0892) (q (ReplayFast.packedGroup 2 0x1a5c001826d000208aa001c00d000a01dc00180810d321a5c02e806f000e003c13d8291001207f4006800b002210340208df0802300340208d0e801700340208df480133d7c12d8d50800b002c0048043045a002402180050259002e0088005001a01040964005800a0034222939d01910016004803d03e2) (ReplayFast.packedGroup 0 0x6800500ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32687 : (runProg 6 (evenMask 217) (s32687,get4 s32687 0) p32687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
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
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h64 h78 h87 h90 h91 h93 h102 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32687 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z932 u86 86),(R Z4919 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u107 Z1828 107),Z6012,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2670,Z7050,Z2670,Z2670⟩⟩,⟨⟨Z176,Z3884,Z176,Z176⟩,⟨(R u22 Z1107 22),(R Z5087 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u104 (R u102 Z2091 102) 104),Z6302,(R u104 (R u102 Z2091 102) 104),(R u104 (R u102 Z2091 102) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7312 u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z380,(R (R Z4488 u27 27) u91 91),Z380,Z380⟩,⟨(R (R Z1278 u26 26) u27 27),Z5295,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2273 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3075 u64 64),(R (R Z7433 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z610,Z4748,Z610,Z610⟩,⟨(R u93 Z1518 93),(R (R Z5704 u27 27) u91 91),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u113 Z2507 113),Z6908,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z7678,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,(R (R Z4998 u27 27) u91 91),Z997,Z997⟩,⟨(R u104 Z1882 104),Z6074,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2712 113),Z7138,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4040,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1154 23),(R Z5155 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2178,Z6362,Z2178,Z2178⟩,⟨(R u113 Z2930 113),(R Z7334 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u104 Z398 104),(R (R Z4504 u27 27) u91 91),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u90 Z1347 90),(R (R Z5362 u27 27) u91 91),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 Z2312 45),(R Z6767 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3127 u29 29),Z7503,(R Z3127 u29 29),(R Z3127 u29 29)⟩⟩,⟨⟨Z688,Z4782,Z688,Z688⟩,⟨(R u93 Z1602 93),Z5777,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3434,Z7772,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,Z5037,Z1019,Z1019⟩,⟨(R u104 (R u102 Z1983 102) 104),Z6134,(R u104 (R u102 Z1983 102) 104),(R u104 (R u102 Z1983 102) 104)⟩,⟨Z2771,Z7203,Z2771,Z2771⟩⟩,⟨⟨(R Z269 u38 38),Z4116,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u23 (R u22 Z1202 22) 23),(R Z5181 u78 78),(R u23 (R u22 Z1202 22) 23),(R u23 (R u22 Z1202 22) 23)⟩,⟨(R u43 Z2224 43),Z6474,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2976 90),(R Z7366 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u90 Z488 90),Z4576,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1432,(R (R Z5663 u27 27) u91 91),Z1432,Z1432⟩,⟨(R u45 Z2332 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3182 u64 64),Z7573,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z773,(R (R Z4847 u27 27) u91 91),Z773,Z773⟩,⟨Z1656,Z5815,Z1656,Z1656⟩,⟨(R u113 Z2602 113),Z6966,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3488,(R (R Z7848 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨Z1040,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1040,Z1040⟩,⟨Z2041,(R Z6238 u16 16),Z2041,Z2041⟩,⟨Z2821,(R (R Z7289 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4205 u27 27) u91 91),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1218,(R (R Z5251 u27 27) u91 91),Z1218,Z1218⟩,⟨(R u107 Z2241 107),Z6588,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3005 43),Z7401,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4688,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1493 93),(R (R Z5688 u27 27) u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6844,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3258 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z826 u78 78),Z4894,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5863,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2645,Z7002,Z2645,Z2645⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z984 u87 87) u91 91),Z4933,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1841,Z6034,Z1841,Z1841⟩,⟨Z2674,(R Z7055 u16 16),Z2674,Z2674⟩⟩,⟨⟨Z181,Z3976,Z181,Z181⟩,⟨(R u22 Z1111 22),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u104 Z2095 104),Z6314,(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨(R u104 Z2869 104),(R Z7320 u16 16),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z385,(R (R Z4492 u27 27) u91 91),Z385,Z385⟩,⟨(R u90 Z1334 90),Z5304,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u107 Z2277 107),(R Z6715 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3099 u128 128),Z7449,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z615,(R Z4752 u78 78),Z615,Z615⟩,⟨Z1535,Z5754,Z1535,Z1535⟩,⟨(R u113 Z2513 113),(R Z6918 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3393,(R (R Z7686 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,Z5012,Z1001,Z1001⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6090,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2719 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4052 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1158 23),(R Z5161 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2203,Z6392,Z2203,Z2203⟩,⟨Z2949,(R Z7341 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z429,(R (R Z4508 u27 27) u91 91),Z429,Z429⟩,⟨(R u90 Z1351 90),Z5380,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2317 109),(R Z6774 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7521 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),Z4790,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1625,Z5782,Z1625,Z1625⟩,⟨(R u113 Z2551 113),Z6935,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3451,Z7778,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1026,Z5043,Z1026,Z1026⟩,⟨(R u102 Z1988 102),Z6160,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R Z2782 u86 86),(R (R Z7226 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z309,(R Z4150 u78 78),Z309,Z309⟩,⟨(R u23 Z1206 23),(R Z5186 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2228 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2984,(R Z7378 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u90 Z501 90),Z4584,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1437 u26 26) u27 27),(R (R Z5668 u27 27) u91 91),(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u45 Z2339 45),Z6801,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3206 u128 128),Z7579,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z808,Z4864,Z808,Z808⟩,⟨Z1663,Z5842,Z1663,Z1663⟩,⟨(R u113 Z2612 113),Z6972,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3503⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5067 u78 78),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u104 (R u102 Z2078 102) 104),(R Z6258 u16 16),(R u104 (R u102 Z2078 102) 104),(R u104 (R u102 Z2078 102) 104)⟩,⟨(R Z2835 u87 87),(R Z7295 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z351 u87 87),Z4214,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1245,(R (R Z5255 u27 27) u91 91),Z1245,Z1245⟩,⟨(R u43 Z2245 43),(R (R Z6598 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3021 u27 27),(R (R Z7410 u64 64) u128 128),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨Z573,Z4700,Z573,Z573⟩,⟨(R u93 Z1503 93),(R (R Z5692 u27 27) u91 91),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6855 u64 64) u128 128),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3263,Z7647,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4898,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,Z5868,Z1755,Z1755⟩,⟨Z2649,(R (R Z7008 u64 64) u128 128),Z2649,Z2649⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z4946,Z989,Z989⟩,⟨(R Z1859 u40 40),Z6044,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2678,(R Z7063 u16 16),Z2678,Z2678⟩⟩,⟨⟨Z187,(R (R Z4002 u27 27) u91 91),Z187,Z187⟩,⟨(R u22 Z1115 22),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6332,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u104 Z2876 104),(R Z7324 u16 16),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u104 Z389 104),(R (R Z4496 u27 27) u91 91),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u90 Z1339 90),Z5312,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u45 Z2300 45),(R Z6732 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3103 u128 128),Z7457,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4761 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 (R u90 Z1552 90) 93),Z5760,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u113 Z2517 113),(R Z6922 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3403,Z7736,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,Z5017,Z1005,Z1005⟩,⟨(R u104 (R u102 Z1970 102) 104),(R (R Z6100 u64 64) u128 128),(R u104 (R u102 Z1970 102) 104),(R u104 (R u102 Z1970 102) 104)⟩,⟨Z2731,(R Z7175 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4076 u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1162 23),(R Z5172 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2210 43),Z6420,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2960,(R Z7353 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z459,(R (R Z4512 u27 27) u91 91),Z459,Z459⟩,⟨(R u90 Z1355 90),Z5388,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 Z2323 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7530 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4797,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1636,Z5786,Z1636,Z1636⟩,⟨(R u113 Z2555 113),Z6942,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3456,Z7792,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3849,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,Z5049,Z1030,Z1030⟩,⟨Z2012,Z6214,Z2012,Z2012⟩,⟨(R u23 Z2797 23),(R (R Z7256 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4168 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1210 23),(R Z5190 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2233 107),Z6534,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2988 90),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u43 Z516 43),Z4608,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u90 Z1453 90),(R (R Z5673 u27 27) u91 91),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6817 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3210 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z812,Z4869,Z812,Z812⟩,⟨(R Z1673 u128 128),Z5852,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2617 113),Z6978,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3553⟩⟩,⟨⟨⟨Z162,Z3876,Z162,Z162⟩,⟨(R u22 Z1099 22),(R Z5071 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u104 Z2083 104),(R Z6274 u16 16),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨(R Z2839 u87 87),(R Z7303 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z356,Z4246,Z356,Z356⟩,⟨(R (R Z1249 u86 86) u87 87),Z5270,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u43 Z2249 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3037 107),Z7414,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z588 u16 16),Z4720,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1507 93),(R (R Z5696 u27 27) u91 91),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6880 u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3325,Z7655,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4903,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1775 102),Z5962,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2653,(R (R Z7021 u64 64) u128 128),Z2653,Z2653⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,(R (R Z4993 u27 27) u91 91),Z993,Z993⟩,⟨(R u104 Z1869 104),Z6066,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u49 Z2687 49),Z7102,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z191,Z4012,Z191,Z191⟩,⟨(R u23 Z1150 23),(R Z5151 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2155,Z6340,Z2155,Z2155⟩,⟨(R u104 Z2885 104),(R Z7330 u16 16),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4500 u27 27) u91 91),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1343 90),(R (R Z5358 u27 27) u91 91),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2308 45),(R (R Z6763 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3111 45),(R (R Z7485 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4767 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1581 23),Z5772,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2524 49),(R Z6927 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R (R Z7762 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1009,Z5023,Z1009,Z1009⟩,⟨(R u102 Z1979 102),Z6110,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u22 Z2749 22),(R Z7183 u16 16),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z247,Z4100,Z247,Z247⟩,⟨(R u23 Z1166 23),(R Z5177 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2218 43),Z6450,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2971 u26 26),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z472,Z4566,Z472,Z472⟩,⟨(R u90 Z1359 90),Z5410,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u109 Z2327 109),Z6783,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3176,(R (R Z7563 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z752,(R (R Z4843 u27 27) u91 91),Z752,Z752⟩,⟨(R (R Z1649 u16 16) u64 64),Z5807,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2575,Z6960,Z2575,Z2575⟩,⟨Z3463,(R (R Z7829 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1036,Z5053,Z1036,Z1036⟩,⟨(R Z2021 u40 40),(R (R Z6230 u64 64) u128 128),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u23 Z2806 23),(R (R Z7271 u64 64) u128 128),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z333,(R Z4182 u78 78),Z333,Z333⟩,⟨(R u22 Z1214 22),Z5198,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2237 107),(R (R Z6568 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2992 90),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u43 Z530 43),Z4676,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1457,(R (R Z5677 u27 27) u91 91),Z1457,Z1457⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6828 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3234 u64 64),Z7603,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z822,Z4875,Z822,Z822⟩,⟨(R Z1677 u128 128),Z5856,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨Z2636,(R (R Z6991 u64 64) u128 128),Z2636,Z2636⟩,Z3586⟩⟩,⟨⟨⟨Z167,Z3880,Z167,Z167⟩,⟨(R u22 Z1103 22),(R Z5083 u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u104 (R u102 Z2087 102) 104),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u104 (R u102 Z2087 102) 104),(R u104 (R u102 Z2087 102) 104)⟩,⟨Z2847,(R Z7308 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4290,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1253 u86 86),Z5275,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u107 Z2269 107),Z6690,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3056,Z7425,Z3056,Z3056⟩⟩,⟨⟨Z597,Z4742,Z597,Z597⟩,⟨(R u93 Z1514 93),(R (R Z5700 u27 27) u91 91),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u49 Z2490 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R (R Z7659 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z883,(R Z4911 u78 78),Z883,Z883⟩,⟨(R u43 Z1801 43),Z5976,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2664,(R (R Z7033 u64 64) u128 128),Z2664,Z2664⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u23 Z943 23),(R Z4920 u78 78),(R u23 Z943 23),(R u23 Z943 23)⟩,⟨Z1833,Z6014,Z1833,Z1833⟩,⟨Z2671,(R (R Z7052 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z177,Z3885,Z177,Z177⟩,⟨(R u22 Z1108 22),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u104 Z2092 104),Z6304,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7316 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z381,(R (R Z4489 u27 27) u91 91),Z381,Z381⟩,⟨(R (R Z1279 u26 26) u29 29),Z5296,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2274 107),(R (R Z6706 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3077 u64 64),Z7435,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z612,Z4749,Z612,Z612⟩,⟨Z1519,(R (R Z5705 u27 27) u91 91),Z1519,Z1519⟩,⟨(R u113 Z2509 113),Z6913,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3373,(R (R Z7681 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,(R (R Z4999 u27 27) u91 91),Z998,Z998⟩,⟨Z1887,Z6082,Z1887,Z1887⟩,⟨(R u113 Z2713 113),Z7140,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4042,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1155 23),(R Z5156 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2195,Z6366,Z2195,Z2195⟩,⟨(R u113 Z2937 113),(R Z7335 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u104 Z399 104),(R (R Z4505 u27 27) u91 91),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R u90 Z1348 90),Z5373,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 Z2313 109),(R Z6768 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3134 109),Z7504,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z692 u16 16),Z4783,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1608,Z5778,Z1608,Z1608⟩,⟨(R u49 Z2530 49),Z6932,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3436,Z7773,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1020,Z5039,Z1020,Z1020⟩,⟨(R u104 (R u102 Z1984 102) 104),Z6138,(R u104 (R u102 Z1984 102) 104),(R u104 (R u102 Z1984 102) 104)⟩,⟨(R u102 Z2772 102),(R (R Z7214 u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4120,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u23 (R u22 Z1203 22) 23),(R Z5182 u78 78),(R u23 (R u22 Z1203 22) 23),(R u23 (R u22 Z1203 22) 23)⟩,⟨(R u43 Z2225 43),Z6478,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2979 90),(R Z7368 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4578,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1433,(R (R Z5665 u27 27) u91 91),Z1433,Z1433⟩,⟨(R u45 Z2333 45),Z6794,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3184 u64 64),Z7574,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z774,(R (R Z4848 u27 27) u91 91),Z774,Z774⟩,⟨Z1657,Z5816,Z1657,Z1657⟩,⟨(R u113 Z2603 113),Z6967,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3489,(R (R Z7850 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨Z1041,(R Z5063 u78 78),Z1041,Z1041⟩,⟨Z2048,(R Z6244 u16 16),Z2048,Z2048⟩,⟨Z2827,(R (R Z7291 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z348,(R (R Z4206 u27 27) u91 91),Z348,Z348⟩,⟨Z1219,(R (R Z5252 u27 27) u91 91),Z1219,Z1219⟩,⟨Z2242,Z6590,Z2242,Z2242⟩,⟨(R u43 Z3007 43),Z7402,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u107 Z556 107),Z4690,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1494 93),(R (R Z5689 u27 27) u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6847 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3260 u128 128),(R (R Z7629 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z827 u78 78),Z4895,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1731,Z5865,Z1731,Z1731⟩,⟨Z2646,Z7004,Z2646,Z2646⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z985 u87 87),Z4934,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1847,(R Z6038 u16 16),Z1847,Z1847⟩,⟨Z2675,(R Z7056 u16 16),Z2675,Z2675⟩⟩,⟨⟨Z184,(R Z3978 u78 78),Z184,Z184⟩,⟨(R u22 Z1112 22),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u104 Z2100 104),Z6316,(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨Z2870,(R Z7321 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4493 u27 27) u91 91),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1335 90),Z5309,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2278 107),Z6716,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3100 u128 128),(R (R Z7452 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z616,(R (R (R Z4756 u27 27) u78 78) u91 91),Z616,Z616⟩,⟨(R u22 Z1539 22),Z5755,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u113 Z2514 113),(R Z6919 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3394,(R (R Z7687 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z5014,Z1002,Z1002⟩,⟨(R u109 (R u102 Z1924 102) 109),Z6092,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2720 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4073 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1159 23),(R Z5162 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2204,(R (R Z6398 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2952,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4509 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1352 90),Z5381,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2320 109),(R Z6775 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),Z7522,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z697 u16 16),Z4793,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1626,Z5783,Z1626,Z1626⟩,⟨(R u113 Z2552 113),Z6936,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3452,(R (R Z7781 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3843,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,Z5044,Z1027,Z1027⟩,⟨(R u102 Z1989 102),(R (R Z6168 u64 64) u128 128),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2787,Z7229,Z2787,Z2787⟩⟩,⟨⟨(R u23 Z310 23),(R Z4152 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1207 23),(R Z5187 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2229 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u90 Z2985 90),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u90 Z505 90),Z4586,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1450 90),(R (R Z5669 u27 27) u91 91),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2356 109),Z6802,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3207 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z809,Z4865,Z809,Z809⟩,⟨Z1665,Z5846,Z1665,Z1665⟩,⟨(R u113 Z2613 113),Z6973,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3506⟩⟩,⟨⟨⟨Z159,Z3873,Z159,Z159⟩,⟨(R u22 Z1096 22),(R Z5068 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 (R u102 Z2079 102) 104),(R Z6260 u16 16),(R u104 (R u102 Z2079 102) 104),(R u104 (R u102 Z2079 102) 104)⟩,⟨(R Z2836 u87 87),(R Z7297 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),Z4220,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1246,(R (R Z5256 u27 27) u91 91),Z1246,Z1246⟩,⟨(R u43 Z2246 43),(R (R Z6600 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3028 107),Z7411,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z579,Z4704,Z579,Z579⟩,⟨(R u93 Z1504 93),(R (R Z5693 u27 27) u91 91),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6868 u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3317,(R (R Z7651 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4899,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1756 u38 38),Z5869,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2650,Z7012,Z2650,Z2650⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,Z4949,Z990,Z990⟩,⟨Z1861,Z6048,Z1861,Z1861⟩,⟨Z2679,(R Z7064 u16 16),Z2679,Z2679⟩⟩,⟨⟨Z188,(R (R Z4003 u27 27) u91 91),Z188,Z188⟩,⟨(R u22 Z1116 22),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6334,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u104 Z2878 104),(R Z7325 u16 16),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z391,(R (R Z4497 u27 27) u91 91),Z391,Z391⟩,⟨(R u90 Z1340 90),(R (R Z5353 u27 27) u91 91),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u45 Z2301 45),Z6745,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3104 u128 128),(R (R Z7460 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4764 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u90 Z1558 90),Z5769,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2518 113),(R Z6923 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3405,Z7737,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,Z5018,Z1006,Z1006⟩,⟨(R u104 (R u102 Z1973 102) 104),Z6102,(R u104 (R u102 Z1973 102) 104),(R u104 (R u102 Z1973 102) 104)⟩,⟨Z2734,(R Z7176 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z237 65),Z4082,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1163 23),(R Z5173 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 Z2212 43),Z6440,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2963,(R Z7354 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z460,Z4554,Z460,Z460⟩,⟨(R u90 Z1356 90),Z5405,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u109 Z2324 109),Z6779,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7538 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4839 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1646 u16 16),Z5802,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2556 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3458,(R (R Z7793 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3852,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1031,Z5050,Z1031,Z1031⟩,⟨(R Z2017 u40 40),Z6218,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u23 Z2802 23),Z7257,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z328,(R Z4172 u78 78),Z328,Z328⟩,⟨(R u23 Z1211 23),(R Z5191 u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2234 107),Z6550,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2989,(R Z7392 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u43 Z519 43),Z4614,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1454 90),(R (R Z5674 u27 27) u91 91),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2361 109),Z6819,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,Z7598,Z3211,Z3211⟩⟩,⟨⟨Z813,Z4870,Z813,Z813⟩,⟨(R Z1674 u128 128),Z5853,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨Z2626,Z6980,Z2626,Z2626⟩,Z3581⟩⟩,⟨⟨⟨Z164,Z3877,Z164,Z164⟩,⟨(R u22 Z1100 22),(R Z5072 u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u104 Z2084 104),(R Z6278 u16 16),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2840,(R Z7305 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z359,Z4248,Z359,Z359⟩,⟨(R (R Z1250 u86 86) u87 87),Z5271,(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨(R u43 Z2250 43),Z6674,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3042 107),Z7419,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4732,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1509 93),(R (R Z5697 u27 27) u91 91),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u104 Z2476 104),Z6881,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3327,Z7656,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4904 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,(R Z5966 u16 16),Z1781,Z1781⟩,⟨Z2654,Z7027,Z2654,Z2654⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z994,(R (R Z4995 u27 27) u91 91),Z994,Z994⟩,⟨(R u104 Z1875 104),Z6068,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u49 Z2688 49),Z7109,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z192,Z4016,Z192,Z192⟩,⟨(R u23 Z1151 23),(R Z5152 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2175,Z6342,Z2175,Z2175⟩,⟨(R Z2888 u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u104 Z395 104),(R (R Z4501 u27 27) u91 91),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u90 Z1344 90),(R (R Z5359 u27 27) u91 91),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u45 Z2309 45),(R Z6764 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3113 45),(R (R Z7487 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4772 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1582,Z5773,Z1582,Z1582⟩,⟨(R u49 Z2525 49),(R Z6928 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3420,(R (R Z7765 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1016,Z5024,Z1016,Z1016⟩,⟨(R u104 (R u102 Z1980 102) 104),Z6112,(R u104 (R u102 Z1980 102) 104),(R u104 (R u102 Z1980 102) 104)⟩,⟨Z2762,(R Z7184 u16 16),Z2762,Z2762⟩⟩,⟨⟨Z249,Z4102,Z249,Z249⟩,⟨(R u23 Z1167 23),(R Z5178 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2221 43),Z6454,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2972 u26 26),(R Z7362 u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z477,Z4568,Z477,Z477⟩,⟨Z1413,Z5412,Z1413,Z1413⟩,⟨(R u109 Z2328 109),Z6784,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3179 u64 64),Z7568,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z753,(R (R Z4844 u27 27) u91 91),Z753,Z753⟩,⟨(R (R Z1650 u16 16) u64 64),Z5808,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),Z6961,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3464,(R (R Z7831 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1037,Z5054,Z1037,Z1037⟩,⟨Z2022,(R (R Z6232 u64 64) u128 128),Z2022,Z2022⟩,⟨(R u23 Z2807 23),Z7276,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z335,(R Z4184 u78 78),Z335,Z335⟩,⟨(R u22 Z1215 22),Z5206,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u107 Z2238 107),Z6574,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2993,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u107 Z542 107),Z4680,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1458,(R (R Z5678 u27 27) u91 91),Z1458,Z1458⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6838 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3235 u64 64),(R (R Z7604 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z823,Z4884,Z823,Z823⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5859,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2638,Z6997,Z2638,Z2638⟩,Z3613⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,⟨(R u22 Z1104 22),(R Z5084 u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u104 (R u102 Z2088 102) 104),Z6294,(R u104 (R u102 Z2088 102) 104),(R u104 (R u102 Z2088 102) 104)⟩,⟨Z2853,(R Z7309 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4474 u27 27) u91 91),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1254,Z5276,Z1254,Z1254⟩,⟨(R u107 Z2270 107),Z6692,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3067,Z7426,Z3067,Z3067⟩⟩,⟨⟨Z602,Z4744,Z602,Z602⟩,⟨(R u93 Z1515 93),(R (R Z5701 u27 27) u91 91),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u49 Z2496 49),(R Z6901 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3351,(R (R Z7666 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z907 u26 26),(R Z4915 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1815 107),Z5990,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2665,(R (R Z7035 u64 64) u128 128),Z2665,Z2665⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z960 u27 27),(R (R Z4925 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1837,(R (R Z6026 u64 64) u128 128),Z1837,Z1837⟩,⟨Z2672,(R Z7053 u16 16),Z2672,Z2672⟩⟩,⟨⟨Z178,Z3886,Z178,Z178⟩,⟨(R u22 Z1109 22),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u104 Z2093 104),Z6306,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7318 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z382,(R (R Z4490 u27 27) u91 91),Z382,Z382⟩,⟨(R u93 (R u90 Z1286 90) 93),Z5297,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2275 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3078 u64 64),Z7444,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z613,Z4750,Z613,Z613⟩,⟨(R u22 Z1533 22),(R (R Z5706 u27 27) u91 91),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u113 Z2510 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3375,Z7683,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,(R (R Z5000 u27 27) u91 91),Z999,Z999⟩,⟨Z1890,Z6086,Z1890,Z1890⟩,⟨(R u113 Z2714 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z205 1),Z4044,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u23 Z1156 23),(R Z5159 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2201,Z6384,Z2201,Z2201⟩,⟨Z2942,(R Z7339 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z400,(R (R Z4506 u27 27) u91 91),Z400,Z400⟩,⟨(R u90 Z1349 90),Z5375,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 Z2314 109),(R Z6769 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3137 109),Z7507,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4787 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1614 93),Z5779,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2549 113),Z6933,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3437,Z7774,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1021,Z5041,Z1021,Z1021⟩,⟨(R u104 (R u102 Z1985 102) 104),Z6140,(R u104 (R u102 Z1985 102) 104),(R u104 (R u102 Z1985 102) 104)⟩,⟨(R u102 Z2774 102),Z7215,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z300,(R (R (R Z4142 u27 27) u78 78) u91 91),Z300,Z300⟩,⟨(R u23 (R u22 Z1204 22) 23),(R Z5183 u78 78),(R u23 (R u22 Z1204 22) 23),(R u23 (R u22 Z1204 22) 23)⟩,⟨(R u107 Z2226 107),Z6480,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2982 90),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4580,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1434 u26 26) u27 27),(R (R Z5666 u27 27) u91 91),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u45 Z2335 45),Z6796,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3189,Z7576,Z3189,Z3189⟩⟩,⟨⟨Z775,Z4859,Z775,Z775⟩,⟨Z1659,Z5839,Z1659,Z1659⟩,⟨(R u113 Z2604 113),Z6969,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3498,(R (R Z7851 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3866,Z146,Z146⟩,⟨Z1042,(R Z5064 u78 78),Z1042,Z1042⟩,⟨(R u104 (R u102 Z2076 102) 104),(R Z6246 u16 16),(R u104 (R u102 Z2076 102) 104),(R u104 (R u102 Z2076 102) 104)⟩,⟨Z2830,(R Z7293 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4207 u27 27) u91 91),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1221,(R (R Z5253 u27 27) u91 91),Z1221,Z1221⟩,⟨(R u43 Z2243 43),Z6592,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3011 43),Z7406,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z559 u91 91),Z4692,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1497 93),(R (R Z5690 u27 27) u91 91),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6851,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3261 u128 128),(R (R Z7631 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z828,Z4896,Z828,Z828⟩,⟨Z1746,Z5866,Z1746,Z1746⟩,⟨Z2647,Z7005,Z2647,Z2647⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z986 u91 91),(R (R Z4940 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1853,(R Z6040 u16 16),Z1853,Z1853⟩,⟨Z2676,(R Z7058 u16 16),Z2676,Z2676⟩⟩,⟨⟨Z185,(R Z3980 u78 78),Z185,Z185⟩,⟨(R u22 Z1113 22),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6322,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u104 Z2872 104),(R Z7322 u16 16),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z387,(R (R Z4494 u27 27) u91 91),Z387,Z387⟩,⟨(R u90 Z1337 90),Z5310,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2294,Z6727,Z2294,Z2294⟩,⟨(R Z3101 u128 128),Z7453,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z617,(R Z4758 u78 78),Z617,Z617⟩,⟨(R u93 (R u90 Z1546 90) 93),Z5757,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u113 Z2515 113),(R Z6920 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3395,(R (R Z7704 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,Z5015,Z1003,Z1003⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6094,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2725 113),(R Z7173 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4074 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1160 23),(R Z5163 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2205,Z6404,Z2205,Z2205⟩,⟨Z2957,(R Z7348 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4510 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1353 90),Z5384,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2321 109),(R Z6776 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3145 109),Z7526,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z724,Z4795,Z724,Z724⟩,⟨Z1627,Z5784,Z1627,Z1627⟩,⟨(R u113 Z2553 113),Z6937,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3454,Z7788,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3847,Z88,Z88⟩,⟨Z1028,Z5047,Z1028,Z1028⟩,⟨(R u102 Z1994 102),Z6174,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2795,Z7234,Z2795,Z2795⟩⟩,⟨⟨(R u23 Z314 23),(R Z4156 u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1208 23),(R Z5188 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2230 107),Z6498,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2986,(R Z7388 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R Z507 u78 78),Z4588,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u90 Z1451 90),(R (R Z5670 u27 27) u91 91),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3208 u128 128),Z7588,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z810,Z4866,Z810,Z810⟩,⟨Z1668,Z5848,Z1668,Z1668⟩,⟨(R u113 Z2614 113),Z6975,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3528⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,⟨(R u22 Z1097 22),(R Z5069 u78 78),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u104 Z2080 104),(R Z6264 u16 16),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z2837 u87 87),(R Z7298 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z353,Z4232,Z353,Z353⟩,⟨Z1247,(R (R Z5257 u27 27) u91 91),Z1247,Z1247⟩,⟨(R u43 Z2247 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3031 107),Z7412,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z586 u16 16),Z4708,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1505 93),(R (R Z5694 u27 27) u91 91),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6874,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3318,Z7652,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4900,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1768 102),Z5871,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2651,(R (R Z7015 u64 64) u128 128),Z2651,Z2651⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,Z4950,Z991,Z991⟩,⟨(R Z1862 u40 40),Z6054,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2680,(R Z7065 u16 16),Z2680,Z2680⟩⟩,⟨⟨Z189,(R (R Z4004 u27 27) u91 91),Z189,Z189⟩,⟨(R u22 Z1119 22),(R Z5148 u78 78),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6336,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2879,(R Z7327 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4498 u27 27) u91 91),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1341 90),(R (R Z5354 u27 27) u91 91),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2306 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3105,Z7464,Z3105,Z3105⟩⟩,⟨⟨(R u45 Z627 45),(R Z4765 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1572,Z5770,Z1572,Z1572⟩,⟨(R u113 Z2521 113),(R Z6924 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3412,(R (R Z7740 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1007,Z5019,Z1007,Z1007⟩,⟨(R u102 Z1975 102),(R Z6106 u16 16),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2736,(R Z7178 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z239 65),Z4084,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1164 23),(R Z5174 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2213 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2968 u26 26),(R Z7357 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z466,Z4556,Z466,Z466⟩,⟨(R u90 Z1357 90),Z5408,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 Z2325 109),Z6780,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R (R Z7545 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4840 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1647 u64 64),Z5804,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3460,(R (R Z7795 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,Z5051,Z1032,Z1032⟩,⟨(R Z2018 u40 40),Z6222,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u23 Z2803 23),Z7261,(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨Z330,(R Z4176 u78 78),Z330,Z330⟩,⟨(R u22 Z1212 22),(R Z5192 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2235 107),Z6554,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u90 Z2990 90),(R Z7393 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u43 Z521 43),Z4616,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1455 90),(R (R Z5675 u27 27) u91 91),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6821,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3222,Z7600,Z3222,Z3222⟩⟩,⟨⟨Z820,Z4873,Z820,Z820⟩,⟨(R Z1675 u128 128),Z5854,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨Z2628,(R (R Z6981 u64 64) u128 128),Z2628,Z2628⟩,Z3582⟩⟩,⟨⟨⟨Z165,Z3878,Z165,Z165⟩,⟨(R u22 Z1101 22),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u104 Z2085 104),(R Z6280 u16 16),(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨Z2841,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z365,Z4252,Z365,Z365⟩,⟨(R (R Z1251 u86 86) u87 87),Z5273,(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨(R u43 Z2251 43),(R (R Z6686 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3047 u91 91),(R (R Z7422 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4739 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1510 93),(R (R Z5698 u27 27) u91 91),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u104 Z2479 104),(R (R Z6883 u64 64) u128 128),(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3328,Z7657,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4905 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,Z5970,Z1784,Z1784⟩,⟨Z2659,(R (R Z7030 u64 64) u128 128),Z2659,Z2659⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z995,(R (R Z4996 u27 27) u91 91),Z995,Z995⟩,⟨Z1879,Z6070,Z1879,Z1879⟩,⟨(R u49 Z2692 49),Z7115,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z193,Z4032,Z193,Z193⟩,⟨(R u23 Z1152 23),(R Z5153 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2176,(R (R Z6346 u64 64) u128 128),Z2176,Z2176⟩,⟨(R u49 Z2902 49),(R Z7332 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z396,(R (R Z4502 u27 27) u91 91),Z396,Z396⟩,⟨(R u90 Z1345 90),(R (R Z5360 u27 27) u91 91),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u45 Z2310 45),(R Z6765 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3117 45),(R (R Z7500 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4774,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u23 Z1592 23),Z5774,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2527 49),(R Z6929 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3432,(R (R Z7768 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,Z5026,Z1017,Z1017⟩,⟨(R u104 (R u102 Z1981 102) 104),Z6116,(R u104 (R u102 Z1981 102) 104),(R u104 (R u102 Z1981 102) 104)⟩,⟨(R u102 Z2763 102),(R Z7186 u16 16),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z258,Z4108,Z258,Z258⟩,⟨(R u23 Z1168 23),(R Z5179 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2222 43),Z6458,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2973,(R Z7363 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R Z480 u26 26),Z4572,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1430,Z5413,Z1430,Z1430⟩,⟨Z2329,Z6788,Z2329,Z2329⟩,⟨(R Z3180 u64 64),Z7569,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4845 u27 27) u91 91),Z758,Z758⟩,⟨(R (R Z1651 u16 16) u64 64),Z5812,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),Z6962,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3465,(R (R Z7845 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,Z5055,Z1038,Z1038⟩,⟨(R u104 Z2028 104),(R Z6234 u16 16),(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2815,Z7285,Z2815,Z2815⟩⟩,⟨⟨Z341,(R Z4188 u78 78),Z341,Z341⟩,⟨(R u22 Z1216 22),(R (R Z5248 u27 27) u91 91),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u107 Z2239 107),Z6582,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2999,Z7398,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z545 107),Z4684,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1459,(R (R Z5679 u27 27) u91 91),Z1459,Z1459⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6839,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3236 u64 64),(R (R Z7611 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z824 u78 78),Z4886,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5860,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2639,(R (R Z7000 u64 64) u128 128),Z2639,Z2639⟩,Z3614⟩⟩,⟨⟨⟨Z173,Z3882,Z173,Z173⟩,⟨(R u22 Z1105 22),(R Z5085 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u104 (R u102 Z2089 102) 104),Z6296,(R u104 (R u102 Z2089 102) 104),(R u104 (R u102 Z2089 102) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7310 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4476 u27 27) u91 91),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z5283,(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2271 107),Z6694,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3073 u64 64),Z7429,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z608,Z4745,Z608,Z608⟩,⟨(R u93 Z1516 93),(R (R Z5702 u27 27) u91 91),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2505 49),Z6904,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3352,Z7669,Z3352,Z3352⟩⟩,⟨⟨(R u90 Z923 90),(R Z4917 u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u107 Z1819 107),Z5994,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2667,(R (R Z7036 u64 64) u128 128),Z2667,Z2667⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z983 u87 87) u91 91),Z4930,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1840,Z6032,Z1840,Z1840⟩,⟨Z2673,(R Z7054 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z179,Z3970,Z179,Z179⟩,⟨(R u22 Z1110 22),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u104 Z2094 104),Z6310,(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨Z2867,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z384,(R (R Z4491 u27 27) u91 91),Z384,Z384⟩,⟨(R u93 (R u90 Z1287 90) 93),Z5301,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u107 Z2276 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3093,Z7448,Z3093,Z3093⟩⟩,⟨⟨Z614,(R Z4751 u78 78),Z614,Z614⟩,⟨(R u22 Z1534 22),(R (R Z5707 u27 27) u91 91),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u113 Z2511 113),(R Z6917 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3392,(R (R Z7684 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z1000,(R (R Z5001 u27 27) u91 91),Z1000,Z1000⟩,⟨(R u45 Z1905 45),Z6088,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2718 113),Z7163,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4048,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1157 23),(R Z5160 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2202,Z6386,Z2202,Z2202⟩,⟨Z2946,(R Z7340 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4507 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1350 90),Z5378,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2316 109),(R Z6770 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3139 109),(R (R Z7511 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z694 u16 16),Z4789,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5781,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2550 113),Z6934,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3439,(R (R Z7775 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1022,Z5042,Z1022,Z1022⟩,⟨(R u102 Z1986 102),Z6154,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u102 Z2777 102),Z7218,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u23 Z308 23),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 (R u22 Z1205 22) 23),(R Z5185 u78 78),(R u23 (R u22 Z1205 22) 23),(R u23 (R u22 Z1205 22) 23)⟩,⟨(R u107 Z2227 107),Z6486,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2983,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z500,Z4582,Z500,Z500⟩,⟨(R (R Z1436 u26 26) u27 27),(R (R Z5667 u27 27) u91 91),(R (R Z1436 u26 26) u27 27),(R (R Z1436 u26 26) u27 27)⟩,⟨(R u45 Z2336 45),Z6797,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3205 u128 128),(R (R Z7577 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z776,Z4861,Z776,Z776⟩,⟨Z1662,Z5840,Z1662,Z1662⟩,⟨(R u113 Z2605 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3500,(R (R Z7852 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z152,Z3867,Z152,Z152⟩,⟨(R u93 Z1088 93),(R Z5066 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 (R u102 Z2077 102) 104),(R Z6248 u16 16),(R u104 (R u102 Z2077 102) 104),(R u104 (R u102 Z2077 102) 104)⟩,⟨Z2834,(R Z7294 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4208 u27 27) u91 91),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1244,(R (R Z5254 u27 27) u91 91),Z1244,Z1244⟩,⟨(R u43 Z2244 43),Z6594,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3016 43),Z7407,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z565,Z4696,Z565,Z565⟩,⟨(R u93 Z1501 93),(R (R Z5691 u27 27) u91 91),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨Z2435,Z6854,Z2435,Z2435⟩,⟨(R Z3262 u128 128),(R (R Z7632 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z829 u78 78),Z4897,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1754 u38 38),Z5867,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2648,Z7007,Z2648,Z2648⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z988 u87 87) u91 91),Z4943,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R Z1858 u40 40),Z6042,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2677,(R Z7059 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z186,(R (R Z4001 u27 27) u91 91),Z186,Z186⟩,⟨(R u22 Z1114 22),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6330,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2873,(R Z7323 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u104 Z388 104),(R (R Z4495 u27 27) u91 91),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u90 Z1338 90),Z5311,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u45 Z2299 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3102,Z7456,Z3102,Z3102⟩⟩,⟨⟨Z618,(R Z4759 u78 78),Z618,Z618⟩,⟨(R u93 Z1549 93),Z5759,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2516 113),(R Z6921 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3399,(R (R Z7726 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,Z5016,Z1004,Z1004⟩,⟨(R u109 Z1930 109),(R (R Z6098 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R Z7174 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4075 u27 27) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1161 23),(R Z5164 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2206,Z6416,Z2206,Z2206⟩,⟨Z2958,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z455,(R (R Z4511 u27 27) u91 91),Z455,Z455⟩,⟨(R u90 Z1354 90),Z5387,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u109 Z2322 109),(R Z6777 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7527,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4796,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1630,Z5785,Z1630,Z1630⟩,⟨(R u113 Z2554 113),Z6938,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3455,(R (R Z7790 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3848,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,Z5048,Z1029,Z1029⟩,⟨Z1996,Z6198,Z1996,Z1996⟩,⟨(R u23 Z2796 23),(R (R Z7237 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u23 Z317 23),(R Z4166 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1209 23),(R Z5189 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2232 107),Z6518,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2987 90),(R Z7390 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z512,Z4600,Z512,Z512⟩,⟨(R u90 Z1452 90),(R (R Z5671 u27 27) u91 91),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2358 109),Z6813,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,Z7593,Z3209,Z3209⟩⟩,⟨⟨Z811,Z4867,Z811,Z811⟩,⟨Z1672,Z5851,Z1672,Z1672⟩,⟨(R u113 Z2616 113),Z6977,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3531⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,⟨(R u22 Z1098 22),(R Z5070 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u104 Z2082 104),(R Z6266 u16 16),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z2838 u87 87),(R Z7302 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z354,Z4240,Z354,Z354⟩,⟨(R (R Z1248 u86 86) u87 87),Z5268,(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨(R u43 Z2248 43),Z6638,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3033 107),Z7413,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4716,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1506 93),(R (R Z5695 u27 27) u91 91),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6877 u64 64) u128 128),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3323,Z7653,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4902,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1774 102),Z5872,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2652,Z7018,Z2652,Z2652⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,(R (R Z4992 u27 27) u91 91),Z992,Z992⟩,⟨(R Z1863 u40 40),Z6056,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2682 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z190,Z4010,Z190,Z190⟩,⟨(R u23 Z1149 23),(R Z5150 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6338,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u104 Z2882 104),(R Z7328 u16 16),(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z393,(R (R Z4499 u27 27) u91 91),Z393,Z393⟩,⟨(R u90 Z1342 90),(R (R Z5357 u27 27) u91 91),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2307 45),(R Z6748 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 Z3108 45),(R (R Z7482 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4766 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1580 23),Z5771,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2523 49),(R Z6925 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3413,(R (R Z7753 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1008,Z5020,Z1008,Z1008⟩,⟨(R u102 Z1976 102),(R Z6108 u16 16),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2745,(R Z7179 u16 16),Z2745,Z2745⟩⟩,⟨⟨Z244,Z4088,Z244,Z244⟩,⟨(R u23 Z1165 23),(R Z5176 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2214 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2970 u26 26),(R Z7358 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z470,Z4562,Z470,Z470⟩,⟨(R u90 Z1358 90),Z5409,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 Z2326 109),Z6781,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3165,(R (R Z7560 u64 64) u128 128),Z3165,Z3165⟩⟩,⟨⟨Z750,(R (R Z4842 u27 27) u91 91),Z750,Z750⟩,⟨(R (R Z1648 u16 16) u64 64),Z5806,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z6959,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3462,(R (R Z7796 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1033,Z5052,Z1033,Z1033⟩,⟨(R Z2020 u40 40),Z6226,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u23 Z2805 23),(R (R Z7264 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z331,(R Z4180 u78 78),Z331,Z331⟩,⟨(R u22 Z1213 22),(R (R Z5196 u27 27) u91 91),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u107 Z2236 107),(R (R Z6566 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2991 90),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u43 Z525 43),Z4620,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1456,(R (R Z5676 u27 27) u91 91),Z1456,Z1456⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6824,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3232 u64 64),Z7601,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z821,Z4874,Z821,Z821⟩,⟨(R Z1676 u128 128),Z5855,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨Z2633,Z6983,Z2633,Z2633⟩,Z3585⟩⟩,⟨⟨⟨Z166,Z3879,Z166,Z166⟩,⟨(R u22 Z1102 22),(R Z5079 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u104 (R u102 Z2086 102) 104),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u104 (R u102 Z2086 102) 104),(R u104 (R u102 Z2086 102) 104)⟩,⟨Z2844,(R Z7307 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4268 u27 27) u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1252 u87 87),Z5274,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2252 43),(R (R Z6688 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3052,Z7424,Z3052,Z3052⟩⟩,⟨⟨Z596,Z4741,Z596,Z596⟩,⟨(R u93 Z1513 93),(R (R Z5699 u27 27) u91 91),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R Z2484 u128 128),(R Z6885 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3337,Z7658,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),Z5972,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,Z7032,Z2663,Z2663⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z996,(R (R Z4997 u27 27) u91 91),Z996,Z996⟩,⟨(R u104 Z1880 104),Z6072,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u113 Z2708 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z4036,Z194,Z194⟩,⟨(R u23 Z1153 23),(R Z5154 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2177,(R (R Z6348 u64 64) u128 128),Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R Z7333 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4503 u27 27) u91 91),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1346 90),(R (R Z5361 u27 27) u91 91),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u45 Z2311 45),(R Z6766 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3119 45),Z7502,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4781,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1601 93),Z5775,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2528 49),(R Z6930 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3433,Z7769,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,Z5027,Z1018,Z1018⟩,⟨(R u104 (R u102 Z1982 102) 104),Z6130,(R u104 (R u102 Z1982 102) 104),(R u104 (R u102 Z1982 102) 104)⟩,⟨(R u102 Z2768 102),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u22 Z261 22),Z4114,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1201,(R Z5180 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2223 43),Z6460,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2975,(R Z7365 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R Z483 u26 26),Z4574,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1431,Z5415,Z1431,Z1431⟩,⟨(R u45 Z2330 45),Z6789,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3181 u64 64),Z7571,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z772,(R (R Z4846 u27 27) u91 91),Z772,Z772⟩,⟨Z1653,Z5814,Z1653,Z1653⟩,⟨(R u49 Z2586 49),Z6964,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3467,(R (R Z7847 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1039,Z5056,Z1039,Z1039⟩,⟨(R u104 Z2032 104),(R Z6236 u16 16),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2818,(R (R Z7286 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z344,Z4190,Z344,Z344⟩,⟨(R u22 Z1217 22),(R (R Z5249 u27 27) u91 91),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u107 Z2240 107),Z6586,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3002 43),Z7399,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z547 107),Z4686,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1464 u91 91),(R (R Z5687 u27 27) u91 91),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6843,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3237,(R (R Z7617 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R Z825 u78 78),Z4887,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5862,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2640,Z7001,Z2640,Z2640⟩,Z3615⟩⟩,⟨⟨⟨Z175,Z3883,Z175,Z175⟩,⟨(R u22 Z1106 22),(R Z5086 u78 78),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u104 (R u102 Z2090 102) 104),Z6300,(R u104 (R u102 Z2090 102) 104),(R u104 (R u102 Z2090 102) 104)⟩,⟨(R Z2862 u64 64),(R Z7311 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4480 u27 27) u91 91),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),Z5284,(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2272 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3074 u64 64),Z7430,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z609,Z4747,Z609,Z609⟩,⟨(R u93 Z1517 93),(R (R Z5703 u27 27) u91 91),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u113 Z2506 113),Z6905,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,(R (R Z7672 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z924 90),(R Z4918 u78 78),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u107 Z1827 107),Z6010,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2669,(R Z7037 u16 16),Z2669,Z2669⟩,Z3660⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32687 ok32687)
