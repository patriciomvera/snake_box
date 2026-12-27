import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s40408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980598971) (lf 8707800042780114944038) (lf 57349)) (node (lf 855771350710796430) (lf 17047249022) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16577454263) (lf 1144016568389681192) (lf 16577454263) (lf 16577454263)) (node (lf 974937) (lf 6567833598545164107784) (lf 974937) (lf 974937))) (node (node (lf 22541666230281) (lf 3195139) (lf 8781505959779352690736) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 6863008529720864587792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 69823350956063) (lf 927853686846767180) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990885) (lf 6567806579146423091212) (lf 1990885) (lf 1990885))) (node (node (lf 81605370723237347941498886) (lf 3424565) (lf 9445831948510564352062) (lf 81605370723237347941498886)) (node (lf 25841409253391) (lf 12080021544) (lf 25841409253391) (lf 25841409253391)) (node (lf 117111747322053) (lf 950356289404665892) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846266603) (lf 8560081961807954444302) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 16913072252) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886871693) (lf 1153025966802100286) (lf 130305886871693) (lf 130305886871693)) (node (lf 8657903697) (lf 8707628904894762926116) (lf 8657903697) (lf 8657903697)))) (node (node (node (lf 1335431) (lf 114852675792889672658288700) (lf 8560081977201117233194) (lf 1335431)) (node (lf 55528894308389) (lf 9297843639466133225488) (lf 55528894308389) (lf 55528894308389)) (node (lf 1531963) (lf 7527082324569524437036) (lf 1531963) (lf 1531963)) (node (lf 1108004269683425430) (lf 1152996279987961864) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 900799099506311300) (lf 3195149) (lf 9003074054247129382960) (lf 900799099506311300)) (node (lf 26941055131685) (lf 10200875032) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691405471) (lf 936823495659749384) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047258149) (lf 8781442889593360089100) (lf 7047258149) (lf 7047258149))) (node (node (lf 113811198828687) (lf 3244351) (lf 9445804950002544263272) (lf 113811198828687)) (node (lf 131403519221927) (lf 112161729380396) (lf 131403519221927) (lf 131403519221927)) (node (lf 15503843527) (lf 950367284655325222) (lf 15503843527) (lf 15503843527)) (node (lf 110016824868412175078228012) (lf 6567779561946705330196) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117110136283269) (lf 3391869) (lf 117110136283269) (lf 117110136283269)) (node (lf 133603213615283) (lf 864777994169024542) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858300559) (lf 1153052360651571310) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224480056519836713138) (lf 9002812838871671652388) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2483200005) (lf 115457138711704186097745982) (lf 1071950177185005610) (lf 2483200005)) (node (lf 1368103) (lf 711647908646338576) (lf 1368103) (lf 1368103)) (node (lf 138001260109995) (lf 7600923345159537033262) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608356753915930) (lf 6051171644292049518604) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13624500363) (lf 3293473) (lf 9003074055346641010738) (lf 13624500363)) (node (lf 33538124849165) (lf 783709901133512728) (lf 33538124849165) (lf 33538124849165)) (node (lf 140200551833759) (lf 1062965519932293132) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369543845) (lf 9002866868873060663308) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957263) (lf 3391821) (lf 5435957263) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 102266661453876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668971721) (lf 1098994318964588586) (lf 128107668971721) (lf 128107668971721)) (node (lf 8523735119) (lf 8560081965106489327636) (lf 8523735119) (lf 8523735119))) (node (node (lf 12282159251) (lf 13087408144) (lf 12282159251) (lf 12282159251)) (node (lf 64324987412501) (lf 7084369466302363254814) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858317001) (lf 7674485120582419595272) (lf 114912858317001) (lf 114912858317001)) (node (lf 1135041812513980628) (lf 8707908128071660404772) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2617319431) (lf 8658083965) (lf 9003083058147849257002) (lf 2617319431)) (node (lf 26940786663461) (lf 1143993478645350416) (lf 26940786663461) (lf 26940786663461)) (node (lf 68723570810925) (lf 9371864822732938641460) (lf 68723570810925) (lf 68723570810925)) (node (lf 1769680) (lf 6272631652368769122316) (lf 1769680) (lf 1769680))) (node (node (lf 112709673787525) (lf 3244331) (lf 1071984262045827132) (lf 112709673787525)) (node (lf 8707655931444491223180) (lf 9372080980121890029592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 11806492703664705601584) (lf 950349691261059092) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1908841) (lf 6493992582353198022670) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059465) (lf 3514795) (lf 114908697059465) (lf 114908697059465)) (node (lf 3288703017) (lf 105565599039546) (lf 3288703017) (lf 3288703017)) (node (lf 1679437) (lf 1098994319501459506) (lf 1679437) (lf 1679437)) (node (lf 7449976937) (lf 9445804903823055896596) (lf 7449976937) (lf 7449976937))) (node (node (lf 3959676955) (lf 12886237248) (lf 3959676955) (lf 3959676955)) (node (lf 1098977826827436180) (lf 109962840096808) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728659) (lf 6272640657369000624136) (lf 1728659) (lf 1728659)) (node (lf 8658002025) (lf 7674638259462424887334) (lf 8658002025) (lf 8658002025))))) (node (node (node (node (lf 90119) (lf 16846315707) (lf 8781695105466144456742) (lf 90119)) (node (lf 4362280977) (lf 837765192699297838) (lf 4362280977) (lf 4362280977)) (node (lf 135801968418983) (lf 112163608428584) (lf 135801968418983) (lf 135801968418983)) (node (lf 974871) (lf 8560081958509419560968) (lf 974871) (lf 974871))) (node (node (lf 9740061028098481635332) (lf 3260675) (lf 8707746005082144538672) (lf 9740061028098481635332)) (node (lf 96218878664843) (lf 7600896307069098344464) (lf 96218878664843) (lf 96218878664843)) (node (lf 34638576082975) (lf 950337595827666952) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990887) (lf 7674611223571009454092) (lf 1990887) (lf 1990887))) (node (node (lf 96216999387275) (lf 3506487) (lf 8707908152260916215888) (lf 96216999387275)) (node (lf 61026049810447) (lf 1638440) (lf 61026049810447) (lf 61026049810447)) (node (lf 117111747289221) (lf 950367284521107492) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943819) (lf 936826793187835918) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801122323) (lf 3309941) (lf 46732801122323) (lf 46732801122323)) (node (lf 32439284441139) (lf 138552156323916) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886822541) (lf 1071972722945146948) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380159482921549904) (lf 792723698397610020) (lf 13577380159482921549904) (lf 13577380159482921549904)))) (node (node (node (lf 1597579) (lf 141304224768237) (lf 9445525692740786323498) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 94567664025616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064422427) (lf 7527136367765052981292) (lf 33539064422427) (lf 33539064422427)) (node (lf 729113) (lf 8560226073697495678984) (lf 729113) (lf 729113))) (node (node (lf 1138699) (lf 3326221) (lf 9445831940813982957616) (lf 1138699)) (node (lf 33538124898341) (lf 100065759117336) (lf 33538124898341) (lf 33538124898341)) (node (lf 140200686117047) (lf 1098994316682887176) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852564549) (lf 8560090967907697573900) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600842271574581174410) (lf 3440961) (lf 9445831973799331790956) (lf 7600842271574581174410)) (node (lf 105015105904807) (lf 139649520484396) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912455614661) (lf 1071972720931880998) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590605) (lf 9002749779680795328532) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822230218758660702340) (lf 3506557) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 133603213598867) (lf 1134993975837786142) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405532717199) (lf 6493884492663606050824) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389566549) (lf 936838887815741476) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 10000343173) (lf 141304358985919) (lf 8560145027595900534826) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 6715326490739862650896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1126004372998013082) (lf 7600977388355065577518) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056395) (lf 7010402336126691033100) (lf 2056395) (lf 2056395))) (node (node (lf 42334217674763) (lf 3260709) (lf 1062953972912341052) (lf 42334217674763)) (node (lf 97318390292645) (lf 9371720692151699734552) (lf 97318390292645) (lf 97318390292645)) (node (lf 9371810785588751483038) (lf 950349690858405902) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7047274535) (lf 8560226075896518934540) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361882121) (lf 3457359) (lf 44531361882121) (lf 44531361882121)) (node (lf 1450033) (lf 113261777895476) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443769540) (lf 950367285326413872) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 110621361574202983892762670) (lf 7674647256766074994708) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 6715326495144419672198) (lf 10940039198) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64324987297813) (lf 900825489194090526) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858284177) (lf 8559955857719852957704) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298262528114529304756) (lf 8781713118765142343716) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 9597689991) (lf 8658083905) (lf 8707664940288851722288) (lf 9597689991)) (node (lf 57727649128487) (lf 7600833256674315042832) (lf 57727649128487) (lf 57727649128487)) (node (lf 11658900734477227950124) (lf 7084387493895012302902) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 843877) (lf 7010501415318493364236) (lf 843877) (lf 843877))) (node (node (lf 918813498284261508) (lf 3359023) (lf 1099008059235991612) (lf 918813498284261508)) (node (lf 1433647) (lf 98966650126366) (lf 1433647) (lf 1433647)) (node (lf 17248559281) (lf 950357387842568212) (lf 17248559281) (lf 17248559281)) (node (lf 128108541542600) (lf 8781388847497343172622) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114910844559501) (lf 3309923) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416572945) (lf 116560715481146) (lf 35737416572945) (lf 35737416572945)) (node (lf 59928820162573) (lf 116012436029500) (lf 59928820162573) (lf 59928820162573)) (node (lf 8657952873) (lf 747687702123823140) (lf 8657952873) (lf 8657952873))) (node (node (lf 12550660251) (lf 1638467) (lf 12550660251) (lf 12550660251)) (node (lf 65425170161703) (lf 1144009971319816232) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135043605) (lf 7010510420318724866056) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693418338862825560) (lf 8560090982201348735014) (lf 1693418338862825560) (lf 1693418338862825560))))) (node (node (node (node (lf 77978150488493595035746308) (lf 68727732084797) (lf 9445795906519405789222) (lf 77978150488493595035746308)) (node (lf 352291) (lf 954870336271843392) (lf 352291) (lf 352291)) (node (lf 12953510041) (lf 139651399532584) (lf 12953510041) (lf 12953510041)) (node (lf 2023641) (lf 7674647250169005228040) (lf 2023641) (lf 2023641))) (node (node (lf 110510650499207) (lf 3350935) (lf 8781587024572645507120) (lf 110510650499207)) (node (lf 102816082649227) (lf 918844284810657808) (lf 102816082649227) (lf 102816082649227)) (node (lf 69823216672815) (lf 950352988990685192) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925315) (lf 9002776796880513089548) (lf 1925315) (lf 1925315))) (node (node (lf 96217938927759) (lf 3440955) (lf 8781713142954398154832) (lf 96217938927759)) (node (lf 91277957943850287122169870) (lf 16912449576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8412634141899923931268) (lf 1071972720797663268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224444023324234301610) (lf 1098956382189092878) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840614172431630340) (lf 3424633) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92484965266054652776169490) (lf 139651802185806) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1062962225558880396) (lf 1071972723750453328) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577380158383141290032) (lf 8560081973902582349860) (lf 13577380158383141290032) (lf 13577380158383141290032)))) (node (node (node (lf 1089541) (lf 140754468946164) (lf 8707664936990316838954) (lf 1089541)) (node (lf 125906229502117) (lf 102264245534736) (lf 125906229502117) (lf 125906229502117)) (node (lf 67624193450027) (lf 7822230230848925761582) (lf 67624193450027) (lf 67624193450027)) (node (lf 1777865) (lf 9445669789237164769288) (lf 1777865) (lf 1777865))) (node (node (lf 9597722763) (lf 3293455) (lf 1044932977064640562) (lf 9597722763)) (node (lf 59927477723179) (lf 112160387203096) (lf 59927477723179) (lf 59927477723179)) (node (lf 105015911309487) (lf 950350790235832332) (lf 105015911309487) (lf 105015911309487)) (node (lf 16443580645) (lf 1044912086343712780) (lf 16443580645) (lf 16443580645))) (node (node (lf 9346855575561) (lf 3178821) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458746027) (lf 105564793733166) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912455614601) (lf 950357389318963242) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413930598604) (lf 6567806583544469602324) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080579607) (lf 3408255) (lf 2080579607) (lf 2080579607)) (node (lf 8929061900174174208146) (lf 9371720695450234617886) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071971074416656526) (lf 7674476113383164837896) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 112434676543674628493180980) (lf 1098968476816998436) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 11074117765) (lf 140204578824383) (lf 9445615764733333897258) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 7600770206279531741200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738222026797) (lf 9372080992216517935150) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241820749) (lf 6272559594774731063308) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000834017446539126980612) (lf 3211559) (lf 1044942872669356092) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 9297969744653746339864) (lf 130303739125925) (lf 130303739125925)) (node (lf 4362592317) (lf 116008006680590) (lf 4362592317) (lf 4362592317)) (node (lf 16577798375) (lf 9445777877827245113356) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288473609) (lf 3424597) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622121) (lf 102266795671606) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262142083443769480) (lf 1153037514895786032) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203773452463) (lf 936830091722719252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84122774184073) (lf 11544059948) (lf 84122774184073) (lf 84122774184073)) (node (lf 16443154611) (lf 9298077834343338311710) (lf 16443154611) (lf 16443154611)) (node (lf 14027432081) (lf 6567779555349635563528) (lf 14027432081) (lf 14027432081)) (node (lf 974903) (lf 6494019617145101828134) (lf 974903) (lf 974903)))) (node (node (node (lf 10134610055) (lf 1056833) (lf 1044931877553012784) (lf 10134610055)) (node (lf 57727112224777) (lf 6862972500923845558288) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356244527) (lf 9371864823832450269238) (lf 35738356244527) (lf 35738356244527)) (node (lf 876647) (lf 8707601870102859120652) (lf 876647) (lf 876647))) (node (node (lf 918828891648401540) (lf 3211569) (lf 1153055653616320572) (lf 918828891648401540)) (node (lf 61026184060971) (lf 13423067166) (lf 61026184060971) (lf 61026184060971)) (node (lf 1614019) (lf 950373880517230612) (lf 1614019) (lf 1614019)) (node (lf 15638249672) (lf 765690006005432334) (lf 15638249672) (lf 15638249672))) (node (node (lf 7674638247921714299016) (lf 3309933) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 91880723694654925561987088) (lf 112163071557696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100344827885064449117683724) (lf 130856044576828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8657952817) (lf 8781397866791225835556) (lf 8657952817) (lf 8657952817))) (node (node (lf 1302559) (lf 13825761358) (lf 1302559) (lf 1302559)) (node (lf 11437512780695877238806) (lf 954862082686615592) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 134704738771093) (lf 8781397851398063046664) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523849851) (lf 1062940778772791334) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1335429) (lf 68727329366077) (lf 792726996932493354) (lf 1335429)) (node (lf 1400995) (lf 1144052856904466556) (lf 1400995) (lf 1400995)) (node (lf 105565331554456) (lf 1144052852273938472) (lf 105565331554456) (lf 105565331554456)) (node (lf 1728663) (lf 1044909887320457224) (lf 1728663) (lf 1728663))) (node (node (lf 110511187370117) (lf 3227913) (lf 8781695110963702595632) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 7600977371862391160848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 96114251527134608856891438) (lf 950363984107126792) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 8929278100447367282850) (lf 7231916387398939181068) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124955787) (lf 3277117) (lf 8781713156148537688168) (lf 113810124955787)) (node (lf 97318524510351) (lf 100067101294636) (lf 97318524510351) (lf 97318524510351)) (node (lf 12027736546106338197510) (lf 950356289538883622) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389501005) (lf 9003083042754686468110) (lf 8389501005) (lf 8389501005))) (node (node (lf 117108257235091) (lf 3539321) (lf 117108257235091) (lf 117108257235091)) (node (lf 102816619602099) (lf 783713199668396062) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465414) (lf 1071986467847127148) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846332147) (lf 9445525689442251440164) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 4630585349) (lf 2089087) (lf 882798990016872490) (lf 4630585349)) (node (lf 1026919682631049378) (lf 113259361976336) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 105015911276699) (lf 9371765740242601426990) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007709) (lf 9445777875628221857800) (lf 1007709) (lf 1007709))) (node (node (lf 10403045515) (lf 3293461) (lf 8707718984583891894322) (lf 10403045515)) (node (lf 59926672416805) (lf 139648178307096) (lf 59926672416805) (lf 59926672416805)) (node (lf 140200551866543) (lf 116007872462860) (lf 140200551866543) (lf 140200551866543)) (node (lf 15906676933) (lf 1152998479011217420) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140973577) (lf 3293509) (lf 1140973577) (lf 1140973577)) (node (lf 131403384938639) (lf 116559910174766) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 950373881993625642) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413527748780) (lf 9002776801278559600660) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10671562903) (lf 3539327) (lf 10671562903) (lf 10671562903)) (node (lf 33538661834773) (lf 900815593589293086) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465229) (lf 9445363544462503018504) (lf 5436465229) (lf 5436465229)) (node (lf 139104664461525) (lf 7674728330355460833316) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221798021) (lf 1153061708850118846) (lf 9445777894319919530026) (lf 13221798021)) (node (lf 1035927981531652258) (lf 864770297587630096) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 68723570860077) (lf 918844287226576948) (lf 68723570860077) (lf 68723570860077)) (node (lf 1040479) (lf 8559955859918876213260) (lf 1040479) (lf 1040479))) (node (node (lf 95117487743115) (lf 3326247) (lf 1062963868517138492) (lf 95117487743115)) (node (lf 130304007577741) (lf 954873082366558232) (lf 130304007577741) (lf 130304007577741)) (node (lf 4362575921) (lf 1062965520066510862) (lf 4362575921) (lf 4362575921)) (node (lf 16040911015) (lf 9445831921022773657612) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 3359067) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362477615) (lf 113261912113206) (lf 4362477615) (lf 4362477615)) (node (lf 15772262603) (lf 950373882530496562) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 8781695095570539806740) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14563877013) (lf 12215148598) (lf 14563877013) (lf 14563877013)) (node (lf 12148056213) (lf 810743593928343592) (lf 12148056213) (lf 12148056213)) (node (lf 696403) (lf 8560027915313891016712) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 8560054953404329705510) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13356032135) (lf 17249050817) (lf 1153018270220517424) (lf 13356032135)) (node (lf 1400875) (lf 9371729694952907980816) (lf 1400875) (lf 1400875)) (node (lf 35738356211743) (lf 9371864826031473524794) (lf 35738356211743) (lf 35738356211743)) (node (lf 942147) (lf 6494001588452941152268) (lf 942147) (lf 942147))) (node (node (lf 43433863553039) (lf 3195187) (lf 9003056047545201262654) (lf 43433863553039)) (node (lf 34637904994319) (lf 138549069316126) (lf 34637904994319) (lf 34637904994319)) (node (lf 55531042086981) (lf 1098994317488193556) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315742763) (lf 792711603769704462) (lf 7315742763) (lf 7315742763))) (node (node (lf 1204243) (lf 3375473) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 139650862661696) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323595) (lf 1044951124778221630) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315726385) (lf 765702100633337892) (lf 7315726385) (lf 7315726385))) (node (node (lf 87421510402190) (lf 16912769148) (lf 87421510402190) (lf 87421510402190)) (node (lf 12282388631) (lf 864793387331960872) (lf 12282388631) (lf 12282388631)) (node (lf 1098997070630109332) (lf 8560054936911655288840) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523833403) (lf 8781505954281794551846) (lf 8523833403) (lf 8523833403)))))) (node (node (node (node (node (lf 90117) (lf 17114816755) (lf 8781587019075087368230) (lf 90117)) (node (lf 2080579601) (lf 95662008287272) (lf 2080579601) (lf 2080579601)) (node (lf 12282290327) (lf 954868679756480552) (lf 12282290327) (lf 12282290327)) (node (lf 729111) (lf 792708305234821128) (lf 729111) (lf 729111))) (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 9002866888664269963312) (lf 79790579942186610048679940)) (node (lf 90068884532266470469812234) (lf 9371765723749927010320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 34638576148527) (lf 1144026468960944204) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876163) (lf 765688906493804556) (lf 1876163) (lf 1876163))) (node (node (lf 81605370723245044590043146) (lf 3359031) (lf 9003056050843736145988) (lf 81605370723245044590043146)) (node (lf 61026049810471) (lf 12214255656) (lf 61026049810471) (lf 61026049810471)) (node (lf 125908377215173) (lf 950357388916310052) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726091) (lf 8707655914397899292686) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013756563) (lf 3506545) (lf 12013756563) (lf 12013756563)) (node (lf 105564995960976) (lf 17047289982) (lf 105564995960976) (lf 105564995960976)) (node (lf 130306155323589) (lf 950373883738456132) (lf 130306155323589) (lf 130306155323589)) (node (lf 8657903665) (lf 8781415881189735350308) (lf 8657903665) (lf 8657903665)))) (node (node (node (lf 1597575) (lf 114852675792889672121417788) (lf 8707655929791062081578) (lf 1597575)) (node (lf 55528088969221) (lf 9371630615761105649680) (lf 55528088969221) (lf 55528088969221)) (node (lf 34638710399027) (lf 9297969755648862617644) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777753) (lf 7674701293364533772296) (lf 1777753) (lf 1777753))) (node (node (lf 900803497552822404) (lf 3244301) (lf 9445795912016963928112) (lf 900803497552822404)) (node (lf 33538393350187) (lf 94568200896536) (lf 33538393350187) (lf 33538393350187)) (node (lf 140200686117051) (lf 1044951121154342920) (lf 140200686117051) (lf 140200686117051)) (node (lf 7852630117) (lf 9002803818478277361676) (lf 7852630117) (lf 7852630117))) (node (node (lf 6420178585566483398790) (lf 3350935) (lf 9445831971600308535400) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 113261241024556) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893165191) (lf 950373881725190182) (lf 13893165191) (lf 13893165191)) (node (lf 139104127639757) (lf 738671706776043540) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 810731505810817156) (lf 3416479) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 133602810945683) (lf 109961766305822) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912858267791) (lf 5239505895649074839560) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 9445534696641506197540) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630683653) (lf 115457138711701987074490430) (lf 1098971775351881770) (lf 4630683653)) (node (lf 30239724216359) (lf 6346391609265000529936) (lf 30239724216359) (lf 30239724216359)) (node (lf 855786745484361882) (lf 9371810776238875213870) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728715) (lf 6272532573176966791180) (lf 1728715) (lf 1728715))) (node (node (lf 7453250302387237781643) (lf 3178789) (lf 9445831941913494585394) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 109961363652632) (lf 59927477723173) (lf 59927477723173)) (node (lf 140200551768223) (lf 1071972719187050508) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074085041038983332) (lf 8560172032700990390284) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 44533509398543) (lf 3490125) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781505959783715651726) (lf 105565196386356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311039013001) (lf 1153037514493132842) (lf 119311039013001) (lf 119311039013001)) (node (lf 8523735087) (lf 8707655917696434176020) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671546503) (lf 89619861667856) (lf 10671546503) (lf 10671546503)) (node (lf 33538661720085) (lf 9371765731446508404766) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448525) (lf 6272559592575707807752) (lf 14027448525) (lf 14027448525)) (node (lf 1135041812513980596) (lf 8781695104366632828964) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2617368583) (lf 70927023841345) (lf 9445831937515448074282) (lf 2617368583)) (node (lf 22542605918217) (lf 6420241635954756255760) (lf 22542605918217) (lf 22542605918217)) (node (lf 11658630518499585720364) (lf 9298113875234985246772) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 2097368) (lf 6493992581253686394892) (lf 2097368) (lf 2097368))) (node (node (lf 112711552868493) (lf 3260715) (lf 1099005860212703292) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 10603528222) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12953575601) (lf 950350790772703252) (lf 12953575601) (lf 12953575601)) (node (lf 860263) (lf 738668408241160206) (lf 860263) (lf 860263))) (node (node (lf 114910844559503) (lf 3162467) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737416605713) (lf 13423296570) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928551710789) (lf 1153037515030003762) (lf 59928551710789) (lf 59928551710789)) (node (lf 8657952877) (lf 9445831925420820168724) (lf 8657952877) (lf 8657952877))) (node (node (lf 3959644179) (lf 13087801408) (lf 3959644179) (lf 3959644179)) (node (lf 1499191) (lf 918829986595848232) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 6494001586253917896712) (lf 1744981) (lf 1744981)) (node (lf 13872528069060857757784) (lf 8560081975002093977638) (lf 13872528069060857757784) (lf 13872528069060857757784))))) (node (node (node (node (lf 155655) (lf 16846250171) (lf 9003056034351061729318) (lf 155655)) (node (lf 158333969563664) (lf 1144021519413788718) (lf 158333969563664) (lf 158333969563664)) (node (lf 9076653868811560468630) (lf 113263120072744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 8707655911099364409352) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 9740061028098951421958) (lf 3285391) (lf 9002893910262034235440) (lf 9740061028098951421958)) (node (lf 129204361732267) (lf 9371783738148436525072) (lf 129204361732267) (lf 129204361732267)) (node (lf 69823216705583) (lf 950340894362599432) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892547) (lf 8560054939110678544396) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365063) (lf 3522871) (lf 8781695128555888640080) (lf 87420906365063)) (node (lf 34637770711055) (lf 13690830888) (lf 34637770711055) (lf 34637770711055)) (node (lf 125908377182341) (lf 950373881590972452) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943787) (lf 1044913185855340558) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 63225610018867) (lf 139651667968076) (lf 63225610018867) (lf 63225610018867)) (node (lf 1062963875027697860) (lf 1098994320709419076) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13577380159482921549872) (lf 7010555471708161441828) (lf 13577380159482921549872) (lf 13577380159482921549872)))) (node (node (node (lf 1335443) (lf 139105067245805) (lf 801734196187250730) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 95667175669776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 67624059232299) (lf 7822338316140471222316) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777877) (lf 8707800026287440527368) (lf 1777877) (lf 1777877))) (node (node (lf 1006739467) (lf 3162383) (lf 855781789896507442) (lf 1006739467)) (node (lf 24741897609229) (lf 102264782405656) (lf 24741897609229) (lf 24741897609229)) (node (lf 106115691307167) (lf 1153037512211431432) (lf 106115691307167) (lf 106115691307167)) (node (lf 7852564517) (lf 855760899175579660) (lf 7852564517) (lf 7852564517))) (node (node (lf 7600842271574581174406) (lf 3473729) (lf 9445831974898843418734) (lf 7600842271574581174406)) (node (lf 96218744414351) (lf 98967723868206) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147973) (lf 1098994318696153126) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 747678906030800916) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087049461892) (lf 3539325) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 6863008549520194945170) (lf 1144001175226744862) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405532684431) (lf 630578718649188360) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566517) (lf 1044925280483246116) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 11074084997) (lf 141304358953199) (lf 8707718980185845383210) (lf 11074084997)) (node (lf 88859811120685952419553314) (lf 6862900443329807499280) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1126002723126591642) (lf 9371864819434403758126) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1663131) (lf 8559928838321111941132) (lf 1663131) (lf 1663131))) (node (node (lf 42334217707533) (lf 3309861) (lf 1071961172301299772) (lf 42334217707533)) (node (lf 97318390292621) (lf 900815593186639896) (lf 97318390292621) (lf 97318390292621)) (node (lf 9371806279240076607646) (lf 950350790370050062) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7449927719) (lf 8707908114877520871436) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288473613) (lf 3490127) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 116560312827956) (lf 35737416622125) (lf 35737416622125)) (node (lf 7969930299079227113608) (lf 1044951123838697520) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203773485263) (lf 9002812830075578630164) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1253401) (lf 13087522846) (lf 1253401) (lf 1253401)) (node (lf 11363716799950764785700) (lf 7600923336363444011038) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14027448465) (lf 6125057697579801018376) (lf 14027448465) (lf 14027448465)) (node (lf 1135041811574325428) (lf 9003074047650059616292) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 10134560903) (lf 1056893) (lf 855780690384879664) (lf 10134560903)) (node (lf 57727112241161) (lf 9371720687753653223440) (lf 57727112241161) (lf 57727112241161)) (node (lf 11658900736126696718380) (lf 9371783759039157452854) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 876645) (lf 7231862344203410636812) (lf 876645) (lf 876645))) (node (node (lf 7527046280383705464964) (lf 3457327) (lf 1153051255569743932) (lf 7527046280383705464964)) (node (lf 26941189349415) (lf 100066161770526) (lf 26941189349415) (lf 26941189349415)) (node (lf 140750441922736) (lf 116008409333780) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638249700) (lf 6494001589552452780046) (lf 15638249700) (lf 15638249700))) (node (node (lf 114910844559497) (lf 3342691) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362477609) (lf 138550948364346) (lf 4362477609) (lf 4362477609)) (node (lf 51132458639373) (lf 127550328823868) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449944145) (lf 7010510435711887654948) (lf 7449944145) (lf 7449944145))) (node (node (lf 12550627475) (lf 1638595) (lf 12550627475) (lf 12550627475)) (node (lf 11437260579116744491030) (lf 837768490630152232) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632900) (lf 7674593206973476683784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693423836555182168) (lf 855775192826740774) (lf 1693423836555182168) (lf 1693423836555182168))))) (node (node (node (node (lf 1106053) (lf 70926889558125) (lf 9003083055948826001446) (lf 1106053)) (node (lf 417827) (lf 1135014321366990912) (lf 417827) (lf 417827)) (node (lf 12953493657) (lf 954875276826345512) (lf 12953493657) (lf 12953493657)) (node (lf 1777815) (lf 8560090965708674318344) (lf 1777815) (lf 1777815))) (node (node (lf 110511187370119) (lf 3514795) (lf 9002947953457562779696) (lf 110511187370119)) (node (lf 129205167055019) (lf 927851484065415184) (lf 129205167055019) (lf 129205167055019)) (node (lf 69823216672799) (lf 950356287525617672) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925283) (lf 9445498654650347634700) (lf 1925283) (lf 1925283))) (node (node (lf 113810124972175) (lf 3178813) (lf 9003074071839315427408) (lf 113810124972175)) (node (lf 91277957943850287122137102) (lf 17046683688) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8412670170696942895236) (lf 1098994318561935396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 9002866869972572291086) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645083369476) (lf 3449251) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 92487031319406406334308386) (lf 138552693194836) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1062963875027648652) (lf 1062977069569114216) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1990771) (lf 8707655926492527198244) (lf 1990771) (lf 1990771)))) (node (node (node (lf 872488965) (lf 140754468946156) (lf 9002812842170206535722) (lf 872488965)) (node (lf 125905692565637) (lf 105562780467216) (lf 125905692565637) (lf 125905692565637)) (node (lf 94905178124558541550665754) (lf 9297969756748374245422) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777817) (lf 8707908112678497615880) (lf 1777817) (lf 1777817))) (node (node (lf 10403029131) (lf 3178773) (lf 1062947375842558002) (lf 10403029131)) (node (lf 59926403964941) (lf 113259898847256) (lf 59926403964941) (lf 59926403964941)) (node (lf 105015911309471) (lf 950352989259120652) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638241477) (lf 1062926485121630220) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140973581) (lf 3195205) (lf 1140973581) (lf 1140973581)) (node (lf 131403384971407) (lf 13423198254) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147913) (lf 116009885728810) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598572) (lf 765693304540315668) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3691192343) (lf 3441023) (lf 3691192343) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 6641611579735509680158) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071971074416623758) (lf 8559919828922833928200) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104664576213) (lf 1153011673150750756) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221601413) (lf 1153061709118619886) (lf 8707800044979138199594) (lf 13221601413)) (node (lf 127005875364007) (lf 9371657637358869921808) (lf 127005875364007) (lf 127005875364007)) (node (lf 68723839311931) (lf 9297978767246163886132) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369941) (lf 6493920523659648335884) (lf 8389369941) (lf 8389369941))) (node (node (lf 9887797121270329483274) (lf 3227943) (lf 1062957271447273532) (lf 9887797121270329483274)) (node (lf 130303739125901) (lf 7527091320773662916632) (lf 130303739125901) (lf 130303739125901)) (node (lf 70922862583869) (lf 950363984509779982) (lf 70922862583869) (lf 70922862583869)) (node (lf 15638257863) (lf 8781713105571002810380) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435957257) (lf 3490133) (lf 5435957257) (lf 5435957257)) (node (lf 26941189333009) (lf 105565330604086) (lf 26941189333009) (lf 26941189333009)) (node (lf 8560262142083443753096) (lf 116010422599730) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407143362735) (lf 1044916484390223892) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10268893333) (lf 11677491246) (lf 10268893333) (lf 10268893333)) (node (lf 99517816152213) (lf 9371864810638310735902) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027399313) (lf 738665109706276872) (lf 14027399313) (lf 14027399313)) (node (lf 8523800631) (lf 6567806593440074252326) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11208351879) (lf 17249067261) (lf 1062946276330930224) (lf 11208351879)) (node (lf 57727649128457) (lf 900815592649768976) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356244511) (lf 7600923351756606799930) (lf 35738356244511) (lf 35738356244511)) (node (lf 942183) (lf 8781388846397831544844) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 3244337) (lf 8560226103384309628990) (lf 1171471)) (node (lf 34637904994343) (lf 112160789856286) (lf 34637904994343) (lf 34637904994343)) (node (lf 1630403) (lf 1044951121959649300) (lf 1630403) (lf 1630403)) (node (lf 15638233288) (lf 8707628892800135020558) (lf 15638233288) (lf 15638233288))) (node (node (lf 936845489248256140) (lf 3342701) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751783085) (lf 113262583201856) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947084) (lf 134154579509308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449747505) (lf 9445480653445977653284) (lf 7449747505) (lf 7449747505))) (node (node (lf 4228112399) (lf 13826023502) (lf 4228112399) (lf 4228112399)) (node (lf 11437512784544503480342) (lf 1144013269854748712) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134704470204565) (lf 6494019600652427411464) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615731) (lf 1098969576328626214) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 1597573) (lf 68727329235005) (lf 7010555475006696325162) (lf 1597573)) (node (lf 1466531) (lf 83572547584016) (lf 1466531) (lf 1466531)) (node (lf 12215287960) (lf 6641611587432091074604) (lf 12215287960) (lf 12215287960)) (node (lf 2023623) (lf 1062924286098374664) (lf 2023623) (lf 2023623))) (node (node (lf 110511187435657) (lf 3293449) (lf 9003056039848619868208) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 9298077826646756917264) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 96114251527134608856825886) (lf 950367282642059272) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1876069) (lf 7674638245168773726220) (lf 1876069) (lf 1876069))) (node (node (lf 113811198697611) (lf 3309885) (lf 9003074085033454960744) (lf 113811198697611)) (node (lf 131403519221931) (lf 102266124582956) (lf 131403519221931) (lf 131403519221931)) (node (lf 13893181639) (lf 950357389050527782) (lf 13893181639) (lf 13893181639)) (node (lf 8389500973) (lf 9445831922122285285390) (lf 8389500973) (lf 8389500973))) (node (node (lf 99516071190661) (lf 3187075) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617462112403) (lf 810734797835272222) (lf 100617462112403) (lf 100617462112403)) (node (lf 100948774286038799349235726) (lf 1099008065611399276) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662515) (lf 801730897652367396) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409392645) (lf 70927023726655) (lf 936842186350624810) (lf 1409392645)) (node (lf 1026915284114751620) (lf 116557896908816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 105015911211163) (lf 9297996778346138517550) (lf 105015911211163) (lf 105015911211163)) (node (lf 761883) (lf 9003074032256896827400) (lf 761883) (lf 761883))) (node (node (lf 11476787339) (lf 3490073) (lf 9445588747533616136242) (lf 11476787339)) (node (lf 33538393350157) (lf 7084261376612771282968) (lf 33538393350157) (lf 33538393350157)) (node (lf 140200551866527) (lf 950363984375562252) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906676901) (lf 7231979437793722482700) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854089) (lf 3342661) (lf 26939175854089) (lf 26939175854089)) (node (lf 131404458745999) (lf 138550143057966) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107668906181) (lf 1044951123436044330) (lf 128107668906181) (lf 128107668906181)) (node (lf 1957999) (lf 9445498659048394145812) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 9663963152) (lf 10268893319) (lf 10268893319)) (node (lf 64325524299827) (lf 7822230222052832739358) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535523155985) (lf 6493893499862860808200) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664461493) (lf 8560226089090658467876) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 7231862348606289805445) (lf 1148555360443678910) (lf 8781713122063677227050) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 109960826781712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 35738221977645) (lf 1135017069340753972) (lf 35738221977645) (lf 35738221977645)) (node (lf 778271) (lf 8707529812508821061644) (lf 778271) (lf 778271))) (node (node (lf 112709673787531) (lf 3457321) (lf 1071971067906097212) (lf 112709673787531)) (node (lf 130303739076749) (lf 1144024266716463128) (lf 130303739076749) (lf 130303739076749)) (node (lf 70922862567473) (lf 1071972719321268238) (lf 70922862567473) (lf 70922862567473)) (node (lf 16577781927) (lf 6493920524759159963662) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316511015053) (lf 3391835) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288719377) (lf 116560447045686) (lf 3288719377) (lf 3288719377)) (node (lf 13758980235) (lf 1044951123972915250) (lf 13758980235) (lf 13758980235)) (node (lf 1076488969238724782) (lf 9003056024455457079316) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14563877001) (lf 13087719478) (lf 14563877001) (lf 14563877001)) (node (lf 16443154597) (lf 819750793317302312) (lf 16443154597) (lf 16443154597)) (node (lf 1745107) (lf 8707601867903835865096) (lf 1745107) (lf 1745107)) (node (lf 17114783927) (lf 9002776811174164250662) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 7305658333200028598407) (lf 141304291885248) (lf 7674701315354766327856) (lf 7305658333200028598407)) (node (lf 32438747504683) (lf 6715425569931664982032) (lf 32438747504683) (lf 32438747504683)) (node (lf 69823350956087) (lf 1144024269400817728) (lf 69823350956087) (lf 69823350956087)) (node (lf 106994141370981130044981282) (lf 8560036924712169029644) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43433863667727) (lf 3227955) (lf 9003074061943710777406) (lf 43433863667727)) (node (lf 61027123601455) (lf 139648580960286) (lf 61027123601455) (lf 61027123601455)) (node (lf 11953940561512599404548) (lf 1153037513016737812) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960491) (lf 7010555459613533536270) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422724115) (lf 3408241) (lf 3422724115) (lf 3422724115)) (node (lf 864788446912544912) (lf 13691846732) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724082829) (lf 1062965523287736382) (lf 114912724082829) (lf 114912724082829)) (node (lf 8657936465) (lf 7010528450110397169700) (lf 8657936465) (lf 8657936465))) (node (node (lf 104464276209814) (lf 16912449603) (lf 104464276209814) (lf 104464276209814)) (node (lf 16577388723) (lf 109963645501480) (lf 16577388723) (lf 16577388723)) (node (lf 9002984002601856041108) (lf 8707628889501600137224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114833147) (lf 9002866883166711824422) (lf 17114833147) (lf 17114833147)))))) (node (node (node (node (node (lf 155653) (lf 17114816747) (lf 9002947947960004640806) (lf 155653)) (node (lf 4362330137) (lf 98959536488483) (lf 4362330137) (lf 4362330137)) (node (lf 16577388711) (lf 1135012667535654952) (lf 16577388711) (lf 16577388711)) (node (lf 680007) (lf 7010555456314998652936) (lf 680007) (lf 680007))) (node (node (lf 9739988966106397196292) (lf 3227907) (lf 7674728336952530599984) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 7084387473004291375120) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 34638576148511) (lf 14160748604) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876131) (lf 7010528436916257636364) (lf 1876131) (lf 1876131))) (node (node (lf 81605370723245044590043142) (lf 3408183) (lf 9445795923012080205892) (lf 81605370723245044590043142)) (node (lf 34637770743823) (lf 12482723880) (lf 34637770743823) (lf 34637770743823)) (node (lf 117111478853765) (lf 116009483075620) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726059) (lf 9002803819577788989454) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 113263388508236) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724033677) (lf 1044951125180874820) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047094321) (lf 9445498667844487168036) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 1204363) (lf 114852675792886373586534460) (lf 8781442906086034505770) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 86871082516496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638710399019) (lf 6863008545114027376684) (lf 34638710399019) (lf 34638710399019)) (node (lf 729173) (lf 8560145008904202862600) (lf 729173) (lf 729173))) (node (node (lf 900803498022609030) (lf 3260685) (lf 9003083061446384140336) (lf 900803498022609030)) (node (lf 26941055131661) (lf 95667712540696) (lf 26941055131661) (lf 26941055131661)) (node (lf 106115691372719) (lf 1062965519663857672) (lf 106115691372719) (lf 106115691372719)) (node (lf 7315693637) (lf 9445525676248111906828) (lf 7315693637) (lf 7315693637))) (node (node (lf 7600770206283894702214) (lf 3375425) (lf 9003083094431732973676) (lf 7600770206283894702214)) (node (lf 131404458762415) (lf 116559775957036) (lf 131404458762415) (lf 131404458762415)) (node (lf 15503777927) (lf 1044951123167608870) (lf 15503777927) (lf 15503777927)) (node (lf 139104127639725) (lf 7231862348601457147924) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954846693886673028) (lf 3441021) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816619585683) (lf 927828389891735582) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405666967695) (lf 6124949611188743929864) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389566579) (lf 855774093315112996) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4630814725) (lf 141304358985975) (lf 1153014971685634090) (lf 4630814725)) (node (lf 30239724199943) (lf 6420178585559972954128) (lf 30239724199943) (lf 30239724199943)) (node (lf 1126004372998078634) (lf 918844286823923758) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056403) (lf 6493893502061884063756) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 3195173) (lf 882809985133166652) (lf 1155085)) (node (lf 59926403915789) (lf 1134990677302902808) (lf 59926403915789) (lf 59926403915789)) (node (lf 9371810785588751548590) (lf 1098994316951322636) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1892455) (lf 8707745985290935238668) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 3359055) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715618958) (lf 13423247412) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035209) (lf 950357389721616432) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449731119) (lf 9002803822876323872788) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282224791) (lf 10939990040) (lf 12282224791) (lf 12282224791)) (node (lf 64325524299813) (lf 7084387480700872769566) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858316945) (lf 6493920521460625080328) (lf 114912858316945) (lf 114912858316945)) (node (lf 1135041812513849524) (lf 9003056033251550101540) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 2617434119) (lf 1056895) (lf 801737494722134064) (lf 2617434119)) (node (lf 57727112241189) (lf 6715389541134645952528) (lf 57727112241189) (lf 57727112241189)) (node (lf 95509714830349899919687724) (lf 9371900851529957670964) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 2097360) (lf 6567779557548658819084) (lf 2097360) (lf 2097360))) (node (node (lf 112711552835717) (lf 3309867) (lf 1153049056546455612) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 94568603549726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 17248559295) (lf 950352989795991572) (lf 17248559295) (lf 17248559295)) (node (lf 860261) (lf 8560027918612425900046) (lf 860261) (lf 860261))) (node (node (lf 97316510998665) (lf 3228003) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362477613) (lf 112162668904506) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162629) (lf 116011227922492) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976913) (lf 6272640672762163413028) (lf 7449976913) (lf 7449976913))) (node (node (lf 10671579283) (lf 1638435) (lf 10671579283) (lf 10671579283)) (node (lf 34638307680295) (lf 954858784151683112) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327403610181) (lf 6567788562548890320904) (lf 64327403610181) (lf 64327403610181)) (node (lf 1693423836555280488) (lf 9002803832771928522790) (lf 1693423836555280488) (lf 1693423836555280488))))) (node (node (node (node (lf 155659) (lf 9372081034555501134010) (lf 9445777892120896274470) (lf 155659)) (node (lf 303139) (lf 918841538447507508) (lf 303139) (lf 303139)) (node (lf 12953510069) (lf 116561655005224) (lf 12953510069) (lf 12953510069)) (node (lf 1777875) (lf 8781442887394336833544) (lf 1777875) (lf 1777875))) (node (node (lf 9740061028098951421956) (lf 3293443) (lf 8560226095687728234544) (lf 9740061028098951421956)) (node (lf 102815948431499) (lf 9298023783451228373008) (lf 102815948431499) (lf 102815948431499)) (node (lf 69823216705567) (lf 950349690455752712) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892515) (lf 8707628891700623392780) (lf 1892515) (lf 1892515))) (node (node (lf 96216999387271) (lf 3359035) (lf 9003056057440805912656) (lf 96216999387271)) (node (lf 61027123585063) (lf 13825065000) (lf 61027123585063) (lf 61027123585063)) (node (lf 8412670172896167502018) (lf 1044951123033391140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16846250155) (lf 1062927584633257998) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182836929063844724740) (lf 3375481) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 32439150206995) (lf 116562057658446) (lf 32439150206995) (lf 32439150206995)) (node (lf 936861435992506508) (lf 1044951125986181200) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577380159482921353264) (lf 7231916400593078714404) (lf 13577380159482921353264) (lf 13577380159482921353264)))) (node (node (node (lf 1597587) (lf 141304224719085) (lf 7231925411090868355114) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 98965710602256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638576115755) (lf 9371864818334892130348) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 8781587002582412951560) (lf 14564368585) (lf 14564368585))) (node (node (lf 2885787659) (lf 3211535) (lf 882803388063383602) (lf 2885787659)) (node (lf 59926403964965) (lf 105563317338136) (lf 59926403964965) (lf 59926403964965)) (node (lf 140200686117039) (lf 950340894631034892) (lf 140200686117039) (lf 140200686117039)) (node (lf 6778560549) (lf 882782497342455820) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600842271574514024582) (lf 3522881) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384971431) (lf 100067235512366) (lf 131403384971431) (lf 131403384971431)) (node (lf 110514274869385) (lf 1153037514224697382) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497500845) (lf 8560036929110215540756) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087250813060) (lf 3359103) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8929061901273753084066) (lf 6420241643651337650206) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1071971074416656582) (lf 7010393326728413020168) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852433461) (lf 1062939679261163556) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221568645) (lf 141304358953151) (lf 9002866885365735079978) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 7084261372214724771856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9224227823600260169882) (lf 9298113871936450363438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056347) (lf 8707502790911056789516) (lf 2056347) (lf 2056347))) (node (node (lf 9887652990688889487364) (lf 3326245) (lf 1098982770468175932) (lf 9887652990688889487364)) (node (lf 130304007577771) (lf 7527055291976643887128) (lf 130304007577771) (lf 130304007577771)) (node (lf 1581121) (lf 950352989393338382) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 8781695091172493295628) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435957261) (lf 3539279) (lf 5435957261) (lf 5435957261)) (node (lf 26941189365777) (lf 138550545711156) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560226109437932765320) (lf 1062965522348212272) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203773485231) (lf 855765297222090772) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1677893641) (lf 1335336) (lf 1677893641) (lf 1677893641)) (node (lf 12148170917) (lf 9371810767442782191646) (lf 12148170917) (lf 12148170917)) (node (lf 14027432137) (lf 6272631650169745866760) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 9445795905419894161444) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11208302727) (lf 8658067521) (lf 882802288551755824) (lf 11208302727)) (node (lf 26940786647049) (lf 6641611572038928285712) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564735) (lf 9371810780636921724982) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 7674584201973245181964) (lf 942181) (lf 942181))) (node (node (lf 918828891648401546) (lf 3522863) (lf 1099009158747635772) (lf 918828891648401546)) (node (lf 34637904994347) (lf 102265185058846) (lf 34637904994347) (lf 34637904994347)) (node (lf 565315) (lf 950363984912433172) (lf 565315) (lf 565315)) (node (lf 128108541542600) (lf 747675607495917582) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 792713258540826760) (lf 3178861) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288670225) (lf 139650460008506) (lf 3288670225) (lf 3288670225)) (node (lf 59928551661581) (lf 127557509644348) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944113) (lf 7674593222366639472676) (lf 7449944113) (lf 7449944113))) (node (node (lf 12550627467) (lf 13691543628) (lf 12550627467) (lf 12550627467)) (node (lf 11437512784544503578662) (lf 109963242799144) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632852) (lf 8560036922513145774088) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693423836420964440) (lf 882796790993616934) (lf 1693423836420964440) (lf 1693423836420964440))))) (node (node (node (node (lf 1138821) (lf 70926889558077) (lf 9445831935316424818726) (lf 1138821)) (node (lf 1351843) (lf 1144021520621748288) (lf 1351843) (lf 1351843)) (node (lf 105565331554456) (lf 1144026463994478632) (lf 105565331554456) (lf 105565331554456)) (node (lf 1728711) (lf 855758700152324104) (lf 1728711) (lf 1728711))) (node (node (lf 84122371432581) (lf 3178761) (lf 9445669811227397324848) (lf 84122371432581)) (node (lf 6862972516324592599178) (lf 954873081829687312) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 69823216607263) (lf 950357387037261832) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990851) (lf 792710504258076684) (lf 1990851) (lf 1990851))) (node (node (lf 113811198713999) (lf 3195197) (lf 9003083079038570184784) (lf 113811198713999)) (node (lf 97318524510375) (lf 95669054717996) (lf 97318524510375) (lf 97318524510375)) (node (lf 8412670172895966150788) (lf 1153037514090479652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742797) (lf 8707908115977032499214) (lf 7315742797) (lf 7315742797))) (node (node (lf 10182981059645284720644) (lf 3473785) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 92487031301390908245950482) (lf 139652204838996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1695823) (lf 1071984268823871592) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 8781442902787499622436) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1409359877) (lf 139105000128748) (lf 9445534699940041080874) (lf 1409359877)) (node (lf 125906229436549) (lf 13422952464) (lf 125906229436549) (lf 125906229436549)) (node (lf 94905178124558541550600218) (lf 6863008546213539004462) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564270233) (lf 8781695088973470040072) (lf 14564270233) (lf 14564270233))) (node (node (lf 11476770955) (lf 3227925) (lf 1098976173398392882) (lf 11476770955)) (node (lf 33538393350181) (lf 116558433779736) (lf 33538393350181) (lf 33538393350181)) (node (lf 140200551866551) (lf 950356287794053132) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638241445) (lf 1071933684510588940) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175854093) (lf 3227973) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015105872015) (lf 112161863598126) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311039013061) (lf 950363986388828202) (lf 119311039013061) (lf 119311039013061)) (node (lf 1067481769849749676) (lf 7010528441314304147476) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3691241495) (lf 3473791) (lf 3691241495) (lf 3691241495)) (node (lf 1482805) (lf 6862972508620426952734) (lf 1482805) (lf 1482805)) (node (lf 1071970524325265550) (lf 8707493781512778776584) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104664576181) (lf 8560145024297365651492) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074183301) (lf 1153061709118619838) (lf 8707908131370195288106) (lf 11074183301)) (node (lf 127005338427527) (lf 783705503087001616) (lf 127005338427527) (lf 127005338427527)) (node (lf 33539064504365) (lf 7822284277342989189172) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389369933) (lf 666609714691473420) (lf 8389369933) (lf 8389369933))) (node (node (lf 9887797121270128132100) (lf 3260711) (lf 1098986069003108412) (lf 9887797121270128132100)) (node (lf 97318390243469) (lf 9297978751853001097240) (lf 97318390243469) (lf 97318390243469)) (node (lf 4362592305) (lf 950367283044712462) (lf 4362592305) (lf 4362592305)) (node (lf 15638257831) (lf 9003074034455920082956) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398537) (lf 3424599) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288719401) (lf 13423263798) (lf 3288719401) (lf 3288719401)) (node (lf 5302231115) (lf 950363986925699122) (lf 5302231115) (lf 5302231115)) (node (lf 140203773255855) (lf 1062930883168141332) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10268893321) (lf 12080930868) (lf 10268893321) (lf 10268893321)) (node (lf 134702322573477) (lf 9298113863140357341214) (lf 134702322573477) (lf 134702322573477)) (node (lf 941365585509941392) (lf 7010501413119470108680) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783987) (lf 765703200144965670) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13355835527) (lf 141304359002305) (lf 1071953475719888944) (lf 13355835527)) (node (lf 10920688686960707141640) (lf 7600842263873569800208) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 69823350956091) (lf 9371810782835944980538) (lf 69823350956091) (lf 69823350956091)) (node (lf 942187) (lf 9002749775282748817420) (lf 942187) (lf 942187))) (node (node (lf 25840603766799) (lf 3309873) (lf 9002947961154144174142) (lf 25840603766799)) (node (lf 26941189316623) (lf 113260301500446) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663171) (lf 1062965520469164052) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 8781415869095107444750) (lf 1925227) (lf 1925227))) (node (node (lf 936845489248256136) (lf 3285391) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318524526737) (lf 116561118134336) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344827939107644646129676) (lf 140751649374268) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8657936489) (lf 6494019616045590200356) (lf 8657936489) (lf 8657936489))) (node (node (lf 86441664369572064459407374) (lf 14228414548) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292339) (lf 837769590141796392) (lf 12819292339) (lf 12819292339)) (node (lf 1098997070630109380) (lf 765686707470549000) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8389615723) (lf 1153012772662378534) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1138823) (lf 114852675792889672658419804) (lf 7231916403891613597738) (lf 1138823)) (node (lf 1351717) (lf 6420151563962208682000) (lf 1351717) (lf 1351717)) (node (lf 12886392984) (lf 7527055302971760164908) (lf 12886392984) (lf 12886392984)) (node (lf 1630359) (lf 1071931485487333384) (lf 1630359) (lf 1630359))) (node (node (lf 684626317392527492) (lf 3326217) (lf 9445777897618454413360) (lf 684626317392527492)) (node (lf 8633913991695749628042) (lf 9372080975723843518480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 106115691405495) (lf 936823494854443016) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852597349) (lf 8560081960708442816524) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911367) (lf 3162431) (lf 9445795942803289505896) (lf 96217938911367)) (node (lf 105015240155303) (lf 105564659515436) (lf 105015240155303) (lf 105015240155303)) (node (lf 15503794375) (lf 116009617293350) (lf 15503794375) (lf 15503794375)) (node (lf 7315497005) (lf 6272631656766815633428) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235077) (lf 3219847) (lf 117108257235077) (lf 117108257235077)) (node (lf 133602945179827) (lf 819741997224230942) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929465358) (lf 1153051261139943532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 7674647265562168016932) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483134469) (lf 115457138711704186634747998) (lf 1044928579018129450) (lf 2483134469)) (node (lf 1026919682161262724) (lf 138548129792016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 138001528610987) (lf 900825490267832366) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007691) (lf 9445795890026731372552) (lf 1007691) (lf 1007691))) (node (node (lf 13624270987) (lf 3359007) (lf 8707908135768241799218) (lf 13624270987)) (node (lf 59927477755949) (lf 7822131139562495524888) (lf 59927477755949) (lf 59927477755949)) (node (lf 105015642808479) (lf 950367282910494732) (lf 105015642808479) (lf 105015642808479)) (node (lf 16443547845) (lf 8560145011103226118156) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 3211591) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010555477762724118670) (lf 139649654702126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119310502109321) (lf 1062965521945559082) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960495) (lf 792714902304587796) (lf 7449960495) (lf 7449960495))) (node (node (lf 12282175639) (lf 10939924496) (lf 12282175639) (lf 12282175639)) (node (lf 29140480991253) (lf 9297969747952281223198) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465169) (lf 639585917903945736) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 8707800041680603316260) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1105927) (lf 2105473) (lf 9003074050948594499626) (lf 1105927)) (node (lf 1035927981061849222) (lf 918813493921382416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 68723839311925) (lf 7600977391653600460852) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248755921) (lf 9002677717688710758412) (lf 17248755921) (lf 17248755921))) (node (node (lf 112711552835723) (lf 3162411) (lf 1098992666072973372) (lf 112711552835723)) (node (lf 792728653582860428) (lf 9298077831044803428376) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8657575997) (lf 1098994317085540366) (lf 8657575997) (lf 8657575997)) (node (lf 15503777959) (lf 6125057700878335901710) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 3490139) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416605737) (lf 138550679928886) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893197963) (lf 1062965522482430002) (lf 13893197963) (lf 13893197963)) (node (lf 1144045712696787118) (lf 9445777882225291624468) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 972861642219094152) (lf 12483584058) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16443154581) (lf 837765192095219752) (lf 16443154581) (lf 16443154581)) (node (lf 1728707) (lf 8781388844198808289288) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 792724797909237798) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1122313) (lf 3162371) (lf 8560145030894435418160) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 9297969740255699828752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 35738356146207) (lf 9371873836529263165504) (lf 35738356146207) (lf 35738356146207)) (node (lf 1892581) (lf 9445480640251838119948) (lf 1892581) (lf 1892581))) (node (node (lf 81604190059559036492267526) (lf 3277107) (lf 9003083069142965534782) (lf 81604190059559036492267526)) (node (lf 61026184060943) (lf 11543085096) (lf 61026184060943) (lf 61026184060943)) (node (lf 11953940565910645915652) (lf 950350791846445092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 7231916388498450808846) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403094675) (lf 3441009) (lf 10403094675) (lf 10403094675)) (node (lf 105564995961004) (lf 13826064462) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886871749) (lf 1071972722542493758) (lf 130305886871749) (lf 130305886871749)) (node (lf 8657936433) (lf 7674611236765148987428) (lf 8657936433) (lf 8657936433))) (node (node (lf 104464276209806) (lf 16913031292) (lf 104464276209806) (lf 104464276209806)) (node (lf 12819292327) (lf 954865381221548072) (lf 12819292327) (lf 12819292327)) (node (lf 1098995421161226388) (lf 9002776794681489833992) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980599027) (lf 9445588740936546369574) (lf 16980599027) (lf 16980599027)))))) (node (node (node (node (node (lf 548869) (lf 17114816699) (lf 8707908129171172032550) (lf 548869)) (node (lf 4362330129) (lf 13423370280) (lf 4362330129) (lf 4362330129)) (node (lf 105015642841255) (lf 1144019866924613672) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 7674638242969750470664) (lf 974919) (lf 974919))) (node (node (lf 9740061023700435124228) (lf 3252619) (lf 8560172052492199690288) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 900822189719633936) (lf 102816082665643) (lf 102816082665643)) (node (lf 69823216705591) (lf 950336496316022792) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925351) (lf 7231889365801174908940) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365067) (lf 3424567) (lf 9445804930211334963268) (lf 87420906365067)) (node (lf 61027123585067) (lf 12885426216) (lf 61027123585067) (lf 61027123585067)) (node (lf 125908377247941) (lf 950363985986175012) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846282987) (lf 9445525677347623534606) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 3277173) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 130306155323533) (lf 1062965523690389572) (lf 130306155323533) (lf 130306155323533)) (node (lf 8657707057) (lf 6567833613938326896676) (lf 8657707057) (lf 8657707057)))) (node (node (node (lf 1335435) (lf 141304224768245) (lf 9002803834970951778346) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 9664004112) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 33539064487979) (lf 7527109346167288709164) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 7674728314962298044424) (lf 5973385241) (lf 5973385241))) (node (node (lf 900803498022609028) (lf 3293453) (lf 9445804919216218685488) (lf 900803498022609028)) (node (lf 59926672416811) (lf 98966247473176) (lf 59926672416811) (lf 59926672416811)) (node (lf 106115691372703) (lf 1071972718918615048) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315693605) (lf 801717703512834060) (lf 7315693605) (lf 7315693605))) (node (node (lf 7600842263877932630150) (lf 3408193) (lf 9445804952201567518828) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 138550008840236) (lf 131403519221903) (lf 131403519221903)) (node (lf 8486430125394151096454) (lf 1062965521677123622) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307900154029) (lf 7674584206371291693076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087250813074) (lf 3473789) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 133603213631667) (lf 954849988058611742) (lf 133603213631667) (lf 133603213631667)) (node (lf 113813078204559) (lf 6272523563778688778248) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679253) (lf 882795691481989156) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 9463472261) (lf 141304358985967) (lf 7231979454286396899370) (lf 9463472261)) (node (lf 56628540203047) (lf 6641539514444890226704) (lf 56628540203047) (lf 56628540203047)) (node (lf 1126004372998078618) (lf 1144024268192858158) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728667) (lf 639588116927201292) (lf 1728667) (lf 1728667))) (node (node (lf 42332338626571) (lf 3227941) (lf 1044939574134423612) (lf 42332338626571)) (node (lf 59927477723149) (lf 1143997876691861528) (lf 59927477723149) (lf 59927477723149)) (node (lf 9371810785588751548574) (lf 950340894765252622) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7449944167) (lf 9445615748240659480588) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175837705) (lf 3408207) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 112162266251316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906121) (lf 116010288382000) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438094895) (lf 801722101559345172) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282159239) (lf 13087473688) (lf 12282159239) (lf 12282159239)) (node (lf 64325524299797) (lf 9371783745845017919518) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027448521) (lf 7674512142180183867400) (lf 14027448521) (lf 14027448521)) (node (lf 1103514964915290292) (lf 9445777891021384646692) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4765048839) (lf 8658083905) (lf 7674647272159237783600) (lf 4765048839)) (node (lf 26940786663433) (lf 7527046280379342618640) (lf 26940786663433) (lf 26940786663433)) (node (lf 11658900736126696767532) (lf 9372080995515052818484) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 17181638864) (lf 738667308729532428) (lf 17181638864) (lf 17181638864))) (node (node (lf 774698310208405636) (lf 3326251) (lf 1071986461069115452) (lf 774698310208405636)) (node (lf 1062946280693858444) (lf 95668115193886) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 141300197744817) (lf 950356288330924052) (lf 141300197744817) (lf 141300197744817)) (node (lf 860201) (lf 8707601871202370748430) (lf 860201) (lf 860201))) (node (node (lf 114908697043081) (lf 3260771) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288702993) (lf 113262180548666) (lf 3288702993) (lf 3288702993)) (node (lf 44535388872717) (lf 116011630624828) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976881) (lf 6494001601647080685604) (lf 7449976881) (lf 7449976881))) (node (node (lf 10671579275) (lf 1638563) (lf 10671579275) (lf 10671579275)) (node (lf 34638307581975) (lf 1135002771930857512) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327672045589) (lf 747672308961034248) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836555280472) (lf 9445525690541763067942) (lf 1693423836555280472) (lf 1693423836555280472))))) (node (node (node (node (lf 548883) (lf 2072701) (lf 9003074048749571244070) (lf 548883)) (node (lf 319523) (lf 109964049014848) (lf 319523) (lf 319523)) (node (lf 12282405017) (lf 138551887888424) (lf 12282405017) (lf 12282405017)) (node (lf 1777863) (lf 9002803816279254106120) (lf 1777863) (lf 1777863))) (node (node (lf 84122371432583) (lf 3318163) (lf 8707800048277673082928) (lf 84122371432583)) (node (lf 129205167038635) (lf 9371810759746200797200) (lf 129205167038635) (lf 129205167038635)) (node (lf 34638307647519) (lf 950350789967396872) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990891) (lf 8781415867995595816972) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431687) (lf 3391803) (lf 9445777915210640457808) (lf 113809185431687)) (node (lf 61026049777679) (lf 14227767336) (lf 61026049777679) (lf 61026049777679)) (node (lf 7822338331541218279556) (lf 1062965521542905892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772246187) (lf 1071934784022216718) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981044251920580612) (lf 3408249) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 63225878470707) (lf 138552290541646) (lf 63225878470707) (lf 63225878470707)) (node (lf 1062963875027697804) (lf 1062965524495695952) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577380159482652917808) (lf 7674638258362913259556) (lf 13577380159482652917808) (lf 13577380159482652917808)))) (node (node (node (lf 7158066364012550996100) (lf 1153060609606975724) (lf 8560090984400371990570) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 100065222246416) (lf 99517413499013) (lf 99517413499013)) (node (lf 34638576050203) (lf 7527082325669036064814) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368537) (lf 9002947931467330224136) (lf 14564368537) (lf 14564368537))) (node (node (lf 2885804043) (lf 3244303) (lf 936846584397135922) (lf 2885804043)) (node (lf 33538124898317) (lf 13423018008) (lf 33538124898317) (lf 33538124898317)) (node (lf 140200686117023) (lf 950349690724188172) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906709733) (lf 936825693676208140) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (node (lf 105015105904783) (lf 102266258800686) (lf 105015105904783) (lf 105015105904783)) (node (lf 128107132035271) (lf 950356289807319082) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127393965) (lf 6494019607249497178132) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 8929043885775664726162) (lf 7527046288075924013086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 936862535504150670) (lf 7231754255613330292744) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727329169461) (lf 1071946878650122276) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10000375941) (lf 141304358887615) (lf 9445588743135569625130) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 900806796556615696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738222026805) (lf 9371900848231422787630) (lf 35738222026805) (lf 35738222026805)) (node (lf 137453047988378) (lf 6051198665889813790732) (lf 137453047988378) (lf 137453047988378))) (node (node (lf 9887797105876965343236) (lf 3162407) (lf 1153025966801928252) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 9297942723055982067736) (lf 95119232770189) (lf 95119232770189)) (node (lf 35738356260913) (lf 950357387439915022) (lf 35738356260913) (lf 35738356260913)) (node (lf 16040927463) (lf 9003056020057410568204) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398541) (lf 3391829) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288719405) (lf 139650057355316) (lf 3288719405) (lf 3288719405)) (node (lf 8560262138234951729288) (lf 1098994319367241776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773452495) (lf 882786895388966932) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330573011789929414664) (lf 1597480) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12148170901) (lf 1144024267119116318) (lf 12148170901) (lf 12148170901)) (node (lf 114912724066449) (lf 6493992579054663139336) (lf 114912724066449) (lf 114912724066449)) (node (lf 1040503) (lf 9445831934216913190948) (lf 1040503) (lf 1040503)))) (node (node (node (lf 13355786375) (lf 8658067521) (lf 936845484885508144) (lf 13355786375)) (node (lf 57727649128485) (lf 6715398548333900709904) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356244535) (lf 9298077847537477845046) (lf 35738356244535) (lf 35738356244535)) (node (lf 827459) (lf 8560027917512914272268) (lf 827459) (lf 827459))) (node (node (lf 918828891447050372) (lf 3178801) (lf 1153052355081388092) (lf 918828891447050372)) (node (lf 26941189349391) (lf 105563719991326) (lf 26941189349391) (lf 26941189349391)) (node (lf 581699) (lf 950367283447365652) (lf 581699) (lf 581699)) (node (lf 128108541542600) (lf 6494019603950962294798) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 936828446616682632) (lf 3244397) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477585) (lf 13423345728) (lf 4362477585) (lf 4362477585)) (node (lf 100344827939109294114947140) (lf 129756532932668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8657952849) (lf 8560036937906308562980) (lf 8657952849) (lf 8657952849))) (node (node (lf 837756402512576650) (lf 13691805772) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11437512784544503578646) (lf 927840484519739432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307415701) (lf 8707610875103090622472) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056315) (lf 1044926379994873894) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204357) (lf 70926889492541) (lf 6567833617236861780010) (lf 1204357)) (node (lf 1368227) (lf 138551888470140) (lf 1368227) (lf 1368227)) (node (lf 12886393012) (lf 1144030862041055272) (lf 12886393012) (lf 12886393012)) (node (lf 2023635) (lf 936823494652952584) (lf 2023635) (lf 2023635))) (node (node (lf 110510650499205) (lf 3211529) (lf 8707908134668730171440) (lf 110510650499205)) (node (lf 8633913991695816810658) (lf 1144024266179592208) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 96111964126363120197550110) (lf 116007604027400) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1990819) (lf 7010555458514021908492) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 3244349) (lf 9445804936808404729936) (lf 96217938911371)) (node (lf 105015240155307) (lf 98967589650476) (lf 105015240155307) (lf 105015240155307)) (node (lf 1630279) (lf 950352991003951142) (lf 1630279) (lf 1630279)) (node (lf 8389501029) (lf 9003056021156922195982) (lf 8389501029) (lf 8389501029))) (node (node (lf 99516071190675) (lf 3506553) (lf 99516071190675) (lf 99516071190675)) (node (lf 92487031319405306755432466) (lf 139654889193596) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028331806735) (lf 1099005866588143720) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577896691) (lf 9002803831672416895012) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483101701) (lf 140754468897004) (lf 855777391849996330) (lf 2483101701)) (node (lf 810742502000967812) (lf 112159850332176) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 105015911276715) (lf 9297978763947629002798) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 9003056017858387312648) (lf 761931) (lf 761931))) (node (node (lf 13624254603) (lf 3277077) (lf 1153019369732145202) (lf 13624254603)) (node (lf 26941055082509) (lf 138548666662936) (lf 26941055082509) (lf 26941055082509)) (node (lf 105015911243935) (lf 950357387305697292) (lf 105015911243935) (lf 105015911243935)) (node (lf 16443613413) (lf 1098955282677465100) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898509) (lf 3260741) (lf 44531361898509) (lf 44531361898509)) (node (lf 131404458746023) (lf 113261375242286) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035269) (lf 950367284923760682) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930401964) (lf 8707628896098669903892) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10268893331) (lf 3506559) (lf 10268893331) (lf 10268893331)) (node (lf 33538661834789) (lf 7084333437505344225310) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 9002641686692668473352) (lf 1712209) (lf 1712209)) (node (lf 134706483601589) (lf 8707718976887310499876) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13221666949) (lf 1153061709118554302) (lf 9003056036550084984874) (lf 13221666949)) (node (lf 819750800901554310) (lf 810727101253877776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 68723570860085) (lf 9298023803242437673012) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 7231790286609372577804) (lf 778319) (lf 778319))) (node (node (lf 9887797121270329483268) (lf 3309863) (lf 1044949469739221052) (lf 9887797121270329483268)) (node (lf 130304007577765) (lf 900822190256504856) (lf 130304007577765) (lf 130304007577765)) (node (lf 8657575999) (lf 1044951121556996110) (lf 8657575999) (lf 8657575999)) (node (lf 16040911047) (lf 9445795892225754628108) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436219409) (lf 3490135) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622097) (lf 112162400469046) (lf 35737416622097) (lf 35737416622097)) (node (lf 13893214411) (lf 950367285460631602) (lf 13893214411) (lf 13893214411)) (node (lf 1144045712696983758) (lf 1098959680723976212) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268876937) (lf 13087703092) (lf 10268876937) (lf 10268876937)) (node (lf 134702322573461) (lf 9372080983420424912926) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 7674584199774221926408) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 7010528451209908797478) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208417415) (lf 17249067201) (lf 1098975073886765104) (lf 11208417415)) (node (lf 10920940892388331929608) (lf 7822203192758487072784) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 35738356211759) (lf 9298077849736501100602) (lf 35738356211759) (lf 35738356211759)) (node (lf 876611) (lf 9445471633052583362572) (lf 876611) (lf 876611))) (node (node (lf 43432789811215) (lf 3162419) (lf 8707908142365311565886) (lf 43432789811215)) (node (lf 61026184060967) (lf 116558836432926) (lf 61026184060967) (lf 61026184060967)) (node (lf 1613893) (lf 1071972719723921428) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 6567833601843698991118) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248239752) (lf 3342703) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751783057) (lf 138551351017536) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827939109294114897932) (lf 950373883335802942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315726417) (lf 6567806592340562624548) (lf 7315726417) (lf 7315726417))) (node (node (lf 105014032031887) (lf 14228676692) (lf 105014032031887) (lf 105014032031887)) (node (lf 12282388647) (lf 1144014369366392872) (lf 12282388647) (lf 12282388647)) (node (lf 972894631594852500) (lf 7674611221371986198536) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8389615675) (lf 8560145025396877279270) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1204359) (lf 114852675792889672658419772) (lf 7674638261661448142890) (lf 1204359)) (node (lf 29140078370853) (lf 6715299469142098378768) (lf 29140078370853) (lf 29140078370853)) (node (lf 12886376600) (lf 9371729710346070769708) (lf 12886376600) (lf 12886376600)) (node (lf 2023575) (lf 1098953083654209544) (lf 2023575) (lf 2023575))) (node (node (lf 7379382255801213173892) (lf 3178765) (lf 8781713125362212110384) (lf 7379382255801213173892)) (node (lf 1417261) (lf 86871619387416) (lf 1417261) (lf 1417261)) (node (lf 106115691405487) (lf 950373879711924232) (lf 106115691405487) (lf 106115691405487)) (node (lf 7047258181) (lf 8707655913298387664908) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124955783) (lf 3211583) (lf 9003083092232709718120) (lf 113810124955783)) (node (lf 97318524477583) (lf 13423181868) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490512007) (lf 950363986120392742) (lf 13490512007) (lf 13490512007)) (node (lf 68726792233005) (lf 6493992585651732906004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136316053) (lf 3375485) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816485367955) (lf 837756396002148382) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644900102929432590) (lf 1099009165123027054) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 8560090981101837107236) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630618117) (lf 115457138711704186634616894) (lf 1062942977796046890) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 139647641436176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 102816351084699) (lf 7527136368864564609070) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007643) (lf 9445831918823750402056) (lf 1007643) (lf 1007643))) (node (node (lf 11476885643) (lf 3490079) (lf 9003056040948131495986) (lf 11476885643)) (node (lf 59926672416781) (lf 9297870665461944008728) (lf 59926672416781) (lf 59926672416781)) (node (lf 140200551833775) (lf 1044951121422778380) (lf 140200551833775) (lf 140200551833775)) (node (lf 16443547813) (lf 8707718963693170966540) (lf 16443547813) (lf 16443547813))) (node (node (lf 3288473615) (lf 3375437) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 100067638165556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 1071972721200316458) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927727) (lf 7674638249566820237332) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671546515) (lf 9664225296) (lf 10671546515) (lf 10671546515)) (node (lf 64324987412517) (lf 6863008537417445982238) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448785) (lf 7010402333927667777544) (lf 5436448785) (lf 5436448785)) (node (lf 134705544077493) (lf 8781587017975575740452) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1006706695) (lf 8658083965) (lf 9445795908718429044778) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 1134986279256391696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 68723839311917) (lf 9298077846437966217268) (lf 68723839311917) (lf 68723839311917)) (node (lf 17181638864) (lf 9445399575458545303564) (lf 17181638864) (lf 17181638864))) (node (node (lf 95117487743109) (lf 3195179) (lf 1062977062656868412) (lf 95117487743109)) (node (lf 1062946280693907620) (lf 9298113859841822457880) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8657575985) (lf 1153037512614084622) (lf 8657575985) (lf 8657575985)) (node (lf 9076870068535266164902) (lf 6272631653468280750094) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316511015049) (lf 3318163) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941055115281) (lf 139650191573046) (lf 26941055115281) (lf 26941055115281)) (node (lf 8634004080183119200394) (lf 1071972721737187378) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144045712428351662) (lf 9445795896623801139220) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (node (lf 134702322458773) (lf 864786790262095912) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 9445471630853560107016) (lf 1990867) (lf 1990867)) (node (lf 1144050111280365750) (lf 7010555472807673069606) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 22541129293831) (lf 3187075) (lf 8707718983484380266544) (lf 22541129293831)) (node (lf 90068884532267570048622626) (lf 9371756716550672252944) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 69823350956079) (lf 9298113881832055013440) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925349) (lf 6494019602851450667020) (lf 1925349) (lf 1925349))) (node (node (lf 81605370651179753903570950) (lf 3309875) (lf 9445804926912800079934) (lf 81605370651179753903570950)) (node (lf 34637770743847) (lf 11677319208) (lf 34637770743847) (lf 34637770743847)) (node (lf 97926681115943859833552900) (lf 950352990869733412) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 7674638246268285353998) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 14228717652) (lf 97318457409680) (lf 97318457409680)) (node (lf 112713566560397) (lf 1098994320306765886) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315529777) (lf 8560054952304818077732) (lf 7315529777) (lf 7315529777))) (node (node (lf 104464276177038) (lf 17046986878) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819292311) (lf 1135009369000722472) (lf 12819292311) (lf 12819292311)) (node (lf 729159) (lf 9445498652451324379144) (lf 729159) (lf 729159)) (node (lf 16980599019) (lf 8560226090190170095654) (lf 16980599019) (lf 16980599019)))))))
set_option maxRecDepth 524288 in
private def p40408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6c6d88e171bee084435f8be3046a381c10a823d0026471c8db9193099a133c5f58bd91c4612c420b51c79bee08d4703821505d245dc178825b0db238b28c9c2db1b62385c01880ad04222f8c11a8e0712da46dc46e836910fe227c0664be3842a0ed45f19193084247448f2823d002e471c71791e323420b4470889731bed471e1da821523ca08f402a91c71b8d479635d91e6a3a30ed410a82390d7647a24b9c4271c2d22464488972a387266c4674be3842237dc1da821517c61aec168823897c7478c8f48be31c5d464e1da82351c0e08548c9829f047208dc35d80511c560afc6d85193876a08d4703821523261aec11c823d05a2005c02a8e171bee371c1e383b91c5e38443cd83af23a225b48e188dca3270ed48f58e27042a38ac8f18e2f23ca47a45f18df723ce08f401880511b6202b42b69192a3cf38ac11a91e71c0d47ae10a80590d8208f28f4ce2b076a08d470382150472479e35a91cca3cb478c7178e2b076a08d470382150dea1bdc37c8e2d1bee2f8c8cf82371c4e005402882991b62164c19991878ada461a5f1ce2b076a08d47038215059e385c6d883bb078e38446e3805502fe08f434086b50d8244c41d88e291c4e164c1fb83f5050e15b46f58be31c45478e11a86bf23c52f8e13482f317c5478e7158e070ef244dc71491e18d9e1baa8efc24d00c637028eec88711a5476e33d889112d5472602891c91b6116ae27980750b561b5c29351d98df209fa8ebc73123ab1c048e9c7030c9d25b614f823512da381a8e8cdf71c0e45dc17684071c45473e467899b11dd47363bc8e28a397203c3e151c98576385a8e3c3c71c2d47163cd87c2a38721fc48987c3101e20b423384db1c6125b64b6827f1b621be416d8e2a92db02b4152827c846b25b411a51c191a246fe4ce88dea34b085418a91bd047619f433f91a4a37b004c00a825b0d0e0a628ddc17b0721463617f918d1bed46e644588fca31b0ba4186830b231946de05682af08c609f48dad1af122546ce8d7889ea36313c402c86c10a2122e627880590d82144a447c88f117146be4cd88dca35b23444ce88f8a34f084c005805d072a0f8c12e51a584b6007414c496d842a0b5c16a82c91c56385c6d88df7234a25b471386c1234e08f28d5c01f0a3e06a431a8550a34f25b471386c105ae38ac70b82d51b620b246fb91a50df20a7c1da83d91b8e469c1e68e1092e31c8406a89712353257c45351a7807613c40568211084e05ec14188dd10fe227c45980d5032615842f1851492db0b546d882c91bee02b416b8e2b0df2084470b829f0d4a15b401f896d234e384421391938506237443f9192a34f00fc27683d307aa371c71785e901aa13fc8cac8a3126b262c49a496d85aa36c401f82d71c5615b435284ed1c2e0b246fb91a5015a1be4108829f042a08f434086bf1c5e2064390896d12de21fc44388dd126a0a0c27f8421084e17a470891951b8d469605686f904220a7c10a80170062016411780551c4e371c27686a50ada035444f88a310fe221c46e8935050613fc21084270bd2384471791a18f360ec211ac215233e389c8d08015006201546e3823504720ed41e683db1c2238bc70b821302f61e542f48193116621fc47b83970842109c2118df71c46468e18b8294846b01546e380511b6200c400b801509da085433f86810d361ad435d86bf046a38a47158e2f0ada17a427f8931126a21fc44388cf12c6228c8d18df7015a0acc06a51a385320ba418d8319062a38b46e08deb0dee1b1c031820f0cf609443ca83e3075e38428d0d19f1c4e085411b823b076a0f641e683db0cfe1a6c35d8dc71c2238bc70b8e2b02f617a4109879510321ec44c2887f11ee0e5c2108427084637dc7118317052d467e10a80590d8208ea8cec05101cd466e4c588c6a3331a9c020822ca32f1c3c060829aa32b05fc1d85193913e03528c8c88712ca19ea8c7c76d1c5946366e08e2d231702ec8c4c70b0531461e6d883491b8205c409a8a668e7318ac33047378e6e19fc39c51858422018c180824c917b26bc45e482f8d9e1ba2095c6b9105d04a6094801d0255460e6eb8e170786371a892d183224a446c3b19122a307449488f518180c21b24126517f89da011427d5125a24a1dd43b0912aa24b44943b49128a2fb0304327517b81761c1414e51799322264c4944ba38dce2e8a8bbcdeb1c0e0bac6fb51758c6245ce2e986608de71bcc33e86f0a2e3176c3158620a2df09a41308dd8a2db170c2ab85aea2d7083c10682111ec945a61969164a2cf14ec2958620a2cb1c2c3ad4cbb997618828b1c70d053145868a4820122bf079c01745538d92093a2a6c5530c1e1532384c4f10be61af428a47078e121c1c327515d9346253a4a5c55d0b69211631088450c9d224e449894aa2b718c42e39155109e197a2e0c51b0aae17042d751599002455e1438448a2ab171c8a9c51b0b65454628d85c70b5d453e4038856a29b173432f514b900220d23afc7db100e216c19984488ebb1c2c14e44458ebe1a1c3ae4443888a19342215149837e079410051478672097a8a2c6b10dd1450e39187290d314506392872b0d3144fe0f481faa27b0e241f7513b8c521f9a89cc76b0eca437a89bce2d1c561d9c7035135816602dc327513384220c1c212827ea26305fc1d7512f841a08a2896c04f01d1) (ReplayFast.packedGroup 6 0x388c70b84cf078a089c46288c7133a262c478891706e247ec2328e2b101e1ccc1699220a4972374467827f04fa19c4004824ca467108421b8e23099e118a8fdc421046a375c10691d91bee10dc7118e17099e2064232488391ba381c10d82351bae08340128017005a05e40c1817f1b8e01044419233075a1a0434787930f3e1e6c71786ab079208ac46388c9131625d44b788b7130e491470b82351bae0f24355924b1c5620648fd8720a49708d46eb83c90082327c0c985e30bd24926713887f0a29491e19d9204a48b08d46eb829f05420a6c6fb5233846a375c9199241856a385a919c421046a375c6e38041041a09fc6fb84371c46385c8c184cf17d60892441c2351bae05fc6e3804111ba233c6f58e07041a19ac338824b049a00240318dc1110610845cd8df7086e388c70b9183056a133c1158beb918e262c48b846297370834150827c910719ac37a82351bae05fc6e380410302060c0128e07043608341d686810f3638bc1e4822b118e262c4518917110638ac5ec8beb110e37dc37d8e2d0676388c24281fb1735220e37a86f9110647d614e8df6910f08d46eb8041065e0a6c1698e23053e36c470b84cf08d6035440791f491071be437b8df7066638b229dc2351bae08341f183f71bd60984125452b815a08d46eb8e23041a14ac13e84251c2d14ae46182351bae00f4711820d193e238444388fb246637ac441822d0cda1a6c35586a10d5a38bc7148e270de61bac70b852b0a761a2434686d1084a188491c8e1107ca0e4a91cc3d107f206041d74883a46637ac46f888311a2230c13c82351bae00f40628e2324720b9291ec6b3082e107c1fc83fb03b248ee8b386210da61bba91cc3b5046a375c10692391c5e48ec897866904960f8c1f28e1104361e6c8989182a4771adc1da82351bae327c1328e291c2e460c37586f3076e1a2434686d30da2384489887c707f218b43105239846a375c91bc3c51c2d48ce4618279046a375c01e80c5042e48cc71486d5246e384491c923d2476389c9208e2b24871abc375524189da08d46eb803d126215b427d523b846a0b9435983b50daa085c11a8dd7193e48ec71783c91b8e0fdc12e913100ee1e7491fd1670dd948ee35984f1076a1e6c91d523d876a08d46eb869b0d4e1aac3568e2b1c5e389c3cd84f1247745043e152398daa08d46eb820d247148de9198e290daa230c11a8dd7007a083491b9239845a1a6c3755237a46638a436a82351bae0efc71792358d621baa919c8c3046a375c01e820d0d4248c6915822ca45f01e412e522d80ae1c22915c3b5042e08d46eb8e1723060edc1e28e111c5e0fdc3cd9130a4531bfc399522783da07ac01752258422109426791b6a447084446788dd049a00241405221829636c2450c99d1141487e715921d90321c8290dd18f1c5148664d7898ca42f23848ee9184a42b052c1b852138df638b243ec87d0021484609a8370941b36c471584f11c4e164c2b68a0ca41f07ac22351ef8d9e47ba906c8cf133623bc1b8488191020042904c79b1c5d481e35d8732a3ef262c48b51e5831a118c0e591cd899a10628e4c20f05d2092c12683e500c6388c1978dc0a38f1c343275193827e37028c3c5e30bd2389c5f1c4f112db162428a488b89da1aa42f484fe90ff15f43274235846a381c10a887f053e47948e4823a90ff464c7178e1712da005c018805100b201546d88e271b8e222c40c8e2b0d76385c8c98e2f12da005c01880511b62016471380551b8e222c40c8e2b101e2f8c11a8e07042a21fc3c98795239a384471183cd0762133c11c842105a2118c6fb91c723ed21fe4b680551b8e464c71780591c4e17a470b8051006200545f19207045e0f34708821302f6064c459887f11ee0e5c21391871bed481e70b91931c5e25b400b803100a236c402c8e2700aa371c44588191c56203c2f48be3046a381c10a823905a237dc8e3821123ee482471192071c2205ec2138193072e22cc905c99b11ed4826267842508c5481e8c98e2f1c2e25b400b803100a236c402c8e2700aa371c44588151c6213941fa8416911717a43548be3046a381c10a888b08d611a426784211c4647344c4817b1c220f341fa83aaa39b08543c987951c220f341fa83ae911717a448b8919110e222c45a88a5032600348fe496d92da4732902c84f098926263d88193111f223c4c4496da40a371c70b91931c5e2f8c10a86bb047608f416883cd1bee471c7088211084e1e540bd839712da23ec4c588e0a39b08d47038e2b240e47328fdc7b10ac247ea903c2350d6a1bac3679136a3d347a447b5205842a0f648f2823ca4070cdc7115201866a37028ffc6d50dd547f60a580cca3f7178c2f485151c4d47e603a8620a3ef02b41088913123221fc44588dd114a0a0406a86f523eb158439851f389e214528f8c0790c4147be4278758a3db13b427f87b1126e25d44c351e99336244a8f3c07304b5474612b8259003a1a1c14e5193a326478c16786bf05a208548e88db11c562f8c02c822f1c4e164c2b68b46a3c71afc10a91e2a30f36c471382351c0e0854210842305360a547118705065e38ac2c99186a3271afc10a919323c70f6c11c51d187b608f28c9d1e31bee1afc10a8e17232610842138e1107aa468400b823ca3270f6c8c951c79bee08d4703917705de471c0398dc0a327)) (q (ReplayFast.packedGroup 6 0x36c41e78dc71c2e019411a8dd7041a0f4471786ab076a010411688c912ea22dc463898b122e228c4b788c313362374467853b0dea0e742b083a3019a04bc4c38df705020ba418182ff1c5a388c37f84e305ca0dea4c3c7051c56206423584cd070a0a2c1c143a38d2219fc11a8dd70082086c1068009001a02b40c98df70bc617a43858e271c5a14543658017049e0f8c1d9439d8dea08d46eb86ab01aa02b46fb8705243d078e165829a80cb14ec1da83cf1b8e0f44717839d046a375c10686ab008208b4463898b119225d44c3918f1c521f8471884e9083a072c1d1879f0f261a5434088b71146086c64f91f50f62178c2f48e2700ca38ac0f18db1031a0034066812f070a0e0c172831b0ec238b20f1c0530a2618d42a891350a3e00ba032c3cf1b8e0f4471782351bae083435583b5008208b44648975130e1e4c29d88b70d020e748c78e290fc238c4274841d039647d43d885e91c4e01949238db080cb0f3c6e383d11c5e08d46eb820d0d560ed4020822d119225d44c387930a76385c45b86810d1e0e74463898b231e38a43f08e3109d210740e591f50f6217a471385e30d2a1a2448b88a31186266c46e88cf070e086c234818d001a078c06a80cd0ac204bc39a851507060b3400982e91bee097421584251bd6099403251f5846a375c02087a90329463e34486810dd519ce40a8e308a77086c11a8dd7041a327c703853b04c209bc6f58e2907ee1b5412e801d003e01dc33983ab07660ed41e783d10d021a3c3ce8dc71c5e491402086ab045a232c377895f22ce24e48bbce270efb13b42f484fc8ce7381c11a8dd70a7609846f583f7043609bc71486d504ba01cc6e0807700f2008c00f825905d2083464f84210ce60ebc1da83cf07a2371c70b8e2f00821aac3be82b51bee08b414988c3118e1a644cd898b0d5e237448b91fb1c551df610682a1015e09f4470898b118e08b2339c6810f3a0e84310841b0c6a1bba29dce070a760fdc3be842123ea0ba49268df70ce645dc11a8dd70d121b6436a8e2d1c521a8490146738842327c009801f00f201dc03986731b821e743cd83a10c42463c717524d9c0e14ec3be91f5065a38b489b876d247338a4910c6af23fd47d61fb821b23ea19cc12b5203843608d46eb820d05420bc437d827f11c2262c463822704520ed402091311b8d19ce21083f7043608d46eb8013003a007c03983af1b820ed41e88e171c5e19cc46188c5118e266c4ce898b11ba23c448b92031bee0bbc90dc0af1735480e11a8dd7056a10dc71182f9099e47ec1b88e2b025e04d46d882d301cd47d621083f70436327c34483a90f3a1e6c1d0825f1c5e004c03c807700e618846e0918f1bee10dc21f922b1c46080417c81f31765463e11a8dd70d56083417782a1015e09f4470898b118e089c1e48dc703b2068a3bec53b07ee086c3be918f0d1209628c7c21b07ee0ecc00f82569943086c343868f04be25b600f83b28efb381c29d83f70efa086c8fa918f003e01cc1d98dc10d02385c33988c3133623744b68df70dd632828face070a761b6436a921a92db02bc4b6518f8a760fdc10d825ca2ef385c11a8dd705420fdc10d86731186266c46e896d015e37048a383351c5a388c899c6fb226532867148e070a763276196918e92db08d46eb82b5041a0a045cd86fb084a480c716477d84360ba43be8887803a009412f868907651df6174821b0efa097c00f80730766370434782ef23e91df617486870db20a7471682f11bed14ee703821b1bd614ec17482f522ee0bdc1798dc11c5a388c05d870b086e0a7229dce070a76266c4618e170ce708d46eb820d056a19cc71783d10f361df471586a7044e08a48c180451c4e1af4441c5f30f8d1df610d879b24720f4411a8dd7041a327c35b86fd044a08a48c186ad0d4244c47138e2907f613c402b85f322ce144a37ec6b7046a375c0188045008200f47138dc71b6213c42f9896c8ce7083435583c5044d14ee6f58e07070e086c11a8dd7041a233c46e853b11060ed41e783d11b8e385c71782b52442221c6fb924b085610942148e230efa019440788151c6219cc71686cb0df6488a339c4e50bcf213c43d4065846a375c1068041044a23244ba89870d56328464e8673050219c433a86fd049609343d880650fa2179c1f78641120a268c4ad4673846a375c355820d001202b41268db10ce61b243d88e290bd21abc713924780a6461a3bec2351bae381c15a820d1c561be489b82810efa02bc7188dc109ca491a443c8870e161c1489b4887846a375c1068e071c2e0ad40208225118e262c48b88a3249a36c49198dc101760a6c14e82e7066638b4365824d0eda002471486af110d493611a8dd7041a381c15a8041044a23244ba8987118e262c4b788c5133a23c435580b505360a741698e2b103244dc19883331c463704267806306e2093409786710ce61c843d885610bd203a40298e26a46702ac09a80cca44308d46eb820d1c0e0ad46e38041044a231c4c589171bd6108492592331bed14ee48e88dd119e086c11a8dd7041a0f8c29d83f504921b1433886cb1c4600240318e2d1b8248841408df70e160ccc05d829d0842385c267849910721d62910c2352482375a441cdeb1c0e086c11a8dd711060eac1d786810d1e1e6c7179241046a375c355842111ba08349258df7086e) (q (ReplayFast.packedGroup 6 0x494411688c313362374899827d1c5a02b40578db11b820b640ad832701ce004c0915251846a375c0188045007a389c6d8858905b203ba8bfc21b07a21e6c1d741e3860a0bfc0f18dc100e637aa43fc3a900ca108429d821b046a375c10687010f3e110440083af1c2e37dc1da83cf07a20aa46e38e2f00821aac11688c3118e232c4cd898b12be23744518917127221fc16c8db124a209f423182e9099a496243fc2351bae38bc35587330e6e1ae42b0917f1c4d19ce1d4853b043608d46eb8c9f0ce6158443f91fb1c4e36c4356804524a2496c929525d92be24e292dc2351bae0b0470b5253846a375c10680d51146262c463822d2412385a928c0a9015a02ac6fb8dc1059a1c148e9c319053119ce1d48065084214ec11a8dd7041a474c14f82cd05b2385c2248df71b6200f4056925324a20a0c37a86fb1c5a495c714830d118e262c48b867308d2482610d82351bae0ed41e29209075d19ce40787310cfa1adc3ac8e2f109e19ca92cc2351bae00f429d8383025e033292bc6af23c1494e11a8dd7007a14ec27188e512be229c066812f07060c8c0998dc0a3a7086c64f91d30e0a494c92ad17d0531494e38283a90a76086c11a8dd7041a0ba418a831b063237ac7168dc10d96018c39a86810d361ae435783af1c4e38a41da804504ca08ac126924fa386230a8e9c2351bae37dc1bd91d3006237dc03284210a761124271924f1186266c46e837d24a308d46eb820d05d20c94909827ea49f0c34714924d8d5e1cd4925c6870dd54926271831d06f90c3611a8dd70d42083418651d3a3a614ec032844909c649246d88df7046a375c70b82a924960e041918dc1026628a2925cc9f02de02f43275249993e44d28e9cdf723a603bc6d851d38e6e08d46eb803d1c2e0aa464f880f2492474c39a524987520194210821b046a375c10686810d360ebc1da9247845a231c4c5891708d10c36116822924560c32922c6810d1e1cd21d4c025002e060c1d48e17053e019411a8dd7193e0b0415482c31b6237dc7158441240b03bc8fdc5810c9d479611a8dd7193e1ab471391df90fe1cd21d4c2351bae05fc6e3804100ca0ea41cf818302f200b400b8421041a327c70b918323be38ac8f28e2f0d6e1f0c407880108d2245c4c588c7116a08b40c986ad0bc649228f2c2351bae010410686ab045a231c464898b12ea245c45b91e4a3bf05fc11a91831b8e01941cf817923be072c20d51df846a375c1069199119225d445b804103190c361328dea83c70ba417f82571bd5019670b82351bae0834032821b061a0eb43cd8e2f0d56078c1d5817f1b8e01041e4822d118e262c48b853b23be13342748e31102a11aa8efd1fb061b0fdc6f583f51c460fec1fc83e303c6019429d821b046a375c64f8e17240a38bc3cd91a1004a05fc6e391830082477c1868e29240613a4332430d846a375c10686a10d920994116830d1336230a901c41f24061f1a902ce1707ea388c1fd80650a7608d46eb83c5240a2d045a1842508ea114c2388df7169e2d3459587fb0636216a902c2351bae0f141fb8deb07f60fe40f180650a7613342748e31160248141328e28a47705fc90fc04f0345481611a8dd7041a327c355881508d6245c4c588c7045a011437991671c4d0c3611a8dd7041a233c46e824b130e0ba41868df70eba38b2901c62f247617da8efc2351bae083433f869b0d6208b471488c30d9209944cd88cf23be092c17f8df6a3f7078c032821b046a375c10683ad07561e6c0bc817f1c5e371c3558041079208b44648975116e0634378c1cb0831078e29d821b046a375c0f18df706f70aa470b41e39c2e08d46eb82c10586078c6d840658a76086c11a8dd71c2e019416082a9058636c46fb81e39c5602d438281e280cb08d46eb83d11c5e1aac1e78dc70082385c1da853b0436083411688c31336233c46e806506f61bc41d983e307ea0fdc7118deb130e37dc16580b503c60a548c6870b230f0c647168dc10d9645de0318250930f0bfc212827f04fa19c400482508de308d46eb820d0d560ed4020822d119225d445b821b02f2060c1cd8193004a327c4c386f11bed261e16581e3232e471a378c5e91c4e08d46eb820d0d56010411688c71316245c4b786f10d661ae47148e2b103211a423587610eea10942668e2d1c62388c19292048de317a471385e3005a005c11a8dd70d5614548c385611c5620641cec6f90e410dee03282351bae08341e88e2f0d560ed41e78dc7008208b4465895f127223244ba88b7118e262c451896f1186266c46e8e170436327c6d886f11bd60dec1328e29130e0ecc00b802d02f206040c985e30bd2389c1ce86b30a26459c3688698873b19fc1ce85610a29261e11a8dd707a238bc35583cf1b8e010464f83f907f61bcc8b391768de314ec10d83f70766007c12b8321063a0c547168e23226637da1bdc3cf1b8e019411a8dd7041a0f4471786ab076a010411688c71316228c461899b119e14ec10d837b130e477c36286c90d9638a4716831b22ca0a742ae80bb0b5e146c37851df843608d46eb820d23be0a7401280bb076637041f18063049d477e11a8dd7041a0ba418c91de930f36c446e88cf1c2e08d46eb820d1bee02b4066812f130e0a049258671084a46147118dc123eb138c1918382930f37dc17482ff1c460e8e271838286f7) (ReplayFast.packedGroup 6 0xfdc1d28e231bd60c34208913f0bde12641b9837908ce0bfc1858df71b820a3409180130345119e29d830d09320de41b985ef0a2a078c1fa806507f244fc2748e310822133470b83f71bd6388c1d2839907c610842958df7059a0a34715881708ce244c0d1899b00262474091849703e63702295ce23046a375c106896f133614ac90f8db0893314540f183f500ca14ec18684e91c62133470b83f71bd6388c1f18421043646343398df7162a24e446f899d123e125c24c81f3107637041938e2c8ce7086c0f183f71bd60fd4711918d0a2a01941fc853b061a44fc2748e3107f6110442a898703e6370418c85f1183e1c2c3394987975a2ec418d8673907638b22f8c0bb23a517be28a853b061a133470b81e307ee37ac1fa8e2307c6019421082351bae08346e391830082118c48b89131316266c463896f233208b46fb8e2b0d3610fc22082cd0e0a479228ac53b061a385c032821b046a375c64f829f24b60b0c1548db11c5637dc05a8705087e110414c91fb06ee03b2186ce1703c60fdc6f583f51c4601941d283a707f60fe41cc83e30a76086c11a8dd7041a327c28a8dc7230601042f88df7087e11042f7830d053e496c161918d1b6238ac05a91fb0e0a0a6418d83191c5a3704365873500c61abc1288e29119e09944cd88c304550c362f88df7046a460c70b84211bae083418688c3118e266c4c588cf122e19cc7178987231a306c18d9186930f0b34715881908d119ce21082351bae083464f86731c520994364824b049e463402e82cd05960a34506802f00b611a435e91ca8bdf08d46eb8c9f0d561a842f7430d846a375c6e380412306083464f830c8be308d46eb8dc70082460c70b820d193e0aa44b7899b11860c36116830d0d5617be71486731c5d145670b81e307ee37ac1fa8e2307c614ec11a8dd7041a14542f7829f059a0b646fb8db105fe25bc4cd852a8bdf145470b8065046a375c64f85ef1c4e17c46fb82a9193e14ec03285150bde389c2f88df70436078c1fb8deb07ea388c8c68e1707320f8c21082351bae08344b7899b1186261c186923d1c51261e11a8dd7041a000c01e827d1b62237c2c4899d123e491a2f8c6b9087e110438291de8bdf145470b81e307ee37ac1fa8e2300ca0e9c1cc83e3046a375c10684f70d5a01142f78df7055217c4461899b12df233c46e89868be3385c11a8dd7041a08b418683c51c5238bc35785f0927308d46eb82a9041a44cc13e8e2d015e0c9c6e045ef8436078c1fb8deb07ea145403283e30a7610fc22087051c46463464f9255046a375c70b8e230842083418d83191c5a3704365806304a2234c4c58921070a494c0b745159c2e078c1fb8deb07ea388c03283a507320f8c29d821b046a375c1068e2b0d4e0b0c93088c3118e266c4c588cf11ba25bc92c89871b6237dc2208515231a17bc71385930ada30746148c210636117471686f70e4117be9328e17046a375c71582c30be638bc41a83c51032308a28ac2351bae086c03281e307320fe41fa83a507ee37ac71592611186266c46792591b6200f410683e31c2e0b0c46e8e23130e37dc465895f12721a9c1fd8c9f051a30bc1858dc10a2a178c92f8e2709e2015c2f791f9005d145611a8dd7041a078c1f18e1705864984461899b11ba0fdc6f583f51c46233c4c38df700ca0a1c146821b0a760e641d292591b62231c4c588a3187e15842b68e2709e2015c28a850f005e1acc8d54c3f846a375c01e80d7025e0e0a617c2351bae08340f183e31c2e38ac16192611186266c46e83f71bd60fd471188cf130e37dc032828708820e641d292591b6200f4465895f1272231c4c588a312de1a9c93192651c4e164c2b68c3f185e035422e80090e42499e3388250a4cb015c0d55263846a375c01e8e2b0d4e385c2f1925f1c4e17cc7178835078a20646195261846a375c0f18065074a0e64930803d24b236c2930ce17046a375c16186a703c601941d38399041a327c116830d078a38a471786b1247a17c63e386eb0de617c4369854aa4bf13b42b684fea4b3013c39c81aaa48f013c92980eb0162491a929c15b248f3704268920983e6125a901d13501dd19ce358920283c708d46eb86731c56078c1d4c2c31c2d078e70b82351bae078c6d8803d0ce638ac1d4917f1c5e1aac0328421041a482440c924683c719cc71582351bae0ea48bf8e2f0d560194210820d1c2e482440c92470ce638ac29d81e3059637dc37c83a922fe38bc70b8819241208d46eb80650842083400180410506371c46e83cf1336244c2329251899a105a0f1c6731c560ea48bf8e2f043608d46eb81e30082371c1e791310f3e385c9048819106a308a2bfc64f226a15fa0f1c3a922fe38bc10d82351bae327c92881e3076a0f241d78dc70f3e013c0d581a303b2193c89a85f50aff15fc07741e38ce638ac11a8dd7075245fc71786ab00ca1084106822d118e262c48b81e31bee10dc70b8e231032134423241e39186266c46e86731c5608d46eb8065084214ec10d820d0df2476414182e903c602bc7118dc109c6056c1c052518ce638ac11a8dd7075245fc71786ab00ca108410d820d087e10e470b8df71c46482437c81e3045a09fc43fd1af118519ce11a8dd7075245fc71786ab00ca108429d821b041a21fc33981ed087e07a421c8e171bee388c90482a903c6)))) (q (q (ReplayFast.packedGroup 6 0x3c471183e5001e0ba410682271186266c46788f70492002c1c84221919208b2002c00f000e381c0788e2305d2019470882351bae08340028dc1044237ac19c832b1c5a37dc37d827f11be2674478837104de0ea2110c3e504c20dc4479898b044217ba002c0071c0e03c471182e900ca384411a8dd7041a00146f583e504c2018c1b891cf0491001624b898b2456001224bc00f000e381c17482351bae2384479921b06e237dc137832d075338a49109136800b003c0038e0700ca384411a8dd7041a231c47d822704de38a436a92351c5e1aac3ca822d000a0e5a1bdc6b3247d088e3578734801f03c471180650aa63842003c0f11c460194708855300ca38440038e2f0f2a08d46eb86ab077e0ba410683a91bee088c6f58321063e0dec7168dc1015e0a14470898b118e23ec4b28397000a003c116867b055a1b1c91c8e2a84470ea46fb80651c22001c7178795046a375c1df80f11c460ba410683e5072623f44ba88d511c6125c6e083271c5a1bec3658222892f02bc031926705090ea60328e11000e38bc3ca82351bae0efc0788e2305d2083418c8315063637046f58e2d07ca018c3658393235a0942003c0f11c460ba40328e11046a375c10683a9000e1a6c33486ad0d4e389c715849706320c5416687051b8237ac39a873307ca018c2c4880f105a09446d88e171c62233c1608423076e134c4cd891308c9125e1d4800701e2388c17480651c2208d46eb8df7085a1c246e0831f1bd6125c1f288e11316088224bc0f11c460194708842d05d2125a110c66d0cd2083446988fb049608841c9470981e21c2411a8dd70752001c3508e290d4e38ac0799221068d1c261d480070cd203c471182e900ca384411a8dd7041a0c6c19083271bee37ac6e0842d07ca018c057825123820a121d4c0f11c460ba40328e11046a375c106867106f637ac1f283a91c5a0c6c1938df71b8210b4031825111a2267446f84979272385a1d4c0651c2203c4711855305d208d46eb820d06f637ac33880651c2203c471183e50df637dc18c8dc100c60944468899d11f219d460e839286f70c5419092131bed001e00386c5075238b41908deb0d920dea1d4c6c50d8e0dee91a8e28800f03c471182e900ca384411a8dd7041a125c715800712d6248c46c88e706f637dc18c83151b8237ac03183e504a1001e24b8e2b01e2388c17480651c2208d46eb8007133a231446f88f906f637dc1d485538846385a1d4c2351bae0ea40328e1101e2388c18a8deb07ca08d46eb8c1d041a0e44002822c86f7083421682ad23b1001e46880071c521ac424b8e2b01e2388c17480651c2208d46eb820d0dd61b546f583e504a200040318dc1063237dc156837b1c2d001e11a8dd7041a385c2a98007008a010433d8e271b8e1e4c35e83dd11051bf60ad80e68aa703c471180651c2208d46eb820d076e0dec1548df706320c546e08deb00c60f941328553249e08aa24bc6fd01e2388c17480651c2208d46eb820d1c2e108c1bd82a9058237dc6d88319062a37046f5806307ca0944469898b12420a7c929898707090dee0328e11046a375c1db80f11c46108c174820d045a230c4cd88cf11ba09fc4b78df71bd60c641f291771b81088e1288009050903c611a8dd7044637dc1bd80f08447125c11a8dd7062e0ca470382611bd503c624b82351bae0834111898b11c203c470382611bd60cdc19a891884470ba40328e11046a375c10688c711a625941118709063a0c8c1928deb1b8238b403186fb0d96094427183e312e638bc45384171c560ed437e822c92e708341df8795185e08b2453c2351bae08344534709844623ec4638497046a375c70382611bd60cdc3849136914f105c1da83dd2332371a384c0651c2208d46eb820d114e38bc1df8795045a001438448a7846a375c10686fd2461088e47d8885092e019470882351bae083433682210446371c0bd870992e60e5a111c2351bae1aac71786a71c561ab47138497044619bc33582e9041a015c2f987090ac216246d880ad050223944af88a701a2307c703831d064637ac6e0806300220f740bc81aa983f125c11a8dd704c204d49008dea892f019470882351bae083424b8deb063a0ca419b83351c0e37dc7168dc1054220ec470898b118e307a2f7c20d118e234c11480010491125e70b8c291bee019470882351bae0edc1548c291bee08d46eb82270bde230c6e0899b0676125c7164c2f800e19ea614c0651c2208d46eb83170662381c71686cb2392233c4cd88c32482019470882351bae307e1138c1d876e385a113c2351bae0834112822700620114020803d0d4e1aac7138dc71b6238ac71785890e11306e38280b505a60a6a5d6c0bf0c9d283605a91a281e30c9490980f0910f086c44340f1846a375c10682e906460a040578dc081db03b400a80f0930f1334904496f85d20c5449c8df692db47dc463440984361e74204896d04b9145610d8514923f1af43e144978df6125a48cce2d1b8220ee37d8309015e0a02339c31f0daa479a2f7c063060208342f7824d0cd219c4113887f093117be10688cf11a2266c4ce88c311be089c33584988a7701c4310452b92ea246228ac17f07ae468224cc0af06020a0224bc3030d96488a233c21b063a101c12c430d916e25d446441e380f2096a032c53b00ca078c1cc83f907ea) (q (ReplayFast.packedGroup 6 0x22264ab860a8a3324f428c401191120042442c8850021093e107824ea59b0f443cd818107f20eba617c62d185d4b2e0dc81fa90871964421513b8fa244ea5cdc21b1735102636d84089117010c445483b842220ea2f8c2190be1479e10b91e68bdf08642f7517b843245ea8d0c21b234145a636c9168a2c708648b1475d84321d7211fc215047d08f610a823c8a1b13c4286451389e2144a3d0c5df0f4106162f081848473085411c423b842a08ea11bc215046d097610b825c84bf085c12f429584320a5212dc21704b5096610b825884af085c12b45fd8bb617f22fbc5db0bed17ee2ed85fa8abf13d42af450f89e2143a6ebc0b32259144627885108a4f13cc293429d84320a7214bc219052d0a6e10c829a8533086414c4235846a375a1d8c21b07610ece10d83b2875f086c1d743ab84360eaa1d6c21b075944c610d9130a54718c4951525589664952917c4a9245d37063ea8dc09837086460d4673842e19ca8cbc219232d469616491a4a29b18c48a652c9836e0772963c6310cc54b16026809ca587147431052c1803e06a295fc5570b1d4af608892bb83d212dc0fe52b9a3a61f9a95bc04701394ad635887c10d121baa959c1b307e517d62ed87b90be9233e3ec88cea5631fec94352af8a361882956c4f70a954aae2998620a55317a46a752a78b8e1982952c36d0f1d250e4b089428217486c3f44107820e042c01752a38b9a1982950d1750de54a7e3e887e6a53b155c94dc5c30b1545e68bc84e0a2ef08548bb529984863f7294bc8c709c14a5625e81fea5270dac27052918cb21f3c41f47ff8ffe1ff434c528f8c9a20d24d6c7eb131a26bc32c89ad107d23ee4c588faa51b1fe432c84870fa620fa945c87324e94a263e887eaa30f18bc8c352878982078a942c0e1005d4a0e3c892819322264c4be488d8022257c44651878f7a461a93fc6af0d3149f60ee81bd082d49ee31a809b02ee05d405880ef00a6013c2a592798c3a077293bc7eb0e8249969328994a4eb18cc331527380ea049a6f8ce351bba09946f84945935e2512938c6cf0ead49be02380e6a4d719643e7926a91fb086447e526d8922496a935c7430f1e210c934c8f912f1499e301860107e530be2ed8c2ea4cb1e3c4bfc98112fd498e37387ea8beb140c2fa475f8fb61d7c64e52618976220a702ce051fbe098c7c5492f8922090c1a98fde91db24bc476525b84860fca475c98111d548f63f389a1a47a26828c5c8dd124d1d7e40384b503d24954224875f2315496690d87e6a4ab0714929c1e90401491e2ab864ea4830664017523f87ee0f824a7c653129d0e4e1c987e68443127443b8220a47b268c4c7494f8fe21f3c2ec86250f52253a91cc7f70f5648c622b8820a45f1f6c915c875238117e62ed87bd0bf1488e25a8220a43f169409449538c5e30fa4a7c5ed129e254c4d18961131e26c44d487e3107a1d8440e521ba2ba263a90cc095011e00ba909c7ad0fcd48261f7890588662414487c9a3121d48063f888de920726bc48151f78e9a473a8f2c7e723bf486448151d391f226328e7c7d50fb21a628e5c91308d124b6497892ca39326d44a4c981129147063fd8854a3571eac3f3513d8fa244f28d1c8790cc5466686c91938ee641ca8c6c4bb227d46264398662a30f176c0cf85f892cb196424a8964a30744d401751778d6a08e289bc4a7226e01a40ff5137894e254438481e5005d3e8e250913e9c6317443304e2d8c9a20c2715c3c51f4538a61f789079326241a713c7192251388e4008830918f231c4d64e11924a13826fbc4af10aa19340fd4deb900a200c34c4dc7809e068c01280ee9b83177c40187a09b631abc3764c9f861241d264ec8070976216a61fc5db0bf130be28085f4985317142ab858c983f1abc3994c1d8bb617d25cdc17f0755029e0e1851f0c4102960528013014d261e3a687510d3125ce1cc844292df1fdc229882092d70e2485549658e8621024a8c4a7127307140fd492183ce041c0fc490b925e242a48cc1b7037600ba47ec705053123e64d789ac91ef19643e9847b107d237e32c87d3092620fa46ec9a3134123664a8882113262692469c4b3038a44fa45dc6590fe2218c45d883f1342268c4d848cf8d9e214a31fc63f104122fe4b088be918f26bc49248bb90c6229e3f88820910706e489f470983ce07ea114c04504511b762ae91508bdf02d419691888aa7021c1d4c8cf133622521c8c6dd0db61882113c70b0eb1088640381e38fb62152032c2170dba48ba007c217082e101431086dd03c5001e347869303060ec2002c2351bae001c70392410009002e02780ee800b003c0038e0705d2019470882351bae08340028391001637ac1108e2904de089c461899b11ba23dc2a98397001a2e6c1d445538722001c70382351bae0884714826f044e230c4cd88dd001637ac00782e9041a19d413f8c9d1bed134e1ee87c2875337dc19591928727265c1bdc961117508860328e11075238bc3ca82351bae1aac1c8800b1bd61b5410b8005001e001c70384d30daa019470882351bae083464f83e3080610141c9837b11fa389c4ba804504410ea61c8800b075237aa269c25d00e6464a24bc0b501cd0ea636a9234872301947088235183a375a078c04f226a039a002c0071c0e03c471184d50009002e0038e07046a375c13080651c22) (ReplayFast.packedGroup 6 0xeec1f753ed8e9e13ea96cc1e525b124261509064920b078422b87f7120922fe24281b5227a078448488bf03e94fae25081fca7d306fc7d153e78fce268441253e583ca193a9f1c04701d14f862aa859ca7bf0a1c22153dd9002111a9edc79f075d4b9e0e192e6a7b304440fe490587121214482913ca7af172c33253d58c4a2b626fbc8771bed06b63e881aca7a74b1c55753d1a58e2dfa9e7c7d10f9e2d7a9e6cb8925462e029e5c4ab022207fa6fbc6630c22184c6fb488991121faa9e4c6310ba6154254ec86510d62a727b1c86b1ec54f1e31885d30ccd042e312810b0bd94f16251880710aa4f0e3088662a783174433253bf8fee1c6441153bd824207f289ec1b522794eee2af864ea27b121489e53b98c8226a29dbc7d126fd4ed68cd88a2a767184c33153798f564de29d8d02720521f8481053aba7564ecc9d89019058239fa9d9c2a1056e0ad474153b185520aac74a53aba7563e2473182af1ee94eae9d58e6105763de29d7c2a105720ad481f53ad85520ab483953ab854a0a8c73353a9a1861ba434487c6a74f41dc75182af204d4b0600992c0a74b015411fc6bf047d4e8e432874321fd4e863fe8832a73f015c8f9539d822a05d20d6c86503594e6e8e987eaa73319442f653978a8214bc31053958da61b44310536d8d7e1f1a861c6b126d93f3e15482b5205125b64b6846a9c573f3c8618e2b216d430e1dd83bf1f653f3e7e790c321e14e4e35d82db047d4e463d68651263d4e3e5689389a7122ef254dc203153529f63d68a7ca71b1eac95cc7f1257220fa9c5c01505314e261018a7ca70f02bc177827ca70b0b4c47e50c3876e430a9c1c49f22ad4e061478698a6ff18943d48653263d2b7e3d687ab15bd42b67a385e921594df689d937ba3a64a32629c7a918a54de691e92389c531f4c71453778fa24a3424383891c5338a44d941ada5724a320d3c1ad002e069a9bac7a90fcd4dce00a809ea6e31d0c421536f817600ba9b6c6af106d4dae385832d0531481e3829206a6d302d414c536789ea193a918c7af24614d9630f8200a6c7122c98153618dce0db40408276a6bf014411f535d8f9e1f9a9adc6b726b31bfc34c5357895a2152918c7f724614d564ab925d09f54d4e1cc9351900e111a9a7c29308914d3636a934b80260972466c22d0e9f24ec466474b8e9e1d2c34c53498d7214429a3c0f303f14d162938620a4371d143c649b7928626da3f1d21b0fc5265e3fb8954911322244cb51458d6245149a1c6890f851e663cc87c2a68302c4073533f900e216a99ec61b0aa14cee28d85aca6731b9c3f653378c7a15ca989c719262615ba99ac33322c94cce2aa8954a663184430f81dca65f014c35e8512a65b0804995c117023a00ba4aec07312b94ca61d387a0a64f1b048f953258dfe1cd2991c4f70f463072958c87325614c8626081faa63f49642f6531d80a6144298dc79f22614c6605880eaa62f18c433053158ae64c4e31e881ca62319242c8530f8fb6130442d530d80d2027a985c86b0fe24bfe3e792fea61312ec9825307803e068a982c80710a94c0e3a18840a60318243f352ff8e8220f297ec58b00a6144a97dc04f01cd4be631e883ca5ef18ac32f52f592921672979c7f10f9e20f2978c8df23a644ea977c02503450e6e34487c0838307041cd52ada55a17aa383c01d013d16a638385a90abd143e026850ea26f1adc39941c7838e44da976c05301dd4bae481913ca5d318ac8c448939126260a973c1bf005d4b963e787f1107d4b8e38c878ca5c3030c017439b8736061296fc6bd0a214b7690d85ea8f97155c2d647c58f961a043e252db8d4244ba96cc1bf03094b5e383875aa5ab1fec42b52d3911a255a2fcc62b0bf14b463fc883ea44b21cc91252cf90e6488a936c6b30a2122ce43e88b2a4d71c2c14d525f80b21b0411f52258fb647028f6c7fb10a547662aa8598a3a325142cc51bd80ae14428ddc7430922210a8dbc5790c9d25963f88964a34f22144515181809201342fb516f838e451e0378620a26f07040174a0d90ca49aa4d7c1c5226d268e35491ec933b085c8d3499b842246da4c9c7d324d9253e432894e9323080c556498b85da4892114c6ad0451260610c91d092ef0b2c5064499841e12624bac6a524bd25a6133916e92cf084c8dd496384d646024b0c21123b1257e10c91bc8493083c124495d842e451a1cac21307290e5e1098396849b083c1264251841e0942125c20f04950a06108828084fb084413e428384220a0a13fc21104fd0a16108828489f713b427d44fd89da13f227fc4ed09fd08b6106822c8b37195c2cd45ed8bb217b22f5c5d90bd520fe32c883e83eb196c0fa48418cb2210241ec6591079167e32b859e8b33195c2cc459d8cae1672115c20d0455089610682248c832584320488992c22222442c98b110922d64c588b49133262c44c4881933a2202499c99d126524564ce8914918b267446248db9302236a305c9930c15256e4c989909203264c480493d934624f24a0c9a3128125564d78954921b26bc48648e9935e23a2491c92312ed24ee491893a9183257c46048b192be22c244dc95f113522de4ba88b692b3266c4ac487d933621f248ec99b123922ae4cd88aa8cf7259c33d495992c619ea4abc9690cf519064ae864092ab2564320493d92b61902305c9550c15))) (q (ReplayFast.packedGroup 6 0x273c341868b0dd2006c01180a30dce008c345825d00361a0c6f6837906ee08ec71a87450e82282a71ace352012098c7e14ded80461a2c12e8a010e8237b27b7c9c7040627026f6ce352012099c84c49699b9654ac4b48f6f04da37b2a9cc3b71bc93abe31a854e9d133abc7445537843a512c161946aaa6b10ec3275533894a13aaa98c801106524264848f9aaa531f6ca94552f9002193aa96c09b0c6a152aa95cdcb1c123e441318fe2aa5306f43105527859a1cd2971c5bf25c523de143823105b9209643188f6903f207c31c8824a93302ec3859498a6f718a49bd928887e318a43e881b32512263448183f0a96300740734be380a61ae45f14a8b951612145414bf5a9622fd29c2c0b527095496388869892c7083c4b1552380da0272a2dc05128b5548605a8294aa3f1ad4a8ec051047521fe43f83ecaa370ff4a8cc6d504b1545e3ca8396aa2b09bca89c2b715f9544601e94f2aa1f1ad4a86c04b0475542e2b48b20aa13021ca83c89b119554163438734aa07081457255018bd22e4aa7fc5e91649538635594e0a9970a2c144825529960972a7ecb5b16d2121c5ca54fb8db20972a7cc03b246553de2a280a0a9eb00f405594f3a76a08b212ac68b04aa00baa78c6d504b953be12e8340a9db01b40348340a9d7294c2398a8aa98353045e64c69891a31a2a74c87f0459539e36a94e580da0972a71c6f90501538601e822ca9bf1b6412c54dd88d60334a6dd1a9123553660398256a9af00eca6454d580da096aa69c06d04ad534636a825aa99f04c402f8082973b2e745d5848f17ed2e7624a84911739533692794b4977f120423d8475177d4ed69da80cca997008c34c54c9a3520332603c48d180d531e23a8baa978b124c2438bc4a98b07cc07e54c380c252b2a60c48518e952fe36c825aa97b0c140578280849f018412754bb8df60a02a5cc069024d52de09780e8a96b018c18794aca96701b401754b1891a2e725eecbdd17d212345cc54af89023002a56c6cb049952ae3938698a95302c409254a781761d72a52c069024943f640c8b108c131b648f343ed807a0892096c07302590bb61769083204e0c1c85242ed85da43f4178904c85db0bb417d906087d70fb430483eaa94702ec1958298a32b00fc27d9195019d528603c80730b5d527e38282cd0be1527601e912ea93714e48d8549986660a62a4bc93b1139525605682eb05014f6625593d8a92718cc71854918e8e2102a47c7cf10ca20f2a46c12124a950ae3cd83aea6af1a44a1593570ead50d602381592869522e37f873083a301ac0e88f76a5cb217c97254898a7e1acc0268512a6c71fe49b15487838a129c0ff54858c5e02540ce81dca9073a547c482c520e5520602686b30a7e1442a3fc7050d760b4439a547d859e014407754158f9e5052a21c3b307c1378e3738b089b97378c137826904e6372a6f1d44304e209946f15443a886373a752cf9905823a92a3dcf9705823a8aa3cc6bf07b61f1aa3bc01701d151d6a3a903d1f560a848385475a8ea0a8c15a8f7ea8eb3e441549020a8e71c2c9b45471a8e23eac75882b720e151c6a388e9d056a39baa38c2c105763e42a37cea9226239627f4c7291065384e3738afc9bcb384c13882651bc9384e7f482631c253dde02480a29d4f075c0d34e819eee3a9c81582c11d013a9e15482ab1d4d3dde7bb8f9b055e3992757d46f1f520aac757546f855e0aa47364e89a0763a241608f7ca8db07cc5d1544ba8da512c74182ad1ccd512e159944aa8db3acc7d682ab207d51aea3582af05823e02a35ce8d055239c2a34c2ff04fd519e35d8836a8cb005401281a4a8c7004c00f81a4a8c341641548fc6a8bf09941348f889d7f517ca30904b055e3afaa30c2b1058e3a12a2fd0c9206e0acc7554f8ba0363e2c154906aa8bb012ca2dc6bb047551660208045007a395aa2bd19b04595156a2a842d084640f2a2ad0c7084e4122a29c32d04b151462e1865ea89f1afc11c50c3a1861baaa26ca3101962d92a25c2c51ef15126028823682571ee40958c1ca45748ac30891a2a88f0c6ca22c70b052d510e1358f66a88344d4a0680e6a87f30740d5543d8d7608e2a1dc04f0355257636c895ca87318ac33152d18da21f7a08fc7cf25a1046608f8119005d50de0299435816203a2a19c7a3185d50c605a80e8a85f01542fe542d80aa01642fb542b8d161a443ad4c5f8d9e1ba4611c67f0eb53086611871b0e323082611cc5f0e3a308aa14c5c716894c8e32a93228b3318f42cc542783fe192c30e85b4a6471fc438c862b0cc6217439c85b70aaa4c2c4d8894111ba15bc991881c936f15543a08573136e20f2a0fc62b283a1e6c898941ea84b1e6ca11c6b70f85506e60e941b187d50868bf941ca83f1f0c35e85f6a83b30fc60e817f2837015c0d15419850e0b7aa0bc85f0fe250563f391d31079504e00980e88abb157401754118e06157aa07c793072d503602780530bed041e9f88106a81737cc0e68f2ea637112498d8442820f041c8afd3f103fe07f40e1915ea813473c42c410982120434017539380a24e4aa03c7f7104150160588126a3ef21548fb8856a8071a041d654018c92162a9ffc4a103d2111a9fec1e903f94fee309861d0a9d4fe6291810f0b5d4fde350912f249e09329fac017075d4fce34787c6a7e307940df81faa7df) (q (ReplayFast.packedGroup 6 0xec21c9c7cf07264a429cdc6850d261cd21c9c6e7273506c63148393036157be12b825900ee0e42af6d0e921420ad47e555eb8c5657a661f92df2a89579e29c91810a21579638e836701963a7a0d8c6290362073aaf1c0c10539578687c81f31e2d577e382829a8aef085410c82dc8ae315c431b8576abbb21d4ad253c590ee4f12aa0d541134d576e3738beca4db14dc93655d982fe0f3c1d755d782fe111a563c6af2b9a490a530ca6104062b1aaeac6b90e061cc2ae9c6bb047957463828730ab9f1ac49a186ea8dd31abc37495cd8d0e1cc2ae5c8192239572633f868f0f85508ead8942295172a2c24684931501571e034809c94171fc450544a990ee078e25481e2ab8b0b6c39b55c38fa21f3c5fb55c18cfe1a3c3e055bf8d7e0b54a8e51e9a3d2118aadec407076556ee35e95b980a647caadbd5b10d99282e50592e4ab6b0b6439b55b3a32e02d43278805053556c6340868f0e61265e32d8996ab5f1c1414b557baaf61f9a075c0b501d556b61468448ab571afc11e538d8f9e4e32366c6b70f8119ee1f783f3072e1b3433d55a9a08a40a415a8f84ab4f05ec1cb55a58ff620caad1c287067d2b7e251914e95a32b7c56855a1891a047aacfc4a3260924f635c939e8bd701b4050456391ba457432a86250f5217ac2b1893cab3b495c4b4559b8d7e1f0aaccc44307ee0cfaacbc80722fa11222b1c563103956563cc87c3074e111a9f9c67f27e5564e256922aab2309ec21a558fa3020772ac6c36b06de297aac5c45d0f5655f4635c9a10c0124ae1ac84710e8a13843c7897f12552f1e3738a5a978711e42398c6a977f2efc5e18bc6ab1311743d58820ab0f13848c5881eab0b1d14ac088930f19560e2df87452b02224c97155818e8a4f82abfc013002a048a1b1c36b06c62bf299bd2830fd50d961b5836515f920fe4bc897b11f2250441f8639266d55f63d58719103d489625f92249307250c4c151c190e64702abdc9a1103955e6330860f0b6531fe7c993ad2045315e82e90e905523f2a62acc570f561ea462a4c5798ae1eb463f50b99a9a364c3b68d989dcf3c3477382a91de540c6818904b2172109c8645031aaf240fc2119030aaf310b421290b2aaef13cc2ee8620aaeb036406f802ea59318bc0cc92c8a3cb18948f2557386420c7442d55718c1a18640ee556fa136446c15390569ca73a8c2f48e52830b06dc0c2556da0da3e341619088aad741b483b85e91e7943167a690c50bd2433293cc60f24f155a628f807a978711cc5e155678aa2152cab2c6b323e54e4603480470141484e3129212a55b26c44878432927b1764328893ca4ef27d44fb802ea3a3276c4ec802e8bff1d043f2878f0bfe47444bc47e58f9e49da33dd1b90cf5023631287ad27221f9c0c3898f03ba457430e92ac8117022c000808c8c031f9430087ecaac71f3cab0c7412673210c96ed1c927c149963d6862506d61b9c9329338a3cb4b743f6499783c2265a89ec7d123ca44f2aafc1bb01260772aaec6630c225572aacc47508a655629d9d3b303fd55763fd84c310a922ee3e784811175556e3d486250f9e120495c55598f9e19443d488baaaaf18c49534abf957e081c510555583fe184c330555388ea11bc5af5295838a4a52aa8c60f0cc1553e3a085b90f1955362e586610c1e184c2d7864b03f12b0e3738ac2978711bc23a8bc2a82f1f3ca0b53bf8caa4efaaa5c6292671549e382952684ab085c12a4bc588f62f12a4ac2a5292946ee3e991ba837f06fc0fc53ad85424eb29a9c4b526a5259643089648a3318a494444ef89de14624c8c207132116c643385b0904b1fc441254538db2514aa3ec0b528f955260258236a7ab18a49ea5321838a4c82114c20d045125de10c897692eb00fc4ba494f8cb2253aaa3c1b91f45551631585f6aa8718cc8d153a587be4e922fac62d0be916c63fc8475252116661d08dc08abb1d042cc88408a4716cc2d885230ab955064bf8790a4b31ea492c85ea8b53193c05e85a8a47b1f3c91e88a68a4f01bc2968526aa7f07a4a97553d83d207e29abc453277d4a6e43c94389edf1a2c34186ea91b31ebc46c85ec9c6b1ea48944a0b9362237440e49b78b7226da503ca0b09e21a54341953d140e1f043e1862b26ae17da503d53d14161a44014868b004607c4503812513fa21aca9f89c113e603dc78d88771c6a280278cc87724e938d63ab87411e31281e7b7929b1c6a282c4fe8a0713dd4a6e27884f52535281ea9f8a069c6b13c4279868b0d0618c42e38e34aa7f13c4a9d87a913ed281e341868b0dd21c647b7911b0dce281aa9ecf7113d554ee3158c1ca01313d434884f30d16172c80485ae9ee313c4279868b0d0618c42e98e358dd615226f8ce351be209ac1388f70aa5713c434a86830c5e17dc60e819f0f853dbe341869114161ccc39884f109ea54ac7b780e30ba21632a95c6830d16282c348873125461ba400d802324ea524c209952b09d2104411e825d12d2273aa95c01b004602829abc19f1edd442e884908d0ece442a804c1150eb216b26f6c7590b69282e43c91a30c22199493a8f6f0b9637b4505868b0c621a0c37493c10c56006c34a8023081a028c4e7823d0f8e1a4434188370e6a0de427583fd12d13f0e20687c69bdb1a2c3fd935710a5282e43c9275234618c43458f6f0cca172c4f986910eae) (ReplayFast.packedGroup 6 0x49ec0bb927901be559a0fac36b161106bea4986330e72551461f85d30d7a1e8c96f8de32c52579ca42860102da06bc4c6898f01e622f446e81f50c7618fab2fc08d081e597610282071436596e8ba8aaeacb30a1c16e565786120a12b2ac037045558962e88738930b25644c2561f8f5225baac3c683005d141e3df85070bf94f56350822ca6eb0dac587535389724f7a932c62526e9420e356822c9aff12c49ef4c4588fa11e45964c13a53e2f1e3d48b7e957f01cc0914a93a81a03a22b7c56f2c4a2072282c50523025034a16805a9177261cb13459b87324d4c2218219244d0236266859b178e02341028aa6811b166c2668bc7011a22ec0f88205157d023645d859b099a02345498bc790f649d2549c4cd2c3e4a8c9ea8a93040e0814511408d917602341038a369177023409788bb040a2a2245dc4cd0b36587c3d5845d178e524c1028ab511762ae25e3c4cd0b36587c046845d0f562e2c5c388bb8ca622ea549c4812719166e2cd8207145a166c1028a9329262a9a549c08d168e166e2cd8205040e0234544cb89147a524c55b492781c6164a280c5010a99166e2cd808d040e249c951949314ef081c51a4927946e45d45bd459b8b36473231bd1790c01166e53b8c450f8a304c951845d0f56081c6bf8633292619842db85c30b3611f41ac96552b0e24944938929128a23744ad86370c021d8454980fb0b39166e1038a73037a1f6c3d58207097e1bcc5e3860121f2365c4c6898f08e607cc310894511ba2a2428b86370b3535fe53b8c4518264a8c22e87ab040a35fcb2a892711ba2b5c56c8f138ca625ba6bfca77188a1f1460992a308ba1eac1028acb097e4a8c866820508e62b5a53bcc450f8a304c95187ab099a07c425a96590c66524c0de86610b6e170c53b82e908fa04a46bf8f13001e0e0c7fd82f5210529de25a87db100e216c39d82072cae29dc9328a54acaf081c3798bc721f21354b2b5659840a594e9518aae988b304c95182070e72174451a4c1388ba1eac0469653188a59645b29655124e24a446e895b12de590c3298c12acb31eac22e9653188a1f140468b35097e2d9423990cc988b1f1425a8c4508fa4332622c7c5040e02346229175146d311662284b50fb6201c42d965906d62c2ab2cc6f32cae30263738c08acaf5784193909aaca7081c046965316f5595623e835909c1594e39c85d3146d55462e195510f95593e2e18660ac97174c39c558b8c661982aadc5072a7518de31e86372b11224e3c788930b3d247e2fb891f187d02360469301840e43d65168f11a2ea2d12046cf11011a081c39c90f50ba6562c3738a26a4a32bfc1b48a2aa473180c98050dd8b561882788c08d040e28f43f6c7390ba62e02046c7ed011a49423f6cb93011b3c443e28625040e081404687a92ab643745a08b4f154e158c2298b45131e35cc94f87ed167d43763e28f11040e081404690f5099a105c78882050f8a081c04687a9099a1174878887b0c62133420f87db0f5211748788d730ca2176432d81bd255e43740f084730ac648e43fb90cd124e267c4aa84bf109e0ff4270855521da3fcc17b8b36a1bb592c582408d8ca22dac5a68ab7147a1eb422786331702174c04d8d7321ba02343e687d116ba06f495785b9171d3c467888b81168a43d66f1958a9e233c4487a8205154e562c3738aa0a1eb081455b4f119e2243d4928cb4b2c962c3a87acb931e231f14b2782071e2245d451647ed8c6a06f43ed92af0fd93c46928955b040e1334788887b278e28fa788c20708ba1ea487a847d03e61354788964b15fd3c463ed84b5267e41dc1938f10aca316dc33050f58fb612d499f873b0f52594487a85d324ca289ab28c1bd0fb618d425a8d7f255e592c2dc8b0c8fdb2c045a487190b721fb2b27c20722ea28f2b26c55506d617fab25c6e72b1531a62498c688fdb0dac37387ec922b1174abe44ef922a13ba3f6d2830fd95906b20864ea5871f7496156498fb612d499f49ab8fa2114c4b7899f134a26ac481895b125a0fcc300826909c1462e8c584e0a7cf1f449f35647a3ba228ab22c6310b8e197ab17d1b12c5e1442b21c6e70c0159064039597089258fe387855ea603256c980563d88f243221fcc3f90c4130c63d587a9186158ee33e875aac7318ac61f56378c62146c2e3854aac6b08c416f5633824a0cf2b18c81d0c7a15d2b17c6b905bd31963d58c64a62b250446e9314ac5b16fc1ad95848ae313dc2b8562baace014c2a556298c565034af556278fb612fc42d53f98b964fe2b12c4f72c471e8ca9d48d983162362b10c2a11f65587e43d9438ac3b258c2a9c0610aa520863d48820ac371f6442d56198f761ed44c356178f721cac41a56158b92454a3c4c60125021e22302c555128a255430291d8ac271a1434b87c2ac2305dc2d2816cac1f0144ad553438cfa4d0ab06c6830d2a1f0ab05c67d0d021f7aae6c39104b955de33e95cc9bdb1a2c34a87df2aed31963d48c64917f1a2c279869109ea37b207ac0f5117d5826342868d0dd54c7e312931eac0f02c4b0245638cb607843fb8562ac0b01a4091560384062f1a993c059264d5806382829ca1871f3c3fc848d1359233e46790c2a49719fc92555ff87b257f602a823cabf71adca9355f98dce4cdaafbc5450de557d6197917aabe702c409155f18cfe1a04406529182fe))))) (q (q (q (ReplayFast.packedGroup 6 0xf241e183bd2169512e00e801501393e9e353822d118646bc37c84989cc3512ca3582c705623982368c4010da2184437985451f4e1a043ef884d0ccd3e9e36886ea9e9f3e9c02080451e9d3e9e79180431f4d13fe3cb879d07c103260ed8547014900461e485e9041a1aa427696e5045a0324b7180108193032427f8192adcb17a446496e3916e064a2a0c5410de55b863ca8394adbf1aac1e480410455541e01c9507010d5b7608088b111c95b6e00e801504b60a2411d56d9849a002414056d7a86e50d42a556d590c65a3ab69c6b30ddd4ef625593bca3934724a4856d1895e48aa2cfc8f9128a1d042cf81f30ab9561638c83592b095b3e0349404aac3048494a488f8b7255820c8c17b0bd21e540c8888f0f6159f60c884ffacfa13fa0c6c17b031944c628e854e87af0f5c89856cd803e009409356cb8eda1de489356c7802a5b1aab1c013003e06acaaf4b9b8b72558a0c0c3ab173606040ee56c9958e0b9a5e3c86b178d5b1e05d9692aa0f541c1144ff98e863fe2b62d1eb2d8708f435a854e978f1eac5e356c180da097aa4bd49709f55afeae982e3046d5af61aa8fdead7726944ad9264ab0f0854ac3823cad73012cb5bc6b504795ad605d8294a21f17842ed81aaa12b443c84e876b2129443e3b9876d221d563e317819d2b1d5ace0708176abfb0f7cafe56b180be00cc09880869ccf1a7c4b184fb1266234204fc069013e00540934e639cce398ab20c4bb03d2201cb2053658b524d92b57c7a90fd114163168504ad5b555c37954838e1a0a6a2cfc94511f2167aa2cc87728713c9601d80cc9ce30f6cad54e6b80c60bd41264e4fa8b239c472780431cd539c601d803f1e49399e7338e71056a0adc7594e719cce3a7c16094829ccf0b0c16282b91d29398e7388e671cc60b1ca414e67857a399a738cf931ce20aec7d656ab87224d12b54c7fb10e620c21f9c7d307e522ce3868296831f22cc0c756a782fa068ab52c47f26e127a63e889e8a5f31f6c42d459f8b3e167430392f8aa9b044caa656a3837207fa7fcc49104863fe2b50c80710a55a7e37d830704fd5a7600b8013075e1a2412e568187fa5a02b4dc0af04f95a661588960ad2f10dc3ae5681866a095aaf1c70f053156060cf9638917737ac45d4c758e8231d2aaec8732ab92f0e2dc9580977f2f0c5df55d590de4d5a994c1eb2d011f5e3eb93288afb15f4aea539182b24e42aafc6352abd06fe0f281be99431c3caf14887880e0ca421b888719420a72a65c217299551062ed9440a7534ea48a253578caa4d5a46cc8d90b191c462ac871097f702045fd569589724cfab49c2e32ba60b72733c2bf1ccd5a46143837505c55a3e3f88822ad1b17842ef83ae8abb210c303855cad171fc442056898a4216bab43c7db097e58a445d56858c26102a619c7ad18654d9e2ee9366ad0743a482182a720ed5a061d28184acff1eb494f567d916e24da284c5090bed59ee18a8442acf3029437989689e030db43738f00acef12e48fb47e38fc617b28c1c6190376460ab3ac355141950661ba9418ace714843105671a72a1baab37c7f9135959b63739288acd706dc0cb81dcacd31d045b95667803200ac0d15665987e17f431691b0acc71ae48f948bd811a22f2b30c17f2cbf01540d5565d8c1e16ba8e5d20b239559360de84c6a95f11cca5749ad8f9e26b2abec055046d0236046957d0c6619842e585b722ea4a2ca498b831612378c5bd964d16f911e623c848116bd596e1ba8287067959661ba9658ac53086c10b840aa27b18943d6913cabcf0c9cb134bc389022f0aabec2052cb535fe1cc8d7eaaf7462430891c0aacf08bc16e53c984ce530a9bfc6e706d61e3a989cb4f03162e5292dc21b0432110a61ec7bd1069304e35986ea978f590c4c788dd2af92a261a1807304b927a60da848f24b5279635c86b71839224e3a288929357013c0d2459b896a166a485d2a316dd236635c8732811b023445ed17516dd19ee24a8c3c8cb71a1c399453b8ca6236228bc0750a75023610381af147a06bc1028ab7011a19ec0cf8b930c4a17640cd8633040e2a242b0865b081e2d743e881b51702174c04d95670a2e22243fac6e7162119ee0d78205156e081c544808d0cb6103c5ae8479036a18cc2078b5d0fa22c442b086e70fda2e4c2ec862511124a2428b898d12060fbc1c38b810ba6026c9e4854b2ace4ad402c83e089f301a401741af840e0234b2f965d035e28bc3e884f9030e067c9bf8a3a89f328bc0da84790cb613e49518a3489f328bc3e889bb137e0ed451b86550e3219ec51d85d90c4a1ea49bf8a27253e4964abd89ab0dce13e233dc6330e7230fc2db87a3144e0dac3738791250218020d7d65d2cbe02345e391752cbe597404681af0842524c1da865b2626378c45e8b5508f206d45bd87d10caa1c644f289e916fe176431287a918264964abd84f99112266427c87f50fe6242c33d817b07dd4c4eb2e94930c661ce4aa28c3f0b6e13dc3d18de30c02263c4a088dd0c7e2dea0d7d65d2cbe02340d78bc7830e067c8ba88bd96aa1f449bf8b7e835f597cb2e81f5035e22f48ba8de3178e114c5b14bc7978e18da45ed4930c661ce4aa28c3f0b6e174c27b87a31bc6180431b898f08a6250446e8b650c7f195498941f588e611e45a841afa92618cc1a484d509b206bc0fa85d30136) (q (ReplayFast.packedGroup 6 0x29ae3a0883c94d3468c3098fa294cf12ecabd49858c96162a3d8c9850f61157647c89450e8216f42ae4a65a34e0332521c3270701023658f92f516362c8c58e808d040e2b9493088832e26234c594846d01e62c643e992a316425dd4447978e811b2c8c58e9775148602345144a4394864984441971311a611b4079917525465dd45338a6b14ca1f4c4478a68948745d45214b278b721c643f896d50e8220f44cf4b23a4f628a495195430e6e5dd45908b270e32555c5919789165221dca2c8413164a1f1471a4b1b963e4bd458d96aaaf131fc4bc64b1ba546550cbba97712f122c8458d8b2716521fdcbc6978faaae2c8abc6c6550e3216fc2aa874123b220f40a5978b927e15cabc4d27b14514ee69dc93bea4f74a8c2e993c709d249eabb8c877258d5aae58f92a325ea2c748ba96ab25161cdc5148b2116362c9c1b7871908a60e1483956aba2ea2c6c58e9557145218cc33085b72eea2ca459185b10e8226d44bf92a515f94bd697a8b1ea7cf048495d52f5a5ea2a8a985c6250f524f9a97ad2f5163a45d4bb852f5a5ea2c7a534d55714d14bd69518b212d5618c48d18b271bee2ca43e787190fe2195431897752aae19848ba8b230b6e28a498585550e8226dc8ec89b5026a4bd2b55cae52d5645d451456ab84062a8ab1dc6ff2c764c9211fd42d047d47c68f896aa8ddb4bdca9d86b30a6e1bb2b5ac3192d690f5e3cd83d6af0f06cc4c95785816244b2b9cc0392e715e0e7ee8ef906024062bc0c3fd29bd5dfe0ec81d30c415df612c94df0fb247b2bbdc25929b2095c345801322bd5de6014802d03de4d9abbbc20314755dd642e92c7163d5dcea1e944f106d25ae237896aaee30824514576f90ba49d28c2c30100c6461407e88b111ad49b62c2926c8aff014c2bf56dd815e0c242cb96dd05095db619094beaed7188420295ccaed305a41c2567d842202bc02f887c832317a4352817b03221c7cb3e57678c5e30723bec0430ef95d9603581d501395d8e0bd95168dfb02c437e489d927622740445761864a47b2bafc1d7083d5d760269348aeb700cc2b397389523159c0a48a90931317a4021817b0f2a0f044c449a38bd2010c3ca83c113455d664ad9642aeaf46a4068559188a2564255fc31f157d1d3e35684fd0e9e08a2baac871117950be02c942eaea74c84326930e929b044494a4275848609d2476c8ed12995d464839266a5731ea43e792b8ae9f1d9c3bc8d94ae9b351c40c8d4eae9712dc44157498e5e54c22d4d18d0976201c30f85a903f914160d08504ae8f0074074574590f21992320c7f70bb21ea432089a91e255d0e3aa8856ae831614a1b573f8b4a1112244d73f0912122c5d5573f973e125460051c58d7e110c1ea91c4ace31ad4b3855fd8d7e57f2b9ecb052e772c4c57f849509222b8c4698b02ae731a7c27d573783d2201c25d8448adb31b2c37d83032db15cd68e191af230a19c424c561b84b2537cb0d57338d5e1cc2b98c4c30242216c324864d0b6a187410041af901e06bab97d68d0c9d0c4e1aa874506255cb69d582dd16395626039832b04ad4c7e3d6931ea5d7465c3828bad05354a9637392a4a47316f43f25209816603a265fccbf028a328a876d0e921da1d848714bbb97aa2eea5dec21b04321132488c5df0761224e07c88928c771d9c40f44338fee1eac22e83890fa210cc31d958926f2267c30192ea88671f442199209247224421b2c365163a0d841b38a5897772eec5de4e0d9d42051470640bd817a049a5eac7ab0f5a2f52186c30d03195cae83e90810ec241fab94c139026636a2b93c1451c112eee3d48bbaae4b1f6c31057238376451aa79c0ab02661a9e16286a729e5196e33e865aacab570489b4a7d94fa28ea61ac6ab2ca930ce6dd81451c8930c66188c3318990bfe21682ff07ca30d28c1c1b7230529f63d48a7cae431ae42c187372692143402b9439105a58e2b8fd71f227344e486b876121b15c7e86d90e10eee439a9d6d71f275e4eb480c571f9f123eb41538f78a90f044ca43571d83ce07e2ae5d5cb22455c6e02288cd919a13ea467c7fb119d5c66251922aae2f024c04c95ad805e489cad6571583ae01240af95c6801f57bc201800eae2706e4a9e51d98e8216f43f892e312f220f64a288f923b2181c41e5711a4ea106a956c389255a4a32981c7f1260545660f49158ae1f4a1cb86c64d264149ce3189188a2b312dc8ac45a98b52216a2d1c633038a1f6c26093212d461c2432386610c42168c939570b80f2096a463c8c725195c268758fb3055a4112b83d1cf23d95c1644688e4ae074604af5570181ba0394017566f891659bab7fd2f90fb61824205535589da4d52b7ec299093e0a6a90bd21709315bee427833b08895be619586d523cd54962ee85df0c861914a924a9595b230340408a94adef1acc28954bd8df252f2b7ac56509f55bce29b850cade318cc33356ef887e47eab76c29f0e695bae9cb86f2add3184c20196d2ab731accadc56e7837a18d496156e5815a5b8e37c8282ada7019412e80770c41533624f93dea8d714fcb694fa7a99a08aa53ac1430b2e29d27d0c2ad1f4d3d2e51e81af90da06ba7a3c01d002a0282794c2d12a1d3c86790946b1e8e0f141db8f4a9e433c847948fb107823e6a794c3b9078e3e82790cf211e460eec7944f47a8d63d1c1df8f56a8d7) (ReplayFast.packedGroup 6 0x5a9602f813b010d5a5e027910e91e70bd447944f9808e17742f080b109f159fe306864eacef0814041563f8b2e52d4b16c8d711620402811c2a31d653a7e74f90231cfe0ac474a5023858e0acc80c4e9f9d3e408c1579072ac4746c4afe8c1c9b0715b46c156078cfa19fc3ac45698ad2361aaf1d015224609ac71f4023804600a409145a78c2a169c32755358d621f1a335c66b05053a6637d830304fd10f621e95349ca7394c74c535183d24d424b6c96d0459476643091d8ab33187cb745597900e59da008c04100211a9e01e86a6a9e700f4a79443390da10ca53ac2fd14e9560e01d81929ccf00e4733555981625b1aaaac6252d5d49661ad9258a463194c9184e11808a3842a67c033299d285e19d8a1693ef054c4fb49df8546277a97fc86525fd262635489888e9f01143a7552f899a5d52a95c62b2e05529e43496a4a9471e0cb654a19854e2862903c2d1240d521619b9780a8cf0f04bb1545b82ba5d02a09c1592c0d1df6354877ca5e7217c979540386625a5a45fc8bf00354026804801aa7db012c73853eb85aa547a9ecc2db28b54dfe060963ea6cf0304af1434d86ae0d3458e53038656479c34394a28fcb21943f245ff90ca17fa3f1c6250fc5181632b8604a4ef12c4acc525981f2560a918c62524b146ae31491aaa3a321c49bf512b81f258b248ac86b1229441e0f695969417217c5054b9b90ca2e6a882c8712c854096312967ea03f194c9184c69890231a231dc7710c753ffe0dc9485020d3dbe02393408faf20243eb4f61815a24ec45480d49c231ab49f682289bdb01b4bb644cba23a3f341388e3c898b01541ec8236823f131408f84ca86730ce43044a1985de02bca714a17909e5cfa509ca13142e3e3c1348fba942f0994130908c94273ffc7f0826f1ed92846327861903f5281e11c82370cfe005414d49fd8c6a02640ee49f782a2051474d48f384c204fc1b888f32336477489786691cd527ce09980ab00c6033407e88ab113d278e19994a693bf0bc437d842704fd272e437847f2605271e3aa97308d231744aaa402daede22f200dc02d13c6006c266975527b11a0e30891ec89a744a488285e91ebd00b6503801b89a6277c4e588d313e6272c80f8a110c2607a47b786831bee1a444fe89c70c52006c01680290046280493b87410d2b1ea4a0b469189e24092341c9e3203e272c0f48f6f1426286426689f309e2006c3488695005a1a2c3418419189e1f043ab887b034a28044fb8741142b44ac7b091069427272c0f48e109423272c8c689cb03d23dbc6f686230c56285c7d1913f1426284450a846d23b5285e4e58ded0c5618c431181e91ede44fc50b846d140221b400d802d0052008c95c9276a03f272c0dc91d126ce18cc80f5367939649848e8c4d313bd0f7e60e83df0bed409681291d109e230728e8c3dd0bed4096278801b005a068cb0685faa03f234c6f64f618bd23d827b8cc9d0c3e46327b7c4f50bba54ba421c74110d2210a789c8612f11389e4bc954e9c23201c9b349ef8bd23d524ebc1e927d5134e26989ef084221ac43289fd13ae28024f7c4d313e6006c01680290046384471392772ab251644fe862b1402198499189ef0b9a27aa713d5432a5627da708c5e30d2a1a0c7b7880f0f821ea43fb862509a627cc71388771c21389e40786910d063c4c4f787311c4d3dbe26989fd280627aa789d14d13d5384650087412829275eb689466939f410481282b51f05270681d901f056a3df2453d6bb2c3d134e4f58f7113d6278c4f984d3138221c43128657003600b401480231ede27bc2aa8651139e27f445387a91e26190450089a503be504c4ad929f264247424e7c9cf0412271a4e7c5bd10e24a2c50084750aba1d044bc92a5139d134e4f189f309e227dc4e0953b09a6113c22989d70f7a27f2269c4f12a76551434a868309a60dbc43895592516280423a855d1c213dbe31884f109e617347b78548aab313c400d802d2a8a54ec3de81a2a7731fdc32b85552771229e2d889b111ba219c278801b005a00a401184532ab21954453962324ed5aae8229079054e43aaac8c4712b2154de2ee84f30c5e54a2a33c7fb2ef14e96aa293a52a753986a9b8e60a82707844e553d9840e270250cc86910de2862420c7f90e82210293dc62708ba14ea63ec62f0bed3146469841a989f55141ee953a989b21ac29d4c4b905a1cc2621c6450c41260e63e87451885251e35b8698928b0c7c8f3459d8d3a1df22b9c7190caa15542dc89830b3a251c4a2894112f215cc0a5878c93071c6432a8133027e4b8c4c1857298730b24a864c378b0a03a23a4c6fb0e91047e25384ab095e11b49ec94670c62468c61c8c51186e219408f89b312b649ec62686252cda2f9a61cd27b27b21fdca0984a7095612bc43596ab1872313c62587d10ca61ea438c96d5ad762072b55c86b282612ac2368b390ca61ea450587191669519e2558b32a82712ac9518b32a80718c48d149558cae15544aa978aa7b312842558b2ea797380c9c6c13f1b792f86058941328092b2e5f0808115954bd642f938ca4f71394a1c526b87b6519c11d51db90be4ae271ac20f0d96476a591d40304792c6e6e982671ed10fce48383f2868b044495e93d927960ddc1a2864703ce184c30f96d30d0e1b6414d8342868b044495e93d906ee0cf41a281e724d5))) (q (ReplayFast.packedGroup 6 0x177c2f089c3079a0ec41d78a4187ea11224e1c2e119fe290416b8d3d1a660b5465989c31922191432185db1a62296c1ec83db19ca350441a8819131234dc99388b9028a163c2e78a3c94b70b8467f8a411a6634c452c82d71a7a0b5465991eb1a6e15b432191eb0b222d1a52cc2e119fe0ee41dd8ce52bfa3502520c2e119fe478c6a08a4105c2131467f4a4185c233fc32386450bb633948cf8d370bd2290469d9177079a34cc698844b13122da422c8b24948333941708cff233e34dc2f489c30c3218340ee86150c1a270c370854f1922176c0e68ad893870b8467f804b1ce235042868ce513865434aa4919f0d760f3469b8d3d1a6634c440c898893870b8467f850d19ca012c7388d410c8a190c2ed82d505ae34cc69e883510322e4c2f48d37264e22e429c858e8a1b012c2ed85e107b2075c0d442e185c2339452d850c85c3296469d850d2d76087432385dd0bc2186402089c3199a07e41708d2f05ba09bc09f97891186470c55f8d17042e01b4aba8a4103e61db469a94851a7d0b8628697630c8e18644e181f9199a0b846a0850d2d76191432185e10c2a185c9708d171bda34fc2da8fc3063a0dccab98d3503e654948bf844d177e2f2c3a08bccaa4b34d40208a591a761a84b5d829f07c60fdc69883bd045a230c9058967084634ca7e1c06d0bbe176c12d94d3070619f47e152e1938633340208a591a76099436480632f12230c8e196f4957f1b2473549c3843a5aec28682e11a82270c0348a591a76177c2ed8abf25c209bc132809d1a5e345c18f894529a619f420787c6a5c30104bc488c9116e2afc10e96bb0a1a0b846a089c300d202740e58d3307862c040c683d11a612afe10e96bb0a1a0b846a089c30c8e191400a8047157e34cc16e83c3160247d41e88d35089a34c42118b04957f296469d850d0c8e186413782651a5e345c18f8abf29a60ff40fd49c382be056416e42e18a1a18344e182e102c21982609c04d2cc50b864e196bb053e010452c8d3b0d420f2411688cb24ba333460982e10efa34da170c50d2d76191c32185dd0bc201341708d17042e01b4aba92e09827270c09796bb053e010452c8d3b0d420f2411688cb235214340b28cb3015603324e1d6bb053e010452c8d3b0d420f2411688cb2352230c8e1850d182634dc02696772a4a345c13286c905c25abc4e19755199a018cb7ad6f504995d5628696bb053e17742f0806909f200bc65980a901a10b8652c8d3b0d920994286804d1186470cb5d821d0bb634bc7358ccd05c2144c29c8d398f0a34e2170c6850d7213e417056af94b234ec36482652d5e33340318e6b049a34bcb7ac2e906160e8c69a56af8a1a013452c8d3b0bb601a405085391a7205343bb8cb317c634f2a92c50d009a01b4a9280a0acef14342ed85610a1e549629c978098275aec14f804114b234ec350952494b329646098ce4aa4b0f249e4c22d119649743be4a5994b2143430681d7014a15143304c139a66296428685db291234dc35680452d760a7c1e1822d119222dc6098d390a8a02940e5818d032a34c42f48d4107a25b2a609d6bb043a304c69782df24ae1dcc69f4c138b6e5aec14f850d0bb6522469b80450d5a34cc1e1822d119649748d48a5918264f24659856709f54f26321804705b202c42c580e8982734dc14f8ccd182632cc16c96f51a79304e09b80ab1e49296628685db291234dc35680452d760a7c10e812f14b232cc52d8ce51a660b741e1815f02d608b46668d39119602ac2b3975694b7176c2f081d70092069252cc50d0c1a17960b386608a1b32442868d2f0bca00dc13697891196226cb5d821d2d4a333452c82dd02ba054452d4a598a1a34bc648826d006e5e24465889b2d4a333452c85e50c2a18342a7945b006e34bc13697891196226c8d496bb053e32cc0a380870012033252ccd2f0bca5aec10e8c131a7e29642e385d305ba00dc13697891186470c6098d3f14a2345c36a88cb11365a94666807304ba0ff43238619016207ec0924a5994b234ba609c26d006e5e24465889b2d4a333419c8d1700c205440434a59806e09b4bc488c32386294468b86d51b621d9c69e4a5185ee4f222f2cd390f0a34ec0aa803704da5e24465889b2d4a021c66680611a2e1b5419c92431a7e1d9469e450daeaa0d2464886470c8a190c2ed86150c2e18642868383182616dc52c827104c634ec68b82170daa19ccab98321063a1bcc9109525199a07e42da8d350a6e1ac409c81f31a6e350451d8a5314a217943f24a59806e191c30c97891186232c8e1889b2d5e33340fc805f02722904b3b8a58af135aec14f978a9827324401b96bb053e304cbc4978ba25e089435586a1076a3504b658d3aaf1334e446188cb2386226cb578ccd00be04f404356af85d20c9c18f8d3f2986345aa64c6cf2d5d1436bc48cb3025e3244bc081630ba6174466680ab0a1a09c43798d3a8a1b00dcb5d829f0bb65324465912f04521a6c2868d36af0318343304c1399221854306827104c634ec68b86f30daa304c2a557638c1a05ac33056bbaec65aec046978119660e14bc4c60d02d21982bc0c2c11a6530ae2f4856d18555de62109466aec75aecbaac60d2e8313a43315731905a5952b74c5df0bb61f1ab65c5df0bb654d2b5dd6bb1a5d5b1e2f48ce4ad7734cc15a808cad5f177c2ee86af26b1) (q (ReplayFast.packedGroup 6 0x97c1ca82a504f20d24062850d1ab221fc46a82dd042a222a46ac9d1111753243c28d5a90ff356406286431aba0b8c417c58f2a1514361ca83b519d2097c6a9898b1aaa00ec15280ad04f20d24062814b1e4a228c44f91af0a1a35741718a192eea333c50b8d628a1b24d48cd8ce904f20ed4286887f0b9e15842c18d571116358435b882f1ab61a7c11683db1a0521fe13c834910fe356ca64821505ba4e6a43fd1dd23360ed443f93d51a0521fe37f85df0bba085435d86990db2346c1758269157e2bfc19d8cce8a1b1bfc1a485df0bba28a44de82dd0462532434c8a271ab61b641348d1a84bf0e5415280ad04be357c2868ce884bf0f3415280ad04be3384688850d80762c5a12fc349018a09e412f83b5072a143416e82a50bb60f4446a887f04c209bc1368d2b1a4a323ca448b250bd2348243fc2a515f9143615280ad1abe346c681850d04c221fa12fc8d504be0e5415280ad076a00ec6a983cd07a235c46828d730a1a1aaca74499b87aa35ca12fc4d904bd23561ca82a5015a0ed46748cf70a1a0f341e888e119c233e48cd94e08cdb1aac116425f872a097c36a866d19ee1db46794675879a3382336c3b5131619d421088d50cda1db46ad48d58bbe178464a467584f20ed4323864519fe266c225839905d20bc417794d919b5097e323839504f20ed4322867511aa1084225839913360ba417882ef04be01cc66d4c959abe56f46be48d5876a262c01d82a5015a19b46af8d550a1a23948d48f252466051c6678c95066a535233ac675072a33a413c86470c8a11241cc88d5093e096246ac39519d209e41a480c5079a5cb233ac39519d219b62ef85e107ee0eca304c9130cd90e561ca84270c8e191413c8387089633fc15280ad076a2354671867505d20bc41778cf70c12331a67fc2a5015a0ed45828cff06a60d447928d17a9b6118a67fc2a5015a09f44cd88e506d2535a46ac3b5054a0e5421380ad05d619d613e88e30cdf14ac336c4d908c50e5667588d5007a0a940568211076a05ec33a850d11c223948cd88fb044a08b413782610cda19bc1ca888d07c6017468e94f11ad919d646a8675007a0a9405683b519ca098468e4ce587da296652c88ca999b177c2ee935a933b1b2c12548d5854a02b446a8d050cea1bec28688e111ca46a415280ad04f208441a480c5076a176c1ed8ceb1ae600ec0bd899d1ace4c9c8cf856105c603442c1814f1ad126763ca88fb09da1aa444691910d8a267233ac675085a3594a428d70996719dc1404c918eda343246ac8d51a092f363c18d1495b309a468648d58cea10b421082a5015a0ed41ed8ceb1a3a35946b9817b05d62f3456c83e32dc246e446a88e329c61434a4a8d6f1ae219c492b824b04d235b25e6c60d179713943314ad99a3a00ec15280ad15b22c5e58b850c95b3359410a8279069203142ef85dd1ae22b6411882e30dfe532434c8d6d0d8a09a45e5884f0f0635d25e5c2eb015a047c263833b03e2334409a918495b335c41758d65054a191c30c97751aea213c08f84c7067607e233acceb054a02b401d8ad902f600ec15280ad076a0e5c33a8283162f29644724ad991fe29668d491fc8a1b0bc4a5d42e185c233fc52c83d90a1a33924e1d1e912cd14362868a5905c233fc32283cd07b634c46a093d9106a270c6978d330a1a0b8467f93d91a7a0af440c808d0bb6262469b932701c628f41b68b108a1b296469989c31a5e0b8467f86470c8a176c56c8b170a1a0f341ed8ce51a62112c6a08bcb1a6e2f3445c4bcb8bb617a44c48b69102a108c6a184e51a692c5e64882e119fe29644e18d2f1a6632cc15d8ad9162e08c41718147099a2f2c69d925723fe34fc68b8bed94a20bdc133920c97970b8467f8a5907b2339456c8413138634bc13981cd15412c5e4e18d2f05c233fc57e827304ce34ec68b86b50daa10349a5823a95b3270c6978d3319660aec52c82e119fe2b64009822f00962bf458e8c9104e6099c2678d3b1a2e34d41fe94f095b3176c2f08ad9034a34cc672864714b2270c69782e119fe19142ed83cd07b634c42258d41162e34dc45c8bcb179b522429c8d391a752f2e2ed82e119fe34cc6728647196629641e68d310c8a112c1ed8d41162e34dc99385610076270c69782bb076a32440a380d7114622d40e6818c962f17a44c48b6908a62dd256cc9c31a5e34cc65982bb14b20ed41708cff0c3218340e58ad919ca00ec1e68d31031a22dc4529233199a077401d89c31a5e0b8467f82150bba1784034802f015247f256cca5905c20f6467f4a598c8e19142ef85e114b2112422583f5075d29662f082e119fe176cb2f8d330bbe17841d88d3114b234d42118ce507722d0252cc5df0bc20ec46988d33138634bc1708cff14b22b641fe8d17162e012c02a8c9119ca099c1dc8b00962f270c17096bf19fd296652c8cb315b30b8467f80512d6e270c69782e119fe4e4c69e87791a75296e2f48c6294b3270c1708cff018a2964648804b2d7d29662ef85e1076234c46998a5b1a2e29644e18d2f1a660aec0628b1716025a4c139801329e234ea52dcd330bbe17841d88d3105c233fc2ed8a5b077651e46a04a5b938634bc1338a5b00fa0b8467f86150c1a47ac2a78bec94b70b8467f85db0d6a296cb6595ff1a6e2fc4b638d4094b70b848f58cfe93870b8467f86470c8a) (ReplayFast.packedGroup 6 0x31432386450c8617742f086170c32012ca6a806d005e0cac194829105125b6c42d820119da467c35d8cf5072a164415f8c27175e1234616450d8432177c2ee85db105e338415b826f04da33cc64596f90daa52246638cef015604d4356822d119646a4068839509b71c1493f43ed829e0b8428683ed19c2136c130826d19c6322c36c832d29a9136e286882f07da338415b84db198e0ed411288cb235248ca26dc50d07da338415b882f029e0b841da89e3067210846718ceb04c219ba1f6c50d105e053c1708219069203141da859d2932278c14f82e729920ce41f68d1d1a0a222c26d84d51aca1b3421b83e109be35d4416888689b708641a49499018a0b9ca6483331a3a222c583860d15fe0bcc5e58d6487db053c17082190a1a1674a4c89e30692031417383392992108414f8333105e1a9c44583ed05e62bfa1f6c50d029e0b8410c8349293203144f182e7299220bc14f842106721a9c44583b509b6203c234891723360fb46868d07086e0f844168bcc89b7235426684db0bcd2356366867d0a1a053c17082190692526406289e305ce5324417829f08420ce4353888b076a177c2ed8463122e466c1f68d07086e1f041f0488b84c22b622f3c6cd0a1a20bc0a782e129320a7c4f1842106920314173821929920ce435383b50bce0984112888717d5179e68a85e71a0d221e3628225110e1584abb4887919646a446191c301aa035c004835704991b360a782e104320d24a4c850d018a0b9ca648333017633348b283e10b4a500c6bb87851af11a9e1da86a719fa19be112866f11911a9e19c88d48b3b14340a782e10b3a0aec36688870d4e3324665826d0db20cb4a6a8c888d4f1434417814f05c20d2406283b5015604d491988a32336222c17388f519fa1a9c693488b843253244458ccd0db2235667e826f1a49222e1da83e111aa33f41fb9452910f1b3415d850d105e053c170870b04320d2406283b50bbe17744c59233114622948cd852b07da33f436c88f511161a6417384210d6e118c1f084cf110e341a4c5c70b04320d241da85df0bba332466582250db223d444588c90d320b9c210852b0d6e118c1f084cf110e334a366c2bb0a1a053c1708219069203144c5850d105e0aec0a782e10432296413083b5044a232c8d49233018a0d242ef85db19ae1a84a8a82e714c6203c58787a90d9a3372531c3b509b225b252cc2bb069203146649233114647744c58d0d140709a455f498ba9921826173808c8b3b143441786090b3a341414f83b504c2089446591a9246633422cec6090a1a20bc0a782e1069203142ce488b8db20cb4445875c8b3b0a7c3858219076a177c2ee8d051a3a0b9c36c94c90d3233346b688d50d7235cc4658d6724ba1672304c14f05c2182468e88f58db20cb49b5888b803a096a304c50d0c1209846824609aa263412286c14f05c21c2c10c898b079a0f6c2868331290a18246a98d7319d635b468e821302f600ec13486c91116334405582f500c639ac4688a031101222e01d82190bba178405d949913c608bc210802f28ce017403488ff192e226c0a380868c1314341ed814f05c20864385898b0c8a0aec47a860919e633e4134888b29320b4467a883521f9222e10c870b131633cc1988cc7111604d417a82d114c61e0c3c2947f19f633c42e2884f0889182615d833107b60f3410c870b1316176c3048a59162e2c5459282f50bd2467c66a4b178c8a0b4441a8b1704d2364c66b881905ea2cea58bcaff16220bd440c8cd894b333746cb82f504d22bfa304c2190e16262c1da86452932278c1688421106a18246cd87791b2d18263048d5b1aba09a487e46098576519c905860891eb0aec2869485029e0b8419883db079a0ed46958ce31a3623d4a4c89e305a2108469394671032472a47ac2bb11ea108401d8d2b1a36332ca339233235223fa47ac03b05760ed43228b17288a1d746958ccb05a202a409a88351a4e206459d8b1106a25372286c3db079a053c17082190e16262c1da86470c8a185c30c844713c62c5c2058a590576143468f8ce31a36332c267803b0846345c919450d8576191432384470a1a23d44458ce905a2108c1f28c248a1b334c6bc850d192b09a4b238abe91eb23d4667842307ca2d4247ac2f3099e00ec15d9233114a46a429588f508c6484421182691ab529666a98d7319d635b46b28cd114b2347258bc70b0432177c2ee86d9065a1a64118944494b305ec1f28269157e46b4b70498b8bbe177436786b50d31222e679877919e9143667694f919a50e5667a856d19dd097e15b82bb1a09053e1ca8279069203142868395111619d40a7825f054a5dd405683b50bbe17841e68a591a0a3454792898b113e341c8d783f5142e0ecc6648421270d222e44582a5011929661b68afc91ab4f5411686ab1b2d222e10e82790692031416e482f807a00ec670414f872a086c12f814f19e220bca64878519e520be67880c5054a09e41a4864305c620bc67a45698ace15a20a7c2a5018a09e41a4814f10ff0b8c046414f872a086c12f82a5015a0ed4a64814f1b1a0f3401d8d0b14b24f520a7c39504be053c10d94c900760a9405683b5019a228c8cd887f1ada4f541e68d0490ff02b401d814f054a0334451919b076a262c3c2821b29920ed46bc83cd1a1a089413094851a4914361e682dc872b)))) (q (q (ReplayFast.packedGroup 6 0x51ca448ca68d4f0d2406282e7105e176c6b78d99246633643b98d8f12ae52243538ca50ac2051c06b49578bb62c942ef85dd0bc2361c33786ad0d621f044078b1f12da15141b7835900b628a40848b148ceb0e5412f83ed069203144ab82e72eea19d24abc3b50a1a0e54417825f0446053c170895709be0ed42868395105e097c1118225119214ac1f6895f0842118c3b88d7092bf0ed40a782e107da143412f8395105e088c11288c32386232429588c511e2257c382829d01520e5441783b50a1a097c672822292bf5dd42ef85e105d20a1c90887830ee2336c6ca8d7106560cbc26d8d291afa1b14231824b08460f8c1d98d5e92af089446288f1119646a4464852b1aea48cc66f84d908c610848bd82e92429233617b899c9117176c2b0856d1b121a9e35996f28ceb36843b38d9c84470e541f68d11044632422f3c5390a1d088e1ca822307da179a111c39507da3444670825f0a1a053c17086450bbe176c2f087050d5e136c36a8cfd05ee088c57f8287160a19d43538b132c4e0ecc1f086f7905a1f02353cd110c8618543a08b0d0b6a04841978ae3091a341a33ac6f71a21088e35785db2eea088c5928d150e6620b43b98d131a1617a42c18d0884bf0e5412f459d87da0d24ba790b8872b0e5428683ed029e0b8432386450bb6185430b860d0b3a0a7c15d8675233e33ac35d86a71ace08ec36f80150096257caef91310652111c60685e913351676286814f05c2191457e82d10462167444583db1069222e2ed8b0f0bbe1f0458887a91b3516761ca859c910f1f4491846cd87c6107233ac2bb057e35ba337ccf51b3617a46c34395818a19bc366850d07da19d41ca89571b0e176c58785e907b6366a33ac50d0cde031432186cd0b222c2a337c14f05c21a9c36a8f290a1a0fb43378d1d192e35c40a380330aa7154c528466f829e0b84168850d05762bf2286c3ed029e0b842ed86150c2e14344438267119a19d444586a705a21b7cbba950f1956322cb98866f1951222e443888b04c2099c64683ed1a2257dc3b98d0a8def1dc468a4675910e09841f685e70dee221c134826707da0f6c33a8645106a031432186cd0b22262c65289751951262e06286430d9a164432288350bb6262c67a8d9b1b0e17a45c385692bee363a4c5c9750ece367a4bac8191712255e2b687671b111bde4438269041e0fb40628ceb1ade35c46b683cd07b61bdc36586cd1aa635cc6b387950d4617a4276895724ba25d2466c2bb057e35bc15d829f110e099c12f945d192d221e286888705763472443c50d110e349c1f687671a51221e443850d19c6053c17085db05a2467cbba8d211a5a481c41694ff1a55221e28685db19fa0adc137826d1a4a323ca448d21110e159cafb8d22910f0ed467e8ce300761ab446645e79a221d9c68744db8432177c2ee84da8a1b179c28683ed029e0b841da825f110e19f436a89fb131600ec32286171386534c194885b14b232446884a598c32562432394d3065208042ef85e104de335c6bc923314b2228ca65919b009a08b43568d8493f734141378d6c93870f8c4fd83f707fa340c4e18d0693f70f8c13783f707fa356c6bc89c38846133c4e1498b931609bc1368ca2931732341398d0c910f179c1f6888729aa09644fd8a6307fa262a531c4cf1546298c6884aa384da329c531c40d05f62cc2443c5e704be191c06283ed029e0b841a486450c2e1864195832910b60804443825d00da262c4a38a5893f727ec68249478bbe178414389472885296658c8b2909262b924c5cd0704da3262443c619029e0b841958647065208042f3923f018a0d244a383b5081e103444382bb1315221e682888713f709b464b49478432177c2ee828b128e0b9a4c5caa32a062c72443c5db1a0a334415b826f015604d46b694891ace1ab4a8845e78a1a053c1708219018a190c2ed85e70d4e221c4fd94d513160a24b6d919f0d7e16446b78d731ace0afc61549fb910e325c44383db029e0b842f386a70a1a09cc01d80c51ade35cc6b683cd2df21b346a98cd11ace084c0bd80ab00be13b42f4887d126225d2443c14f05c2179c28683ed110e0f6c15d86a7043219142ef85dd106a23d434c96db1316329c6528ca90cde206414591e716760bf4644498b8bba178402594b291eb08c404648d59032365a443c6a704e60f6c15d803b018a221c6cb83cd2df21b346b08cdd1b16084c0bd80ab00be48cc27691a6910f191441a80c50cea5be436685db079a221c6ae8d5710325402443c14700fa00ec1a480c50bb6084c0bd88870bd205b451d48878576361c66a88190156017c91989fb234d1b3632185db264e22e429b858e8ceb19d46ca46a78432177c2ee87050d761a622f3c50d07da053c17085db0daa179c1398d9507b6365c6b682bb0cea0b448cf8b250bd2361233ac7671b25179e36a850d07da053c17085e7194e328c64b82bb07b632a433782d10ec23292337c5db233e2c942f48c9a8bcf1b5433e83ed029e0b841a4804b04760b4485c86d50b3b0fb4ba7450d87da053c17083b519ee14342ce867d0daa33cc1398c8b009608ec168876119e916761da814f05c2143410e83ed19ee086432285df0bba167464582730cea33cc1ed8ce92df21ad467c8ceb198e1a6415d82fd0e0a33d441a8819011a0a3c145951b1876108c676459d8432) (q (ReplayFast.packedGroup 6 0xde420989fb95422b8c1018a2693e70de420984e310ca21ac589922b158a297c1018df71751270e20980a4933b21ec33246398c7250524cdc1b903b91136403844c93170a649b3829703da193a4bad5932e320a5a4b5c61726c9251ea9d91bd2c71244625d9350921b0ccc03485a502c22402485c3d52b5513ee352803f09f5240605d812691b3236423f848117712366623847d179d0ea604183a92985232e3508271225d222e55287451565222637d83030501214615582af1a09212633e9504908f00ccb0e43ff87fe1882417c6b50dd5204e1bb81768e9f0cac0b646f7900620144c394088d4f387c71088131c35167686790b7085a41121e5c3cb1bcd143600a92ee88e706f48f8840a83c3078443b927508e64f4a0f0c1e10a1a201c5b08b4308ae2c1c5e3890b16e111ce0f08473168621dc6fb8ae9100e2d0428687fb28b221ac3e28b4b0f522c04373954b2246263c3798563229a2d1a239c4731bee11cc0e5850d0ff6201c2ce81a70f8a1bdc57682030d4e28c237bc7fb0b3a1f140e581a708e614343f784570c521bdc6268af68def18a422b87ef0d4e3134bbb46a78f5621dc8ba8f6303162dfa2ced45908e515a637390e488e7072c28681e10ff6201c5b0845708e618ac20c970d15de080c3318675146511ce0e581a708e6062c5ba450d8ff62e043fd81e12ee22dda26dc6b30d623072239c7c518aa3d5a21ac017014107863fd81e1169a1934239843509b6212496544dba4ea11ce8e6864d264210d60f081af15d1094e0d38f2083eb0b749d5977483c30784326932104a647320f0c1e103ea21243f79275287206bc54f8af710da49ea0fac1f503c211743fd880310da1eac21a90cd21961f143e1862b13ca1ac48648761218d0f2e2868fee875b48640ee41f5879619340fa9321075a07844038473035e082439c8a250ba62bc21e5c64d03ea4c841d681e10ff6201c0d383cb0f8a11743d78f57031611ce5558473153d135e315891e87972da42398af6875b07840d781f5075a1934990880715d90eb632681f52642078422e87fb100e200c23983ad070e4a4426d87c517aa135c1fb8ff315ee2b8c80f89a51202256c1e582650c01136e317891e875b11cc0fa81e108ba133426a87ab08da06f43ed840b0c8a0eb485a9077085a410c18a91a5001e076479043ad88da06f43ed840b0c9a4c84b1487fb100619143e2960d0f86566c35e86b10d6e178c317891f2b1e0664a94800f03ae01e401783ad062a2b8c37384bfa8aa42c21d6d06520e2380c7c4906d085a09c480c874f016a398a0fac46d03c2117440388030c9a0eb40fa84bf12d647349658aea897f07d4403864d15da11b40fd81b9239907d640381f4886b214442390ce8713236439b4253837249d442481fa83c3201c3fd84cf10062dac0f083ad16ba11bc1c490ab10925c420f0c7fb100e094c26788710ff62cec3fd880716d611c43f7835909c2249448684bf219e13041fe885115f23fd487781e1060610d225fc7fb099a1934424893915f2081c45e8a3c84a71fec58884bf100e094c3fd864d09b628f4103893915f114361388f6889b72dac267850d15f211cc26d8375011a087c7d28a070ad114360e281110401136e7f5906b04c209a41338fa5218e5ae470a4253897e1fec4038b6b099e19341298b1108060fdc26d8af908e614342ce836b20d519d642e88bc8b3b0dd418a808d043e3e942b4c237287a014475f450d8ff6201c5b5864d097e094c20183f709b62be41038a3c89b72c44100894502220cac51e836920d641942169018899f113c5b543ed88a62d021f3c5e112210e562e1855725fa4afa17dc7192a82575212fc7191641092e2e5939c844712dc996414f8ad2360c6c74147807607cc4f940678cea0e540a782e1028e019c44585df0bb60f8435b86f680cf019c1f682231afa1db46bc4223828e0ed42868395105e097c1118225119214ac1f6814f05c2092c17482f905f635c466d84cf22f61084231424b829e0b84286839504be19d40a383ed0c2e191442d824b07ce136c1f1867d0bbe17842ce83e107660f8c323861915fa562410082870bbb2fa42498b988b3b177c2ed86f689b719f42ef85db15fa136c37b923e89b7191c30c958917b62fdc100828717e90f9e1ca81470496053c17087050432177c2ee86990d6e48fc1f3424b80ce0fb430a86170dbe092c694876d1a49092e03383b50a1a0e54417825f0446089446191c307da0bcc26d88cd04961b246ca44db87c60f9a1f4c72b01190f9e0a782e1018a14341ca825f06922bf44a38afe80cf051c33a885d076a14341ca882f04be088c11288c90a56230c8e183ed029e0b842eb85db0dc2136c36a808d12ea203c41683e11116232c21082870b3a1a9c6b88c851a3a0beca5688cd07d20f9c5f280670c4a2222465c3ed0c2e19140a782e1072a051c33a8975105a0f84445885b0de6136c36a86c5076a1434417825f04460894465925d1186470c2ef85e107660f8c4c586470c32183433081fb0a6e12241258ce31a421df4695498b9afa233468f488b8bbe178444549758e0a257eb998957a5461bca445c43707ea0eca353c4cf08c916762348d64828f0ed42868395105e097c1118225119646a41f6814f05c208641a480c505ce167435380c50c86176c3b3877f1b22222c59080d70b22) (ReplayFast.packedGroup 6 0x302e009974697df21dc25184ea97a712ac09093b29763012c16e4ac98c92192c22341e383c2078a4cdc99b1475224e1ad88928c17103430549afa5462dfa4cdc203156925ae9f8932b03fd253e25584ea927f104c5a548df8d321cb4b1a483d81ca559a3f6c399100e5bfa3cbc0db25091e262c282e68adf07a425d930912d6453a0d8d64b0c5658940d8883d190906c6a1c84e90361149e293856f1f560b1c737456f85860b1475845279d963f0416090de8363589494d862b03625034286c3dd0e6e398c04643dd85ce0b744f295d083a34dfc21e41b1ac965894af581d10f2e1ce42e5929b0bb606c41ee95c90fd90f76b2596252bd60f740e841b1ac965894af581d10f2e1efc0d89307014506c639c85cb28b219f40e887bf2c961bcc0d8862b0bb61e2458041d18a1a103431581d128b25894b2589470cfa1a0437985db0fbe5b4c4b4964b28b23044b2587390b9616dca1c885d2c4a4a6c6078b0b0ade2c32286c1d10c565894b25894713ca1a0433f867d183a58e402b86f30f2e06c439c85cb28b24a6c2ed81a30a1a007c40685272832096c4b48b008a4f323404641d18e72172ca2c96252c96251c33e862b0d023074b1c80570f2e0744051852722e2007c3ef840d283520f68d883de8fdb1e6428647978c5650e439c94592c964a6cb128413107a266c0d885cb190a13a45f3879718ce318438c8c828f2f20f44cd8c5b0c5632143cb932318b11e5e5f78c5d0e3230b23c4c9692b3247c420287968363592cb1288df0fda06c43d587390b9616dca1c885d127e30243c48741170924fe3d587f10caa15bc40e89a512b6590c60548dfac965894a1c885d0e72172c0d887ed0e32302438c87ab0fe218044c688f925fe32020d8c7ed2c4a592ca2c88df2c9618aca1c87392c4a516494d83b5133624fc27487ed0f5631fc80485db190a253ca958167230226bc0c3807d10ba10447bb82e71cc645bc5648bb10f9a06c24a7d64b0c5658941da8c852872516494d899b107a13a4641493fa8b2592c3159625076a321494d883d0fda31fc4cd90092872176c274841b189a2f9c6418719129e24fc6388bd312d20b7c48295ef050e31e2641cc11185b1b9c84b8e3304da3f0249fc71b0e3230b246fc719190520f6315914509b6251a411c7f10fa606d424988df136226cc46e8907103a4fbc411456f8e821fc432a87190aaa20f449f899f0add32366e38e6299134dfc3274c85a85a588cad596648fdb4a6c3f64c7f8d0a584c4a34c4d89ca3ffa4cdc62b284627944a345a78c66266a05ec0750c2a193c2d380bc988f086410d849f088530ee1f68b4298570ebc7904c2780a25ada612c21b042a3c82267c45d099d0fb61f68b4c983338847d9827121c9305e75c90eb0566411260acc15182e0ad415b8eb6982f51ec83b4c159f623e5c15d8e74981b2fd483b82a12085300678f83c71f2d2f9e31781d72e052f962ed940d240527064e08be705522f925f3cbe71f511e5e3cb87de97ff0974009801d01dd2ff670182a91be52fde79e82a11e652fd615482b507863cba5f9c60f0c221b7a5f5d04105fa3bc25f4c80108952f9e4e082a31f1d2f9681d82a120dd13d6ad484f52c4241e227acfcf05463e62279c4f309ea16b400d4bdda75a2f745f282a3057a3e025f2cf9305623dd25eed3ad275e0b0c63f4bdb873e483a5ecc0b51836520c41944ff816a0a6a1d0c80107421ed427f87a097ab02d4b7e4bcfab5e22cc4194bcd8ffa1ecc4184bcb9eca3d9c1518f68978f2f1c7ea82a11fb92f1e15a82a91fa12ee637d96dc975f2ebc75282b5057639da5d7ceb91f660adc83c4bab892a2caa5d4d3a717523adc152904297530aec1518e90974f2e9c13482671b652e9e6d282731cf52e766d48e7904d63a725ccce9f17322e741529022973b2e6481f82bb1d192e6615e82bf054e3a0a594c025002e03ba592c2f51fa92c86136909c963b006401581aa9633007c00981aa962f4cac8af4b158c5e08fa572c0bf15b359fc8d1423fa4be08fc60e4183802e060c9024ac1804a005c0734abf90ca2d3a1cdc67d0735143628696a727751d463a887d92d291a0e3418662954701a4094812703ce4b2ca25480390061e5c42d4a6387225352530c0f91785297e2db958a94bb0094a3b4a59a87206aa514c9790f19281e52e871914bd27ce22193db0891253e60a87191831177602a929109131a0411e424589d250e42ee824506e60de493a841b0c1612243e2894f13e62fcc60b8c190f5e21ac87884570cb2234c60049f3891612544f98a07174e234c5fe4a078f5218944a849f39752234c5ff49518e86505a4a7cac117b22fa45f38be50316253a244c95109d2138c12283730bba49d4a1c841b0c16468c3088613106220cc166872b0f8e1a243cd840b0886479c9d9848892a313a412283730bba49d420d860b0c9a25444f9448989122f724f9caff2e761222305c1e1095117761bc837309d2138c2ee84110c1627ea32cca611755182e6fb93b30cca5cfc57f93a31625177612284e92e2113be93492e288d713a493a424586f2104c12289fa848f2e742ee8bda848b104c550840d140e570c1b984e909c627cc1da829f099a18a457f8b0316262734a1c81b30cb21d0c24891bb2ef62c3c87f8d81219e3ff44d992b9088a0914123860b08d616542774a079bee))) (q (ReplayFast.packedGroup 6 0x3c3a8dcc2b921bd43ee036804702ce43ea8d6d1ad1ba609cc7d551ad84de09b470c4b1b963609b41308de6a34f055c86c519585ee52b28c8c3292a3505560aa813b1e11463602381652ec92a8e164831b06fd12be0b583270b4a34c4b9f8383095e2a8a8c2c2c906361c2c665518186361c2c8b7517b83e62bd28bcc05f027a04028b7c2cb26d1455e36a831529a942ae03490aaa28b01b48775131806e4ed446550ff853e08ea87ec4050c4143eebb280a10a62150cbb550ef808e059ca7b50cd8d760b5ca8650b9815604dc81150b784ca42d6b9a88c3045142c60558a0300c658b2855c1610141408e2b3869f2329407e35c931c81f72cd45c280fb15e51d1e5158a390e8e28fa5e4c0ab0262033233dcbc90cf631ea80cc26b21c9403e2d293349fff08f416f4f779eee2ad27fdc0472b8d3fae08884c327653fa6b348b789fab3f54aa98b6d08f62d427eacb6116f2121c5a94fd181f22dca7e7cfd11f9e2cbc2378b2c9fa32d84598848316a53d5e7ab8fd108e211fc5b64fd1965e11d459e4fcf88e211dc5a84fc39f8649445984fc386b60d645194f999ede1d043a18b369f0334e45884f77957234e455b4f6f967a1d145c84f6785563ae2650c70519423d8e5d6829c800f001c3274f5796622d842458b789e5328cc07b8b729d6b180c4d64ea58f5e43c274fc7a916e931ae3d48c6a949711d45254e8d8caa5a3a4c8c99115de28941048a9e9323264451982051435097e12f808d0e3a2e2212fc71b04bd3a0e70a87191cf328f473acaf904062ada70acab115e6080c51b4dc79942471a17fd05d218243ec17f900e9b4b54ec2c187389b431a043478732901b1c344064abb917a2aea6cfc1a32d4e575a2acc559232e5bf45644d99853e0e12383c0470e0e039a253c4a709d52b7638d871d15b936567d78eb5055641026c8c73701da3aca6c7d543083534362ed8d0c93371d044cd4c758c521b9cb374235846a48dc7174c418e861d046204c7398ea31ca4c9c9b3120e264a6c6c287120116ee3a385bb01f24ce26c4c6132841360e0dc958f19f9360691389f29aef12ac9de8121284d35c68e48bc29ad3014c2c54d638fa206cc23b83ee9abf1f3c9b891d32cd9356e238918a9ab3066c4fe4d578036044c45f4d07a4ca28ea540cd071501064602181909a874d2417344db89b61baa1f5c24307d50e56b0383949a8317444ce4d0b86ea342a69fd179253d34f6373836b0bfd34a61ac94a708fe4a5a4b5c1bd0b4613044b54d258b7234a2640d26b046d30de0298c36914f194c4534b278caa2c9a449c5bd1125148e3fc8d2489e713cc29145a39902168a1f6c4cf07d934ee34f84fc868b12ac1a24d238ca6348a69cc62523b51a0e30c95988bbb21cc34143d387a61772465c037119513ee2b684fa9a6f05647b74d3580e65a025bac82316e934ce029926c9a630c9c0b1921e9a5f496cb8b4d2d90ca48e2694c86f2b09229e43688a69a4f194c9854b2790c62c9a692c48725590d164a683449a4721b4b0f4d21842e5dea68fc0af230914ee313853a9a37062c98f4d179cc20232219c46f0865303e3738c0e9a2318ac17382df016a2a4a686d1351525342e9ef8287073e336c1a14d0788de11dc5384d03a4be4e9248fc4c30ded088e97382228b5307a42d445098342142228ad41d0f36145448f4cff83324ca267ec1bd097a25aa1d6c62f033e56041d683d125b124863ee9672875b06e449083ac8def1bdc8fb4cfb99f64a52544c28715111136913802f051a11325ded6cd2291088e0f484b7177a088a67dc199033a4caa67bc5db13ca475a67ac58305cd33be8ea873299d3184c0fc4ce58036042266fc6572665336e08681092aea08bcb2c4a29850e08bc16f47cb8b7a1d042ae8a288a43170c2ab94a104b6148436c87ca99b318841c8970a99af07a425b9156918f231c94949278ba2249a66ac4bd1271334e45880fc999f4a5c4e5472d8e5a52aa666c7fb1fd220cc41887232c325c1a544ca892b451fb626087db038a58a41cc87ed26a61d7a3f6c1c50fda4952665c299002a08ea664c4c3138e4fc400d8b16938f130c4e381210c3e07fa655d1ed0e4a473a64fcef9193e4062653c4c3068532960238f4701d10b8e16f8c2705c5328e00f81b72689326e16f960f05c532163448c849933090c7f349878eaa006c4c34a81950211c45374c918c8e07e2647c16b0b25323623b8310990b1a3c3ad4c838e8e16ec96e92f2990318cc26093212ea65a8c8ba86470b5654a263fc4b910e6453cb0c8e2298f316f43a091d098e3090c933966c8f631f3ca53438f871e1ec262cc4bb27f915be0f4880110e612ec8e0856f229e184430b87d928a24b5a5adc8730cc9282e8e18962935f46343098e30933716e49f0493f898207143ed85cd26425d4c0ff86470c9a16ac943865d0c41208e4cd88232a862e4a411cc59135e2e1c38c86551336208c57b95471bee2e54a7e8a0b0f5624fa411c99b2a862e4c4d78b870e3219544cd886b18e210442098b5b1696208c9e28b9498e32e4c4cd8b690822104c5ad89051695319e373967498c3090c7fd4c5da8620b7a62cc411133520fe41f92e2989b0d5484e4c2d895a5d0a4cdc99b172621e49e8499b933637dc5ca89af170e30b451d8b7f1e26555c5c646498c92192c9c1499b95ee266c616d17516fd) (q (ReplayFast.packedGroup 6 0x5d9a0f5c62f050e110c45f83d70f3650acacd8c9b0bee07ac16e858919ed22fe3179767187e47ac02b931b05ba482416f4023804622fa9b8c287299a0f441e783cd187e17f416f82dd0c5a328a904c58924114d3e92d95aca68f0b74173828f0e614cae0528daa886b007c21a531f9886216a983c6350de531363738c4ca52f0db41ad8bde81db0a7c07647098e1252e40ff4c5d98ba0b9a948c4ab162d424602595869a871934a27943d106932463b0909097d7563c4114ad5a9b23244af74acfabfa47ac02a943e93e70a344f9492f91d624ba562d1b11a8529ae25d8a6a82ab2fac0aa492f959e2b14510892f15a942c612184911fbd407e2748ffc94d73dc49b89736949b16e45354a4b949629322adc0b3260d15662ad85589a5304d485848c790d234a21e0c869118d06461e081909ff704f498f4075859601d27b0c33325210d3614f834c979300cc5e44901865624026afc1591ff52c568c38b149947162480f4183804a060a320c6530c81231e23a88c69907178465142fb90de0bea5e5c2b31ec12e9e07c8c82973b2e9c5ce4bc7978e2f2a423c26b108d051e18581469363048400d932a9017202c9a7490f8922357a475d4d904ae070c929434b9ab23322188d2970b6109ee13d87f908e20d2c3a19363136226d448788eb2b220c440ef9346a7774eec51553cb929a521c59b53bb824228e29dcc6e726f54ebe7a190890bd242829d6c48516c1064e45a8192a74f19549dc4075816a01d263dd2c718f54e8ea978b6ea73b21bc92c538d8ba65bc2746c8611d19321e643806719254e2e3f887f916d54e1e4328a3ea7071f3c68d523d90be48f29b9c86b172d4d260f88e7898f717543324bc190ca31ea4d0c7a90ca649944d09406977f2efc5e04ae190d62194570533584062bc2724c209146936fe32993348c7318a43e78d1b0f5a18e21b4c36909c136b629c87389b474a8c5784c6da6a21382635ca3f1883080c57d482198d62082619cc412e5230ca620c151027e052c6d149839882260a096c0bb065604b2603cba1180e2fe2634cc691b5a04cc6df4c69828a04e47244bc1978253046364a8f951e29369a48a4c978331a45e0463ba82e263c46e863aa6e352649fe4b17a7e22c5a9b5d2f30e7635da5e2c5d12d652f065e28bc09a4b03cc69245018b9a14029b4c209155d4ace3e892b2a6cb1d04559535b9472081c57a535186d60dbc5134a4b8902292a746c7191d1910068ba8b8287ff10041ff534bacba593a99cd33922ea2e0299cd339156d4d262468a84a68b27dc703814d1b514ce61048a3ca66b19545c34c658f4658e46325333892a4bd2994c48115cd20863298820a47b194c3d4862524794c7e02f8bb8a63b5424465530b82c60e0a8fbc705059a0c548fb898b0e654836906824ca5af009c96b4c2b802e013c61550fd880643f2778c70505a21aec66542ab9de20aac7714d3b807234ea984c1592d9d4c1e56081eea5fb2cac0c58aa4a5df40e479985e920851e863ff87a122814b867a992dd8bd2438a8edc04b0479262e382898b2b5d3ade00e93728757005c1d54297893a129414b42b79a0a351c15b8cb8931720044c54eada3b6351a72ace551d5a17a475b52d7805607ba428c2e110a232e291ccfab1d620aac81e4eb99f4a40dc1558eaa963748e458d8fdc99571cac65542c5858a3ae290ac06d03aa10440ed95cc97d7537c5f54c9f8db20cb41134beb97d6327a8d6d1ad1f12380c13890708287050c90a8e02a583151402585ea93c7278c4ae52bf91a60a728fbc67d0cfe47dc12d52b9809601b406996e701413fb673880591fd94ab600994b0a52702d4167919c8ebb193c21e80bf0eb9471e8e393caa42b485483751c7a38e04e477c52918d9e16948b2528581925d949ca415582aa5e0a93fc04b2b55039e14f80e6a4f7061490c5239963648e47c451e780c2479a933c3d92ebd36ae9338e47027236aa36bd367088a089ca4c86d692ef08e411b867f271501d68c08adf12ee2b7c03a51f98ed21dd487346d78dae16ba820c301207d3ebe33e91f8920301cc4804acb9f5e0ab48204a73959629ca92bd25721bd49b60b280a4a4d7374c70d82ad1be93ea67d490d8800b04e40a08004a4d340dc7d282ad2191499e09981451b7916b612c82570cfa004c11d43cb8b5a0f2a92ec8532d4222ca92bcfab055a40f22d6c5ad04ca09ac6e9503b9dc60ab477845ad9f5638641318fee80eb520c42b4071a6ce5ad405d903b00e201d42d68fa3025140ee48081230b5a18747d14fa9a0760ab47d4525580c65c1424c525196222cec1218b5ca473098c701523782f6221290ac13d1df148469638de2a41f1b3c11340a3803a00540514f63a6fe07447b152059622217c58952039d3e2dda857c1af14493d46a1c87c693c7488c4f14363a15e3ea41de8f5086bf1ad48f0434d86c60d341af8bdea3fb0b3ca394201a5ce08028fcd2c104b547de00e8298a3e324d43be4b25ad8a18d420d415582aa3bc41758eec82ab0bbc592414382aa385c0a18dbc81af1e7c1d940d38096548a001c0d30006035a8f4c125239a47e28f3c033010d476e0338cb89fdb57f48ed4f2b9fe63fb42f48f2aa3b70f6ca3c8c7d083d475e17b8b32a3a71ad48ff51cd80e204928e5cd731ace17a467551c9a35e5b628e3c15127192fae5f582f105de) (ReplayFast.packedGroup 6 0x208c8ba8b8109962bec5758abd15cd132e5c18b33092a34e2011c023082227ec265802304421034285820315f62be45748ae70c521eac4a8450b945a28fc5128a3d0bee28aa265c02304421044206846b954e2adc54f8aa515721eac42f89652eb226ca1cdcf7715522a7c2478aa4851b4f3c3739554848f160c3c44231944a28f45178a2b0f5229ba0f6c20315f601de575933315cd008e011846d09461394a1c882300ee104c7bb81d5036a39e41018d3915f506d651e8a2f14564ccc51f40dd84622b1c00a8c5c80ef008c272971080df2d3469c8b4e8047008c209806f09d209140f681b5079e01dc22192c7278a0b3437980a501ba0a3474184ca83db0f341648442836b091c03784e92872208c1228023082611ac12c94df07362b7c1f0838701ba50e412c839b2a32537c12081ed183206d4abb84cb1cf2206489241b584ae004ca1c8259073619f4a6f914d0a42144c50a8f6f036a2bc2235c24700de13a4a1c8823048a008c20993c501ba50e473c828d1c2a0f7438c84cb2b6e1ea4af143dda58e1bca146d14d0de619942e184451be21d1c99a888a848f01bc2748023258e270a06eca9315c2080c54e406f8046104c03783cf07b2110c14680dd046201dc4b489fa80ef096412b80650db6518c03b917084631bcc951912d2d9103761ec8413138601249518631013a22fca31406f8046104c4fd806f09d621dc42e80230826037412c825729b2019436d807722e2091c1e68443059e30cc1188bd727de28f2123c25904ae01dc03286db22e20e6c1f0838729b2095c1208bd703da30cc60592a3036a2a7c5d183f115d506d69a481b504062aa20f6ca1b27b628ba06ec06f0046048c06e862b2c72551401483d10a160a3422140dd804613ac037812310ee104c41181ed07b60f349938443059e21dc20980dd18660db437381291ca658dc379972683db25a456386f318ba0b9c029963703d908c65118a21143e264c50e41ed9b962f5c06e862506da34b47028b37092a2bd2091d2a30de625a41ed83cd045e08c4b1c8ac90886144c16882cf0b2101be01184131386512c951863100de00a445f406f8046104c2758877138627ec2668823289618c4b0294d300de0f34564844322a2198416885b72bee03742228bd70c4a0db437387e51e0245ecb9540dd97622f5a037d44b25464f8c1da8421053e0b9c16e9347182656dc34d8e4f07c2110421f89f32396118c48b919b045a342467085e91a25008e20d846b0376106c9e284eb10ba03740f6806f00462c6412b8123225a30cc53f8a268047106c06e81ed10464f14011824703ab3e04589406f883603740f693c50c66075c0ea802300dd07b60dd863307ae22fa037c4eb10ba289c0dd93e32c0a2c041ee804b047a1a04b0381ed22aa10d405083af00de2b242da43dd8f8a0b9c62995b12aee178421a87df255e07b657f8b11161a496458541bb83da2462011c0dd083618cc5d995712bde008c1eb87392a8a0f7469989688047106c3198bb303ba06ec09195712bde0374275885d278a008c6198a7e8047106c31981dd036e06ecab895ef0046496c52386f312d20b3c0288d80824755640914a47883618ccab895ef24f2291c0288b24948f1f144b48ac7231e317461580532c6e2e9c3e28a7d148e29b45378a7a976703745d987392a5614e4aa24bb388360754a6980dd278a18cc41187c518623d1c6529605176610d4629804b047a561c33e868100de1f7c1d797231886191c2234c5385ce3c84ad883ae9863106c0ea80dd278a008c92d956313fa489c48c93e3005e5a4c2f08185088227ca5d3cb47169e2cac5a68ba716912eee5c58719172d27ceaab8c88923300944f940dda5462c2495186f3083618ccb2793c501ba074c0eb891912d2096412b80650db645c458c491988362b3caff867d0d021f7c64140dd883618cc33080dd12320f5c67a95449233037420d86332c9e04a4275885d278a208c48c9571186657bc53fca7f176342c45174a7f94fe2a0a48cc7c5083618cc330964f02524a8ca698bb312322ec4b49491992322b2479091eb05a2164248cc441087e5a34327857905ce012c050823d003e122634083ae81bb106c3198661278a008c92d80e501ba30dcaa28823091224640ee4489883618cc33092a301ba30dcaa287c50b0e15ec072964f0252534c050801f17662eec22182df09120eba5ddc2cf1e42110421f972e97671f1437995db17665784618920918a52ece3e286f317764f445d951478f3a5762812c25904ae1a2400f83ae98c35d948a3809c957b124469c4a6f891e31824c9c993092234e455e4a4994de12545244a7f94a629fc53c8a3b13d2477c812537186e60a1c9b883cd10460b7c32994038e2638a2858ca2b06aa42c29f7ca2f266628aa8d5c7cf23553146aa38c509c531f3c3f8885f0f525b520dac1b5092638a49004993836a264c9005333af0e124448389b325c930fe24a8b2c8bef18a4999402987b20f6c61f401d805200721ebc62f0bee0f5a00ec01d002a00949a753db8dce0fc29e9cc0b29f658ca9e8c6e706aa426a119c10d021255d41199658a03f123c121901f24114dc61b99370a413123c12196bc9937195440e4bd798d62ae2549c86b10ca2f5a45fca9307b917de8f595fd0bed142e45f850b00a64d1a45fc0e918ba1ae49a343d7a3d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115c5a786e7090e41f403786f3231e208c95184d701ba0664567450b96da2d445a086e727161eac300898d11f24bcc90092ff0e762bb46bb8b6688d711ac285820315f22b9c5768ae915f618a42fb469582121a54208870920f2078c232872b16d61c945cb470982121a5420884e510ee1c245b58b9716761c9663a8ab68e130424392872b20d61d1c3a6848b091a2a9457386e7010207148388e032d5a1c223a6cb4f0f561b9c83b95cf20e11d1e515848b147d1cae392846508ae2a9c63a8b4e8e4b2aac5b68b2f168218a49c587430f56505234ac41b0c661a5483c8d5108ca132caf78c988d2b139443b86490d2a41ac36dc09f165a122c5af469588ca16d42654649965e2d442dac09f0b6918e640b8e3a8a47148c0ef92ca8bef122c97a45b5848614867ef898129be536480d908106123bea265cb5d16a2115c59f40779302537ca6c80772051128651e8a251462241451641b5836a286a232cb2f1676115c595409f813e120c2488b6c813f2cbc2438b3c80ef429c1848f068047008c03b8379013e12741a943f1905a13aa1d3d18f2a69027e04f8077041745d4584409f87e20e9c3d1802300ee0de409788012e32203c210829f099a106c1da83d107b6533404f974922ea4f5ca9884eb23461994379872508da18343118f6305ba059c4b491ad0482119448d88c104164f3c6f18b550fd2477c959449f989a2cca1f8d54300450e9e01183a709ca388a1d3c02300ee0de41a9c87909d5095602b8ac484672cfc595901f15d101de011880100ee103411984e309d22f6cba48e2322fe1eec22195272a6108ce03b840d0826008c43c8a692e92388c1e883db299a4b1c4e189fb2cf2095ca6c8c0b186628d20ddc3d92cc901de0118077093a06ec2748e23253654c439582cd0f8e0e9c22141eb90ca2c4a0e1c865157106ee03b849d013e13aa084c35506da28aa04fc879004501de6c78022805310d496440238046127c6238649050e0dcc221807700460dcc143849f088606ec1e682dd188e00a420682df038602c41cf81eb0dfe027c4d88121107a55dc3ab409f8212027c4fd41098046127c143844306e61924623825500ef2fbc8048077073e0f3466d8d0b05ba0b7cb2d95750dfe1b649fc875680ef008c1b98bef093e0a1c8048443188e01dc93b83a507ee0cf4aac810d04660424aba96912cb2522c8488bc480ef008c24f82870362110c1b9841b2d1a18cca4980770cc20574b4896932b624fd212ac023093e0a1c22183730052027c0dd840d073e0f3416e82df038602c46af81eb067256720f5c2871512568cabb883d04a906ee04f81bb0052008c24f828708860dcc20d88d324ee0fec1fb873b067a55640f5882309d6217455b8b970c724e2204fd547013d06ee014802306e60a1c623849f0376234caa381e913ae106c40593e9277a26c4514883d2aee1d5c54441bb813e00a4011849f050e110c1b981bb081a49dc1fd83f70e760cf4aac81eb06a6208c1108c6a86a7208c55c82218c4a1a520f5c5db0c561ce42d291e88377008c04f8029083606ec24f828708864dc463541c386860cf436c86ff00ca53ec3ab916d181506ee20d849f050e110c9b88ab8813f008c24f828708860dcc20984110c6606ecb46866103d601dc04f964f0b4a2a24ad1867d2aee5a747ff409f824a4734a528b1903b901de208841306860cf436c921529f65b4c58c93308053008c24f828706e6311c6fb880710ee1d4461682211e324c1442b801d0836006c3ea874d130e237c9e988f68047008c6fb842100ee14840118077048a37dc21084cb2a8e234c20d8fa30c2607a439c8c4f0052091c2fb407780463e8c309974100463e8c0e1861327d2128492d88d311d637dcaa384eb10ba106c03b809f0362355caba8e31020e08bc1738ac72b6e25a404b804907c20e1c5ae9251156e378c1f8409f80ee008caa388d3094213ac20d885d1f46070c30988eb13ae37dc0f4809f0bee208c5cb892f1676189c4878b5c80ef008caa388d30942106c7d181c30c264fa492d88eb1bee01dc1a981b11aae55d47188107045e0b9c5638969012e16d45c1435380ee008caa388d30942106c7d181c30c26275c47581e9013e0d4c2fb85b58c52208c6df87a91c52505c38c874316690d4e03b86290046551c25089d711a623ac7d18613038613ac20d809f10ba37dc33085b7147e2cf41a9812397764f3cafc40778046551c46984a108363e8c0e1861327d2496c6fb8077024606c46ab95751c62041c4118dbf045e500c17341238046551c25089d711a623ac7d186130386106c04f80771bee07a4330973f0bee208c6df8e2902461c6456641238b6a048a2fbc02919ee34422dac6550e3238a2091cff915a5027eb2792a31b1a027c22183cf024501de0118df72a8e2ae2011c42100460de45f780770a4306c4265c8232e7a075203bc4cb00460de45f781b1104601dc24e840d09d621743e2852116762e5c5a687430c71148632985210b6a4e0c57445b58ca61f3c69c8d1b175514860e581a7167a4c4c63283551e8901de01184cb06f22fbc03b8af916ba494459d8b9709264acc48389b310ca46ea03bc1b11046148403b81b110461fc43d4885f1a724bc461f4521967a2bec5af89e91206263414644cb80460de45f781b10996104454f8aa5157212547bb44cb8362) (ReplayFast.packedGroup 6 0xde696184da86e718a4931435ba6c61d0c1ad84ee86a71c642df849106b61d0c3e9883e862712442dd428d8c561ce460e85b70ae109166e3829c84671ddc838418b831629142488a4884632a0c529848f14f108860c387e283db090c8dd8491121e5d444d941c3978623b418941ada5c62c2a0c5c493149101beb098c248047008c105806e8047062c206841303da01bc0d69175155e008c5aa80dd1705008e8d197450a82183443c840d06f2008cac987fb2d525df4aee83db194225a40b382dc835b06b41bc81c304422d7406e8b9684430de40d681c303c64f3c0d888230ca61ea43fb828d2462263c27b88dd103a1c4c8ba892717764df45aa41c390ee4f1c27586f3095a2e04435849e835b2aa455b81b110461ea431281ad10d6590c55c898f1bee21dc54f93c10ac62ac20c5c1ed00de0de4110841b0c1606c40d38823038606c4411860b046221e41a991a32e8a45d49eb84a507fa15046f184450466062c5a242339e823cb48eb8f588463182c0d888230f8a078c8ba86f31bc608c45a687ad03163d6a118c7f71042115c5a241c38c4a2a9c3d68ab90ff2070c37390c3282a59bc54f8741279508860f6806f0362208c8ba95430f8a1bcc5a28de30f5a438c22b8b8083db008c037917516c507ae6f189ac81eb0eac591406f80de008c58281eb01ea2c0c0e581ed10f227ec12284a683db182c58987cf0c5210345808b110fee115c902853b10464de439c86551616173458441eb80de008c5828a27044221e40f68aa104622c4c0f5837284635b441018ae2844301bc0118b0503da2a845888629144e21ac4fd8df71626121c0d6937b03aa1e8c6f18823185e555c5858f13161907b6209954316022c444828ae31bee48142918b1281eb2c0c2088aa081bb21949dc406f80de21e406e840d0826008c0f6822101ea08c41198879081a2194101862906e613c457586e71a5a59bc5ac8bd316590dce908937a84672d4431481b5121e12845978373129d08c643c8aa91556070c24387f90dce26b4311866281eb28c49c380f51435088603780dd03da21e42068413004628fc5b68ab90bee020437391a32e8a4b1c2a089c31c12138c1b986db1c4907b643c840d082648acac9977d2d52138c96383db2cf103d69dc8a2e81bb0374037802301ea13a41b9954323465d1494d92c70c46150441181a7014a378c5b18b830442070c55f9387010207b2110cf5d2cde4bf20f6c18b1b91042685d8427209d03d607a841b00de21e425380dd0212070c9c38865188106d64328b6c821303d4037841b10f213ac8d19745258e12942a08de30212427207ad54300dd037603788752516048a03bc741044101be011806f09c613a41b9807703c601dca1c882324ea037407a840d091a348436d8ffd0996047e59e824316bd03d6a1c87c5034e4b1c37980a51bc638e47ae90e5224607343958ad081bb11ac2068e79036a07b41cd4077a87237dc06e8077023e208c209841103c21f14b0d823110d62cec5a68b5d01ea2be206ecdf72872208c06e8123081a128473c87a92c862634481823307262b9c5758a9f0486120c959439384062aa44f48aa4846728ac51789e9144903766fb94391046104c20896f103c21f14b0d88570466487c3d68f1b22024054878830b08c901be03780dd03c721949b9412383c6106a06ec06f01ba104c6fb811f90d639e206ec85d03c65c4203bc86b16d501be037840d0826008c06e807709d611b4256812328724e2c4118f770c4e0e4a03bc0dd00de1034011810907e613ac236811f287201dc4118fe704862d7c265cd3924a112365558b6b16da2cbc9998b5087e7042406e806f082637dca1c88231cf21ea437390a9256a427206ec06f081a104c01184e510ee03742da812307e62adc9dc8b5c87e7103420993cf091a132c2788487251a06cc9bd89b304d20fca278c36d145d132e1b68a1a891b1034209848d0996121c9468d391366208c4ad8c4f09e21464314966c8a33271455785052521132e5178aa90c521b9c69687eb16b2132c4c6448d881a14dc246848715d5048e4ff8a3f16be280455c85f70dce18a4101851915f6265494888db045e4d84120967925462e2c2df81228b6b2aac5188b6b16da2d44250862906da1b9cb368d2d131a2d9c265c8f926d5037643b84e5081a042432480dd099614dc59d92510a4114de69c86e7104641f439c8c4f0a1714dc37944cb813e122c59640dd96be16d459e406f80461a5406e953300dd12865558a3104062bb2037c94f287213ac41187c508da12b403784a116d62d7489e8af88943142c22b8ea481bb008c34a887701ba10442508b97147a2adc1b686e70c52080c6968af92ac22e3a250c0230d2a21dc06e84110942180c2fb84cb08ae0db43d58a1b0c5218ec8d546038942180c3e7870908ae1eac4d0907710464d0c31584db0dce41c2384ca2d154e080c31486e715d234b494a81211691180e5a784570e9912865558a3116da18a41b686e7040634b4576956116cd037643b802301ba2dac5cb8b4d16ba4e2c3739377090e3ad206ec41b10ee139401186950a16037426584570bee0db42504523890e4ddc30192f4894328bc29184a08bef0db451f44cb86da28b206ec41b10ee139406e906b0e9a12342438aeb13b627640dc9291247a2faa06ec41b0c6621dc27280230996)) (q (ReplayFast.packedGroup 6 0x1c6c0d543bfaa921d3a1dec6c90bed0ab638e871b18dd095638e871b18ed06ae38e8bd082570d6423f8cce80df1f6c10b821b09820714205402d8d2e085401580190d0a086c4ea806f03463c843e1802b00322754037821b042a068c790802d10e60efa037c2ad13aa06ac016821900de21cc4fc9613184a2c740d7812b13922764b9b843313b901be03789d483570ab44f0402d855a00b44f0406fa87206aa016c9ff04aa01bc1de89c9005a08144e2402d93920ab4016820713790ef61de89d48623219c2278310877b0ef41a486930432085400c80270d0a06ac2ed862b0e7250e442e83f113e2171cb2780e9128e312c17243f1937a086410a8019004e1f2c2ae8713124a0b9427080e908ba113c2bd89f92a7e27721dec1ab2c96279a0d5c2150056006410d81ab077a3c8212ac9ff055a278410c821b08da110c23a89dc846359fc330406f8432085410d89d505be01bc118842d1e4108c603783f1042a086416f8693005600643428a59163a599c39c85870e6a0954118406f87e2085410c82df00de2c74315857680df01bc4ea45778d261a1433085870e6110b641683be87e3086410a85772756023216fc2df0c750ef634b86850f8d0ab634b821500560064342821b13aa0ab41de943914b21f2479043bd855a13a4011808d0d26086410a86850e662f72156c2ad09c60ef21dfc6970d0a3d421dec023011a086410a93ab085a2f72156c2190436110c4ee89d50046023410c8215043611541df83f1077a3a047cd82ad206210b69cd85872e890ef61f889d50046023422a8215005600642168fa509d20ef452c8f4c87e32754011808d08aa086410a802b0032086c8158f79077a3ccc2748a58877f2754011808d08aa086410a821b17ba1d1c8158f79077e0fc48214747843208543a3842d1f160a847d24747842a086c48443138fa60c4a395c67d184515d606285748e4b006c10c936e8e1350f411b80510c051b6e04d95492bb61bcca3a468d900222ca345c2c11efd19262b080cb0e3e364200dc01b2aae27aa301cb9910fd123e24796ab20520ac485145f783e6347a172c2e51a2d16d643b93c08a6f06e4ac74525824252348a48d8924a5088e14882228a470d2429b853a891f5aac15182bd20bd0f5eb8483d71f9a0ac47c243d785520b0c82f412b82561f6c0de9629098227844fc81af139104ae3ed81bd02560864a9b87fb07ae48bc4e69629096a1a1434b9687042a2744373960906fa123a26dc5b5160104ae3ed95370c5e00a43fd887310662f34095935923d90f5e8c383d70a460b7c41982e510e6461c1eb802909e218bc26d89cd0d26085c010873902d23434b2792a30eae028429245238a4613c40de91710d0a50e439c85f70a62180a2fbc02b0d0a461c93c8a590e7220b430185292ecd148e4e6862f0052136c34982170d0a461c1eb84f10fb6148c0eb92750c06555c3ab85259be227c43a089fe8a4717dc4a9447380f243f21c2c20715e109568ba8602833308649c04029837a18bc2ed92c30d12461c0cc847300520e14208819904aa13c40de862f0bb633fc29184b10705148e40087dd0d164d3c2928620870b10440cc838504a900a601483b088e706f43ee85230bb618bc49084728a4710440cc8255070a0ff40cc82550c5e176c0de89210fba1a34345867d09e2192419283170de61b7c29280a12592148c017918707ae176c17291352e021444bb3882724e91a5680382631c651926208819907060952291c62f0c061cbc2ea865e833318bc2788199292657a20ccc19924e90e4622a845b16c106660cc8391292613c433e8603230e0f5c3ee868d0d1606f431785db0a225d9c41385230c420b9429295748c0720b439785112ecd0e461c8949310910e4612a918707ae19f4278808d2c4a1ce44a38169104e148c73042e7a12a429c8908785222d09560de862f0bb60e4412a8b15037a18bc2ed92c30c060b9c7318b1e85cf180c27882550bb618bc0de92c3272a1f74310852505ce2c543248801104e2f645ee8e132eea2bf47e3909d04c24032324c60309e209542ed862f037a1f743108525162a1a343458687226a00bc67f829b0c772f74046460389e209542ed862f037a4b0c9ca87dd0c42149417385f7905a49d2173cb150cfa254cbb3819903ae46f44b48afd1b4a1a343458e630f2e119212ac4f10bb618bc0de92c30fba188429282550d1a1a2c2b882e705be02d401781992bd2038c05092788b6b2c1c2278b048ae3461c1eb45638ac6423484b87652131158e2b187770ed6427a2b1cc91211d14ee88587730efe446229bc76d0f0a444212ad18707ae1cbc27881bd0c5e176c12a82d30a6e5d9c961962e8a6f095439787dd0d1a1a2c27881bd0c5e176c415913525861884af48525033255d489642558e5e13c416e82551056148a12ac72f037a18bc2ed89532ece4b0c12a45238c5e176c0de892126fe1f74346868b2586188432795e90a4a02fc92045199b7239dc1388ed089e306f4ac744cb96622de424a8aee894f0ac476f44a18546127e72885e91d0d125e15d82af1e5e17a480e448fa8ea5484a38448da10e3d042f4909a890f0c641bf4483855e406a235ce632a422f72232ce63092e2f721f9d19f07bd027e36d809f16a10eae08a8ce487375d141c9d2c70ba908c6013801901d215da0c5c18b0461) (q (ReplayFast.packedGroup 6 0x13c70d81cd1ea907d6271809f03e924be6f18636924f4c3c26081b911a625349f881ff022632141d896fe9243424c79f83c91f1d247eb8e802e92370b8448d82a30542341248dcd470552340248cc7470b0e51c2487d56b25de0a9c4f790d292130a7c68148f7892e123c9d887e105624282475ced51d961f8476b449f893e0aec1518da691bf38846ff82af1b711cd66dc8ec71cfa399c768449f893e36a2250c6f3229a493224fc2af1be5125e24b88eb212d125e15182bd20a908ee41182238446128415d82bd1d8a3b542f48e5a836b2ea424b956b1caa0a9479985e92071027e01191e3004608ec04f8023093e0054aef81b489434ebc1638e52893f21e4711409f91ee008c04f8801088611241e68d42813f008c04f8015047721e4640409f813e06d643c8836813f008c262919f0bfa208c47b88df101e023435d943d27b208eca8683cd0026027c27484a0813f104c2fe88232456008c2758e2d013e43148e591a32e8a06c48ea861303f61cd42e181251b562a2c512409f8046023404f81b51d223974760890f1b6d06d61578f391bfa413481981cd08462aaa04fc8230046023424f82af0c7606d42f48f351b863cc404f814508460ddc51841b5a08e40b421181b4893f208c24f89091cae3aec6d7890f839a109455549099046008c2f48e5f12121f8472c49098de6492c482d14d0e6923de01184c5233e203c04684e509c65dcc64083db079a005402885fd106e208c71195df09432ea447b8497892e128472948f7975255ac72a90ad054a3ccc4c4903891db40c415888ed084640bc1358fd291db23b41358fd691db43dc82482b1218d23ae158902091bf103401188792ee50afe8e191c8844755ac72a82bf1eaa434c2f490e88037006c11141998036066208cc01b0231236600d92909177006c45d48c180364d3a45fc01b162d1e8600d87a08403006c100488b8036360a43fc01b123d113600d844c90eb006c4b54867803633f242bc01b19f50eb600d83ac8e5b006c396483f8036333241ec01b1955209e00d8c7e902f006c99646f780361bda3ffc01b25cd1fa600d8d2e8fbf006c8c147c98036565a3a5c01b2c31166e00d859a8e13006caba41c78036071a36dc01b244d041e00d81068d33006c8af45f380361d2a2e7c01b0ffd15fe00d91ce8a3b006c6f5451980364582273c01b2285125600d91408803006c34c402f803600ba1f8c023011a4eac274821f87e2411474982c11f0906c60d8837700461464200821f0a3a172caa697450de6378c0f1825f0e6e447427390f715e21254599451d880214640d88377088a147443c86f31bc62ccc4328743224114760d88377043e100428c802304be1cdc22286f31bc644643a18b32880310040d8451983622e0c200c4e9278d087e0d884e9278106c6200820b22ea06c44118023011a087c5c086530e3638a210fc6f3043e21e437388652139087e01183610119023e105976f0826023a0c0c1811f820aa482a418185860ac47bf408f8db6023c1bb8181082213a47108d750c664e34af786f320323fd20c0c0230a325124047851902d2087c36d83770046023428e8635082215342a884e309d2185493c851f0afe54840c083d717c617cc7158f108aff006c029802d244e4c6c05a91630afd147610f8de30e11146610f87090db6023c011808d0a3a13a428c451d8046467cabe92791d5e378a28cc51907e20b141608ddf1a2a3e1413591f71ee5087e36d808f004602348bb86f30a3a1f241f882c5249a173c788816f043e527c7c2451da496023c011917706ee023428e916f09d20f5a384c08f06ee008c04687090f921f7ca248fc68fbf08741619461223a1c148b747c989d2023a384c4e90046023476882c705824474a1e8fc68db7023c0b584e92de10efe86b82c71d9102560b28c8e811f4a8436d8413004602340479549046e50f44bb8051077e2e748ba8de30f920aec15f90de811f008c0468095011e1c2404d87979bc61d1e3a38fab237241c2384c095011e008c04691ad0e121d1e3a382b50586425a3a3cfc1057a3e42384c023012a1b6c4b48411260605d403280b50046378c31a85cf25da153a04ac6db00460234a38809512d24c0c0b640958136378a047c01b0db6104c01684110046306c05a8709011e025490c92270bc21d1c22081828e13008c4b4930302ea161c4248bfe8db710442098023011a1c249d582df0a3a1b6c0328797235a1fa4a4992450e6e2124788868304b2097410f9593003e34043ef83af0c423e1c0ec83b91e3d1e5e00d8413005a1044011808f242a53942f0879710911fa6a3a827304de46b43f1c2a31b991b6e011808d08261c249d582df0a3a51d45e382690db51476921924d0de614742c485872a591b6e20980230e1202345e3916b05be4eac20881cb28ea25a4132945f0136075c36d93911eea328c78f874d1dc23e341dc80430d6e018c05784ed1f0e50ac3cd81790f8e178c0c747d580462f523e4d09720e20b1c74e47c3856240723c4cfb11f960af47cb474d98023e223a3c01b03ae49ea235c02308d6023234bcd492552339a33dced91d8e17a472f463ba0c63cec2f490508af70f9c003457791b219ea216cf8305823a3a1f8c3f105523d9a1f8cfb3055e39da162c2c51f6639dc1638fcc858b0fc416290ea87e30b0c1608ed68357) (ReplayFast.packedGroup 6 0x1a2e3458e8a891308dc11c80170911210642082b105523eda420cf7b0586412a2c7c0b51731130e2c380ec8967008c50a846a84f71a3441941ff83fe4c0457441ff83fe106c87a827b16560d640ff8b3f08ee18cc2598b4f24c24a2c5a08b4d07da21bc2618b492c9e2d1c8c593be8987496449344b3965621a42598b490626249a259d557168909ee13d8b490c6650a4330427ba1ea5d2c5a081ff167e09ec5a78869251a26d44bf8c79160109eeba58b41037207fc59f802d0986557445f8b4d2b1e1f444538b4a83ff09ec51684b3038a234c0ff8b4101e6163c0908b490b7a218c5a7886908ea21043a089b512924f84493cb4525462d1a431cbeb10ba071425981fb0c9a4c3c39d81ff0b1e579c13d8a2d02422d242de88d306de4ac45a683ed20de15cc49f8b468b1f163c5a7827b0b462a9a2c7c8d316822cac238883910c509ee25981c5005a13344938b4f10d2234c5a084750ff2041c4a681fb03fe2cac32580f302260d643a1827b1692111406f8d712102432c5a3816318761cbc2c7492783c2249c266841e896711b426084b3097a218e5a28b4f16821fe459588692aae2d24a4889b512924c5c2e985cd145a29845a3412b90c604aa00dc21900350d6e430835a8997311c26543f3813e3fb2188c475062108fe1f9823e83db21940f645598ab2008a43ac2f51a5101be03788748f3f023c45e475f80de1d7a220c79f0881320e02290829863085c6184297852e008a5f7cbef036125d64ba8022868b0d140114a47948e008a16ed3ab05b91e861fd914684f721a413d407180e2008a1f4c3e90f411d76198875c830717840c1464190da1902640c5cf10651826731860898ff06bc57b4c7797fa373a63acfd1166131be1708c6f05460ac46a64c6f9a8e0a9c6b741a5834a0f82635c2651bd131965508b0718bb08245134c5396221174583480d9cce4b82220c441101930ae20e841f11ab12c44b94815902a340468782bd1a09205640a82b50586353240acd6f0572351a353c6450c8630ac46a8d6c8c731a9c40a86391c7d205640a88191c7913ce0348724886b454c21a84f2989b42bc51e4c4b8c1e593a623cc4726522cf2623c47d08fe2bea0eac1d5161d310e20f8399083931066218c471882373a623c2b9057a374a621ce0b1bb60ad470d4c418586380a61fc6fb015e595a618c0b100e600ba616c6db089530ae6c9864e984b1844b42439187222d042288b429847429481383031fc930867ed82f720c1307e2039024983b15fcb504c01a76a44ba5ffc3f720492fae0f0928697cb0fdc1fa833e97af2f5c1a14bdd8fb6102a5ecc57f2d292f5e1fe834097ab0a2c2004bd18afe2152553caa7041228b25e7c6bb0e650e76352839c979b07a425b93dc8ac72e0c3a08b7c8a77589445c45238ac6148c3bc853a8c9319245b0845916ed2f1e8358eab054a40da5e2c02f17870f641e692d88c93117c2288b6a853f0a7c3244905853e2412250c29f09412ece14f91e289ff0a7c27f468d853e1a32535c29f14d52ec614f922897570a7ca244487853e121a046d61701190fce14f83f2833306640464465853e11925d4d3df01192e9e62e808c848f091c046401d803a0232460c8c10119008e011808c973b0a7c98c4707853e1c1a32dc29f0cb52e6614f926e8daf0a7c36b47a18f4202325acc29f2559262e14f898a96530a7c92e4297853e0a5a592c29f2a192c8e14f951c8ab70a7c2ad45ad853e16b2038c29f00e1156614f8558963f0a7c6d04b1d853e55f258ac29f16292c5e14f92fa84bf0a7c12f4afd853e2f92570c29f28811136226808c95132a24046472d8e5a023256fc29f19dd2b4e66b808c907b20f404648fd853e23f2568c29f19950b8e171808c959f0a7c5944acd853e2f3a424c29f109125d614f897481e30a7c0784ac5853e4e92560c29f23392afe14f8d36847f0a7c11f4abd853e2b020c1c29f03052ade14f92ea95270a7c60f4389853e0e22545c29f2e612a0e14f930286cb0a7c1b24a7f853e577a262c29f09890d1614f834494fb0a7cb1d46fd853e1bf253dc29f264929e614f976894df0a7c92f4a43853e290a536c29f2e4129a614f917694b30a7ca274a53853e5952524c29f26bd1fa63f4808c948f0a7cb7e4a45a2b20232514c29f290522ce14f88b294470a7c9b34a21853e44da50fd353011928766bf808c942b0a7cad740eb853e03aa500c29f2b651c26384808c93e30a7c92649eb853e543a4f4c29f2a3d276e14f947293b30a7ca2349d7853e51124eac29f2931274614f934093270a7caa44987853e30824c0c29f28791d7e14f875e8be30a7c2f8400b853e002a4bbc29f249117be14f85ee92d70a7c8cf4965853e465a4a8c29f22c5125624a808c8e4f1c9c04642db85b6023216bc2d7011908be117808c859f0b3c04642d585aa023216cc2d901190b4e169808c81cb039404642d185a20232164c2c901190b36166808c85970b2c046428b85160232147c28f01190a26144808c84730a7c11c4237853e08da1bec29f06f90dfe14f837e852b0a7c14a4381853e0e021bac37501191cde14f873681df0a7c077429b853e0a6a14cc29f05310b7616e808c8e670a7c3994287850e023206cc0d90119037e06f808c8e5f1cbc0464649901e04bc046845f0c91253e0e292c281c7038c0464947808e)))) (q (q (ReplayFast.packedGroup 6 0xdac54644fb8bc2185430682a50ba6152a228c58b28f909fe03382150bb61784011827f054a031c51d42a581221c2213fc0230c8e176c30a86190c1a152c0638a3b032b0574ab88c62818f0db41b78c0280cf030c2c582150bbe178430a86170c321834063854f09f623046438ead13e2019c6568cbd196a1fd43be94c928fe24c466182e1238646bc17886fb14a2277c152827f196232dc89984210766101c65d406793e23ab41da85db00ce00cc6738d490efa24dc49d8b75195622dc4548b692b060654228800d1e4a020458749f1998a019c6a748c18c1a1854063854f0b1623044f882d68feb176c32288351982053c5c944fb8c1a1854063854f0d6a030c2c584fb1422162c061860d0c2a031c2a786b50fea1a5c8e58b4b1183296c46044fb8fea1a5c8e58cc51696296c27d866e9697549c16b82af05c11fd61a487f4818f030c06390cd16961a5c3fac7f500ce33125a5d0cd1d5a176c5ba8cb916d2114416882e1084e2d2c62a4cb98c8e1aec0258645079a43fc168844a995710846a78ce71a921df4498920b28ce31561e68d448feb1a5c0338a10829f176c5e5881923962e1a063c0c30b16296c0118645106a176c3fa8b8717262dd45e58cc11ade361c6cd8067029e114c01f86a909fa35340b58931059228ec8d7838305c2031c174827c97972f2c2b68d8b1032359a5e5ccb9103233123fac58b0186296c33784fb1422191406188350b16472c3378a5b09f620645c4814f0ada15143fa8d8489f7362c662803f09f615b40338bcb0d2e0b241704a5b8c8a20d462a91cb0cde296c1638cc498ab176c5c38b9316ea1c7c22f8d6e94b7472c33782c7142332b42f48cbc818731544c98c5527da315402595d314b6030c6558a110046315402582150bc2180c665809b012600bc1448fc299973154b5c86470046185430685490096186420581f902c2571a631c1f90815315662a8023195655c420f4c558c1a1854534854e86ab0dac1aa8b3096974dd45ba4a118bb6339c6a386971a9e0f1c5a540c38bb61784b2f86150c1a030c2a78a691183191c011860d0c2a152c32286430c3255c42058a1103f20c8c985440b8ba62642061c6470c2a1864306804b2d72264c2a4802302d6030cae381f91321030e025823d0cfa191c4c982c90c86296c10a85e1012600bc06189450c2a1834b5c8549095e1914866927f106a05ac01185df0c2e18641c191f51362230442d83b108162efc6b28ced1aaa0ee461d4a5b8c2a1834b4b8a5b27d60b544c9854e94b7296c5d5802294b7014430a860d2d86185430696b90a92059c9c9960f14b6318c62a87791b3531569c9960f0c8a20d42ed8c5498c7191441a85db19ce351c6a6974d0d2e318a52dc645106a191c2ed8d6d19e6365c6c286a7078e296a62ad35118a9318e6a783c718c5162e2e6858a995f0b84152c2a519720a8c65a42a5855e0a946a3458daabe0f64ab1458b8c861854306858b0b1a152c2a489eb05b532ae02a910e99330aa46574baf975e3dec1608c98856b0ad415b4ca5954e0b0476f4baf9d720abc64c4483975e120a650cbc7175e3a5a64cceb91d0a0aa47344b47968e2e2215accb5056a32ba113c31b044d324601183cd1301323e22184e300b1322687f8022990b32141cd442d885a3652642c023013e1cda5fec09f05b9016616e8023285e016402a81b5104510b621682af055239ca5fbd36515711f8e63b82b50fc52fae5fb8c8517d607343f1c7e31b9d2fde6448bfd039a2fda5fecbfd05430a846fa4c899e4607346e94c85856a0aa4a054beb9e3e0a8c78e4baf85760a8c74249cf833e31f2493c7850ed6273c83a82a91f29196e01184e9175e21e4493865b1b62378ca3a4bd38b0e562a5d7c4e905bd2eb677482a91de90e562e195510e720e5244ed739007222725a6ce331c320ac46fc4b4990ee06c2561cba32c062b0a493c02310f2249a56fc02310f2196c9214a7d8fc2437a530d2a301d921064209268894f3b9c81d82c3094d28b67d48a2d05620b0c7be4a2da0a60aa47de49759b9a0ac46ed44a7894e3b9a4a5c0ed00450aae1558aa681cf039c059913510522b7a424c6bb00aa43fa3f0c7e11d160b1c82a47e185620abc765439b8fc213a41cd87e1004603b40b486648cb32d24011439b8fc2008c1cd82c505ca0f74293865903620dfc3ba876906362cfa32cc4e30046183c9e289d88c1f4f0c42c439b8fc2008c424860f03620e6c9638db08c1f008c39b8a2d24550e6e011860f0d161cdcaa187e107e20e6c1bf8bd30cb11a2e91c868b055e2982307c0230e6e1f84a4f87052bf625d471181b113b229fc8d1839b0c1e252a3f0c02314fa182416e87370e0a21e4b768baf0d5e1adc3f04a7d80462d34076846b804606c45f784eb095a11ac39b85dd27ae29f25a7c6b714f5196643286e70cb12d360118877169306c40764b47819628f25a1d05b21ce0aa47e44b3f9da6439c1608fc895bb3f2c76a82c121d12a6e0d5871d0e362a6c56e4ae98f8a565434084d6945b28b42ee4aa79c8639041548e4694c30aa47374a2d8e6e29ec19286b72d52581a14aca23087a0a520c0c18124ad1f8660a87e128e108fe011862b047d22ce5d98022852b288c4598bad0529285632d8db0927f07fc5a1486390c61bca2dac5b50361249e951873690c745d431891a31b31) (q (ReplayFast.packedGroup 6 0x11946b480ec8b57453c42a858b8dfe15fa27dc29b06ea0a7227cc8732b491336a76809c8103304454b808115b5097e5a1825f05620b0c7c144a9949653ac54744a787ea0fdc1a344979066123e4008a28855349ac4ba82c3055237ea242ce21058638f2235ca3301962dc222bc1b903f20c8c96541e783ce045c0fc444784320a4c5ec43a384d63d921c9c3931fb2098c6fc439384e209946f0437786ee3fdc1318e2486ef09c4635421d8586087418a869504e209946f7421d85860aa410e818104e237ea17fcfb51ed609ac6ea425f95962d0a12ac3150dbd06ae22096ee82ab3f1c7b9826b1bbd048e3ba844680eb008c0aa807508d6138c307866506be115c03a823f0046208c305846b09c6183c33288b302aa0e8caee8df704aa172c9e3808f06ee097c39581230b5a1c2c64483cd1d7e323c0d58a7d05fe0ab63d48c0e84ab008c23584e30c1e19940aa837f0eaa0e4a0d5c255055a12140d5425f80ea008c332846b09c6183c0aa83a32bba4f1c1bb85cb0eb61cac3ec8ad1091e097c53e448f874611ac01184e31d7e37dc30786651a620554aee8c091746303c0f9871f09f63bcc1578f0c88d7008c03a823f098a055499388b3074608ec0118075047e13140aa932711660e8caee89e909f219fc4a5802317de13fc24793c7104611ac6048c0f0e3e1e0c9d7446b892e243cab7407582aa0e8c03a860908d6252a03ac3a30046138c307807505ca133418d86110fb2199c8b285cb06fd01d62718155074637dc0118075108203b49e3815b0de6129a0aac3a30952055427c858b0952055427c914d074637dc01184e300ea183c3318665108234c42a084a7894e51b40c0458ba29a008c2a7c6f30f2d13e60288c88895345341d1802309f21824301823f11721644988855909520f3424444f98746008c271860f0cc64f144ec861105ca21544b5931082ab19942e185d1229a0e8caee8df7004616140aa84e300ea183c33193c51a621cac30686110c260ba419096eb09f20604420946d094d13e693a914d287202942b0802311662eac2628515079a0adc54a89fb11da3cac406826b21a1055633285c30ba219fc8a69275074657746fb802309f222cc02889e9046e029420693c509d613fc2568515025229cc0aa88f7092e09cc4fd44f98cfe0e8c16f87d509d50e8e6428023229a0e8cb548a150cc64f14332860d0c22161c27c86bb0a9e216427589d91bc61a2a2a7c02309c612b414a82dc8747321401194390cca161c52986630c224f149e080232382564c56683a317f9145631c8c0f169913ee0118e4d1c8e0af41588e45099a390a27cc7331762201442944cdab3e008c4ec8859095a2ca222bc16901d9111e3b48b42856f111c56b42b5856a0adc15d82c11a011146583886f1621112e38586ff05bd111e5fd8a8687cf28c42298459004628ca1cec45716c10b6e2668a1b147a1fdc229820510da28941ce83e705b628fa1f3ca3d099a0f9c20f440b8c5614521f3c7db038a21b44de8a270dce208451d9171252a5d4c45f85050b550e762668a1b147a0814512886d08a626f4517846f0fa2433c20d88a7147618ac39c88bf0a12141443d89c70ba90b6e23a887b219d0a96034802e84ff0c841c1414fa36a11a2061c0c305aa2eac1e6805121fe19fc0a793d90c8a56fc41a84c50bb6019c45c86fd04fe35bc33788230c9109fe06182d500a243fc33f8bab079a053c27f82e1098a56fc9f585db00ce22e415891cb1ae6354c6758d6d19a205ec6b38191032a072c9368c96832b13b40218d3b2cfa24c20a7c6470c8a112c223831722dd030e0a785db0bc20654b2f80c2832b177c2ed936c8187190c2ed80671172053c0ca85910c8e19142ef85e10186296c1f383af059229020cac98105ad053e1ec83cd07b6030c16b8195029e0b820cac6bb05ae43fc00a86470c8a3bc453f8317088d053e32385db00ce22e432282790896053c8e58b7e829f176c1578cbd195a331465b85e90329030e32385db00ce22e432286430b2220d452d82c905c2112c061827f1796053c6b98d61084e2d9213fc5db1ade35743378195884e2da2061cb8100cf176c03392a3264d019e06183d901860f6c03340c785de286409d805f19a62392033c2150c8e178430c806708a20b8413f80c71ae6353c151802305b622a4152819485b709fc063806708a20b846a780c31ae60a8c16d8d9b0c8a20d46c584ed19f2010c028858b073a32a41e682e11ae60a8c01186470c8a17842258d61084e05ec2058cdd186234ac1338a0706de2fe2205c211015e286402f9704873b09fc063806708a20b846a780c31ae60a8c01182150c8e191427c8cdd079a112c6b084d9027e109c542427f80ce162c30a860d27d60b542a7816501d9031e0338451018e1a5c1ce8d470c8a176c16d88351a9a20645c940c780ce1144170858b042a19140638d670546008c16d88351b0e206427d958d0fea0db460240c780ce191c2ed861904fe472c06388a902ce0574ab881f91046102a454c2150bc21854306854b0a9227ac15240c78bb628ec22880c7073b4f6463740c78bb6008c063427f80ce114417080510b16085432282a300460b6c13f88350cde17a440c84fb115213e46638a1911ce22441ce85650ef233c42a28cf29153178464587f50276331c6188ce304ce563460247f5940e) (ReplayFast.packedGroup 6 0x78a091c3450cfa01d40d8802302461b0c22080ed0b0a1992220c4410045048e33e802302461106162852705ca182403a8023044e0f763b48775167d048ea1c867f0cfa01d40d8802301da1b7c3ab87c52a6213fc1eb812303010d1600383dc8583001c252807503621adc642955b229a49d405295330cca008c6428729005a18542b086b90d5e0ba40d3860b117e078c4fd83f118320c540aac7350582055211fc23f0e72174c53642b9888a3e6421642958ba61744288423f8c562b841c082dc83f70cb4a5f41c996f22d4c2498aee836b13fc4ec860883571fec5e84007804606d40038b490b1e001c0d584e90391030633f8a47017e03040118295087a193c25695f0839318240118b250d7e25ac26285fd0475040e0818009020903aeb1c84410475001e0da81ab09d208fc30480b500463104003837701d6072446c83450062013c02981fb1e420f8415c85fd18a213fc37a924b13e21d1c52b8a0517e21a743718151275e1e9cab6871d26a907ee27480eb036a08fc00381ab0c1202d40e484ab06ee2364029802309661934514848f101207ec0fe8613150650343e086b112d24fec58444b389d203ac0da823f000e06ac30480b503920ddc46c8053009e008c9ff84ff10f25514ae041c9804612cc4a893fe81d72d242a7893b036a06ac274823f0c1202d401189df1452202424781c90f321f1435887470046135c02780eb0a022b0a0e4c023036a001c2728a07035613a440a8609081a03b45ac8abd13f616b495181c92cf21974ae6454f836a06ac274823f0c1202d401180071402153c1f04a01969208fc0d584e9036a2804304493b836a06ac274823f0c1202d401189df091e023c209893b0f321f1458b86bd18f9281e564896493bf008c0d584e9047e18240da89df011e104c43c8633140e2b843e24a0789d218240478a01816a24ee2748609000e008c58b8f211275277e0d5823f09d218240118b4901da4a8c37989de93e30d84225924b0e8e09c47c987611f29277e5618746847f06d40d584e9004625ac5d984c513be08fc11d49df96924a4a11dc23b004525d638591ee85770aec6da4919857a0b1c6d442ad857a0ac47974237855a08da151c2a31bf5183679b82a31e8508ce306877f0465183686b877920dd0e2683990df0eda439a11bd683046e4282156d683057a0a8c82e42378562409a0dac4e90356180c16f8051004608dc04f8b2318de13941e6844300ea2d24af89135158106ae27480230c1a25d441181ab05ba1aecaff896b176606d20d5c879190a06ac2ac870512ea208c30684e900464a8c56f8a53179e0e2448c82ad182925d6642802312ea1c1443c87331442556a4bac023190a183427482dd0e72160c562497186ce4d1245cc3e10059196e4e886988c1b32142c386610c1a008c5a488b90cb6039e02886bb01cd22e664285870b1206ac274802318361c149ec88b912e22d2443c954514c219845458a931046184c1f08f211f464e3c58095db0f520d8484d497197a6321245cc0b50046153e5a48b16890701ccaf94441a64e4a8c45c4411978e120c65041ab800e0f340118981000f13a40d5800707a21822003c1ab000e0f4641683d12849001e0d584e900460b7c40a80b507a210444b284ff1452001a208c1ab07a2008c3cd8411075e2d2455e443f8eee1e14839441189d20b7c21f81ab09ca0f44208923b10f22ba211ac153143506ae2a78c8509d2008c03a88790356562c2c382dd056a11048db843f156d06ae43c8b490a9e3214274802303564a8c6d28a151046069c20d80a507ee25a458087ad182a289c2c382348357153c642887909d2008c951840d1b4a1bcc41181ab182a0ab4a3841ab8a9e21e40118b1f190a2d2403a8587157a19841d9860d0356196a15cc2b92bd90f261e48f3c8af725942bd84fe8f130f1c1e48fac85731e2416182b920ed153e01184e90c122d2407684e900464a8c2a7493b89d2182401180ed2546576c3798746926f098c805492190964372487c8bd15e11d3e18a874e91ef0c04423434f80c200e4043834f14162252476d4c7173d21de43b87770ed63f2243bcfbd0ec23efa03ac87700e9230646081b116da008c6428b65289a03b443288ed0e3a13a476b48ed9462008c6428b6501da5792460d2a316c522de2f48a3a85d7308417882eb202508d611a892102a6383a3d0c7a1266108d60ab8151046921062608840916715fc42d48a98372593242cc0350072395a42ac00323665b92429c03f0d4a15b44b84191839a0642420c1c517b9205e2748416901b13a420f4805917a2e8a3fad58b0cca264442e8aba8ceb2bccac586650cea26423ecc7d91e920f0c7ce47d987720edc793401b83d212dc5ed801b08911f563ff88168f73013cb53910f03c228043278d9f0972288a244c3f709111eceafe82e4838f071c5ee4797817e45f237bc6b7105a1bdc2bf976080531ee43d9802908011d566f28dd1028a39920d2c8d711625312015c21b003200ac0d2471f885a1da434546fd90ba4b1c4388bc08dbf453494e85c325ee4cba34bc5870cc91a569f987c72dda4e82337c0092a0d199e35586ad2205194e5d78eb88c8735e46be87611af50dde10a821905bd0bfe1bb82fe8c2b161c39b460f83e604e4527460b8e6e161c35c805a8bbf194c8f245d596e216e45b945ad8c12))) (q (ReplayFast.packedGroup 6 0x18c0978eb3015621d407e859503e643241988445109e1e0c87542f380fa1c2c83980851e1a280c46888c502da05d405a82f309aa4324198829923fa232c7d642f3816a02147868a03238623bc13482f5025e0dc41a790d30b0a196a042c12f010a41cc21f816102ba386c301846105ee403c7b08a1713aa16948b486c521be43247f8827309aa0184179920c85ef10fc0b08e1b02ba3acc01980850c1241cc09790e707121ad48e98ff10dbe099c03082f70751118621f808502ba180c83990eb08c21dc48734461a1d63d843c190de887f45d486c8085087e437c839877321ce093c003885d121e044c0888c5e849f4364839878721d502160b190d9010a43ac9e386f30f02437a042c0851f5a14ec18c816302be386c097824f09d2437c1be827108c201847f883392e3d093e0428fad0a76057c70d815b1d6600cc09796f91fe2098c2f891e7112a225c8e188c5044a44bc1da8669049e0f8c40b45f1a49617c2042c53b02b63acc0b190d902be386c8d282c91fe217c4030867f0d0e02144b590d2810b1b7c019812f010a225c499975b105e437a29dc15b1d66058c86c815f05ca14ec1ba8813022225ac86985930ace19d229dc15b1d6640fc05682e502be386c019816321b204bc29d869521a615342b391d30d6a3fc436f8061010a225c45080d10d87183c1be469582b60b940b186c30d291b7e0e695ff1ea91b0e0b1815b254614ee17286c321a614ec8d846c39d66436427b85670b262dea34ec27304da437c4f48fac8d2b1ce4993468582ce526c304465dad72436427b85670cba313c5c3465da7da0f644f790e88cb7014c077465984ce09cc7f896f921bd183e00390eb00ea06c49c380750362008c30780ed229a49d438380811c35183e03a90eb0c1e18be04f81e28c1f0b940118eb306ce41cc307831902663c32307c07503620dfc011460ba78220c45a784f88abf12e492d87c88a131d7cb9b891103d212ec40385db283e441c3278bdb14461c3c3ea89c70a12157a2ffca4d1c4d167e51f886526a2289c2cf8a3f0dce49d4ac5887b0b6e17fc515974b146211d43fc8311135a07fc3129187147517fe23f8c668b3f289c3739351137a06e43199261231228c451e84530fee208451d958f199201bc515838315aa4a64517457ba3123d2a2bcc57926a2313494586fd147e562c2db859f0f1e1d042bd459f8b6e28944bc859f0af711049ad45798c66081c57193510af22bec8c48af910e215ec57985bf0e321e442d6c97b12fa23744ad8915220a07fc3d187a92b022bda2bdc2071b4515e61038da3040e2bcc2df886926a22b8cac58579254a25e447c948f0c7a2bc42ff85c726b515e6103874126b6555c5784569943a07fa2a7cf8f076e419a2a0c91b01e102ce05a80b3123647ea1b1c7d906c514064ea8174858730ec1f6839c8103008c0768501058649d403a914d01021bcc4328568858749d416185019296453458442c3804603b41608075229a020401186e70de6219488e82c305623f1c9499058858f140482f82c71d25140615782b11dad1396317940d0fbd041e083865a89af512c5cc44b39c6e24dc7e242eb85d6308a063c0af018d12b63ff953c854b011c05882a4894b01b4a68449d8a8e43f2014c8570052254a17cc2f903e613545db4493807a30021cec39d16ed118601b931c88ab0dd457f44418b96171c51a443b8d0a1a4c39883768837184499e439b80b6366214bc1651b310a4e5858b0d160e2c445938b1281d728ecaf28b8680b7016c00392c71689016e00392750046016c22a8461000e01d40d888c10836234c0758e231cf103ae003849d09d650e407580750362008c3e287c723461e6c1bf967b1849016e075802304720a4c14b8007287203ac03a802300b61f14b7493f30f8e12b48d195432e8a1ff434a89050d121e6c2bc85c315b24ea43ab8253156e262c21d83150925094e38f821e80b7001ca1c927504a6008c003839b190a19942c1866324ea45341498297287201d40d8802d034e106c2a0837f014a0fdc02d83cb11b227ea1cdc007106e008c14982e5058a0a5c1cd800700ea06c4011914d24ea121c9958a9c8527001c075802314920b0414984ad094a1102256c007287203ac01687c50f8e1a2464044a5906e008c1eb80750362453493a80a50de614540c0808110be303a149c2c1004603ac14b8007287200b405a9181092e1f1414984ff22de0c54220914d24ea198c379841b17e61f5c20042938e1a001c011829700ea06c4271837f05260c5493a86630af6124e612841a888301d432c4297800e03ac01184eb04720a5c16082df016a291c225802324961d1ca5191f920f10b06003869719090a5e0758023000e08e4275860905ba1c1493a82970835048e382873281d7001c0118123163a01d409186bf0d7620dc35a802314de242433f867d03620b0407680eb1326138c1bf8441224a0c9c551875727663afcb1b81e30a2a183c78d4441904620dc3d6802301da208c4c387a9168e23aa160c07502461afc35d88370d6a008c53789090cfe19f494e914d0eae449441187ad0f52316a091c4410246001c93a80750362008c20d83f505820dfc27544418246321435b955b000e49d41298075024632143578729000e1994011861524ea45340d8841b2bb60b041bf94708247001c091434580ea) (q (ReplayFast.packedGroup 6 0x18c1808147020203f413e90c90b2a07c42dc84210992213c9e080fa832b063c011800f24ce386a0c7c045001e386c0b590d900ca3acc042818f1e19064e022800f1c3605ac86c80651d66021478682c9031f27ac4b590df2172434a007c0851e1a019475980ab008a017c019800f21be1ad40c7903f059246948c2896b14d243fc7f890e721a6005402a820f0d9613b47aa8bb3079a43a485986a902f61e54969888d0dea23fcbbc829a831f003c86f86b500ca3acc01980851e1a017c055812f23a63fc418095ff1eaa063c2f1819321d217a486991eb264e0f342b090b302f625ac108829483270f6c1d3418f801e437c35a91d31fe257fc7aa818f0046064cb5b8195083e463c20b84f10f8d06568e98ff10d6a57fc7aa819323d6434c0428f0d00ca3acc01980ab025e43a435480cd114624d427e4193810a3c340328eb300660ed41e690b302f6065433b8499032623820cac17b042200cc02f80ab10fa227c5e4418f801e437c35a95ff1eaa08440328eb300660214786805f015625ac5348bb321a60f3487484ed216605ec43e89310ef9003e0328eb30066021478680ab008a09ac7f891a5207e093c0418375020a42cc0c791eb1656434c276869f001e13f449891af2cfa0e3413e400fa3d6434c276804506ea021478691a5207e008c6b7800f020a42cc10880651d6600cc02f80ab025e178c0ca8f5503b23ebcaff419582f629920c7c045010a3c348d2903f01060dd408290b3049e08440328eb30066017c055812f07b20f6c7aa90e902f60654869818f0bc64c9c2b0829581a2228c44f8885235e32ca0c7d0b31eaa05ec0228375010a3c3481f824f04220194759803300be02ac0e689d3031d06562f48194820b0f345ff408392d62ecc26290d321d23d542f4819502f642cc1e6848880cb01140428f0d025e05940b48e1b21b2017c307806527d60b5486f8083020a09ac1be8ff1079a0c544bb8321207e40c45dc90e6820b01140b28e1b00ca020c082803507b23d52082c04502d2059470d806527d6437c16a860f010a3c3402f812f010e22548e1837d05d2258cb8f83211fe1020e5d582d480cb01140b28e1b1f5a00dc0b490d9010a3c34097810505d20a540328ff1010640fc8c0831721ce43242cb94b503e6235c4588102810701140b28e1b006e0a540328ff105d2183c0428f0d00be05a486c812f015e020c86483252c7e439a041c0af006e017c2fb81f30cd203f4457919b23ba2264115824901060ed41f186f080cb01141ba82e9010a3c340b28e1b00be05a486c812f042e0c544bb8321207e432487380af03e6165c7fd80fd206222bc253889900ca020c2d98947117e2e9214ac04506ea183c0b490d902ca386c0428f0d1ade098c1388ff121be0c544bb83210daa40fc8738ffb084240c425384092da64c1c20e41059f5a183c02281651c360214786837d059640fc127810515fd093e1848301060a439c7f89485219104166b7826304e23fc486f94d10de65464318847281171dcc86c4045808a0e241278ff10116386c839804521ce1dcc86c81670c120414301408b810a3c340459073008a439c17e826715fd093e04580851e1a41cc02290e705fa1b54a6a91d31c363eb41368afe81170114873907306ee0214786808b1f5a0b7c30487730ee20e2486c90eb02ce001c70d826d049e3fc419490c909aa07cc5d0894d269a1a62127c08b1f5a182402290e720e61dcc86c81671c3600dc136812f0aa5022e042804501160d04082d073008a439c3b9838921b206d4afb8104836b27a41674105810a05b2045c04523a60e22022c0451fe2022c8e990df011601147f89073020a180c21f808b008a3fc4082860300a20214786907306ee386c13981b5066e432434c84d503e61e0c8758007174106d6839808b008a3fc4082903f1c3602140ba81b50c060144395824f052a434a127d073011601147f88105207e386c0428175036a1b643ad86f50e5609cc786805f0c0602bc177812f0072021c44a91af16460a020dac273010a3c3402f80af05de04bc2ca85c90b8a04048d888af21a6226401c96a4820b1b64196916923fa5354b08408b808a3fc436c907306ee021478682df0c12112c19680b5193e17bc06f829d004612b404582f92d8212d4864408b808a3fc416f9169010a172c0ba4045a0e60214786808b020a06d47d682df0c12038c12788f3006e011470d82f3a902434a127c4df09aa43ac864824b866225d20dac35f011504160459073020a099c1308e1b13d63eb2082c08b20e6021478681051c3627ac16f8609089606d44ed8167257a0cc412790c9000e13540f98ba0820b022c36780851e1a41cc17a8063025e01f40ba816d1a66434c01c82f30106072c0e68f5513d23eb416f844b036a1ab44ed84210662432426a81f3020a230c11583b50f72092c3ab41059156247408242f38116021403e816d0d9e3c3483982f500c604bc44a88ab123a27a416f844b036a276c2108331219213540f981058936041441c85950ead022e0428f0d20e60bd486f8a0311ae04bc179903f04d21b2468f860305be470c477889b05ee059c70d834f06e20814045434f82ce386c028907321be09a4097834f21a61b0414a42f7875241ca179d07321be0bcc70d82f7087f059c1d4c78521b10bde83980851e1a280c46b88b105ea) (ReplayFast.packedGroup 6 0x22c83980450e76003c041831900e23662041c00f05ca020c6cc40898606530c46b889b00c20222022c08f20e6022c786808f0192386c7d6804505be040c0478131a0e6003c3b88365000e43aa081d073027609b402f82fd0e7603fc46188c5238623c48ca83711fe20e2483984d52322432207fc8cb0452437c69990d28193023c839808b008a011c04782df016a41cc7868fad001e03247f8806304c2465446888c501fe08a461b90d281ff023c007846481930114047873b228a0e22047c0451e1a3eb46b7808f1c360344165903f107623848ee80c921b203fc080d0fb1fe103fea5a80fb84ca57dc86f40c9811e386c02280d105961dac86f860f008e003c6b783830192539c2f585330939032639d800f1ade0d1c8c680c90de61b4495540d1801e033e3078d98811f01147868fad001e01f40438d99059640fc057830910762384472919b1162232c86f808f0452434c69990d90b2e45e2047c2cb207e20ec470919b1196437c03e8087006e098c7f886d5011e08b4355923521d1023e1318ff10daa1a0c81f8d6f076a105c20283fd07ee40c47fd96eb21b1021e70d8085801e020e2748080808b3c347d68eb30c120b9402280831c36183c007838300be04c405582e9062e0c5486480871fe1020eafb82e50c123eb400790df010609940428ff081070b94304800f0106021618a860f0705020e7d690df0d423acc01e8609001e3fc4a5a8fa711a20ed4462839b25b5011639d971f008a386c7868eb321b204dc2cb803d0156455c7f88063061e033c08040658a7e1bca022cf0d21b2165c759813701561cec3b590df008a3c3475990d9026e003c86985931522159c8a98a98808b4364359806504c60112032cf0d032601168ff8ff0801f034470d80851e1a017c047808321be0194759800f1f5a00f4097931d01a2386c07d86c300890346022816b21b2023c04190df00ca003c17280851e1a3acc055812f01a23fc40c990e701fe040c11340ff808a019400782e5025e02147868eb30156023c0b590d901a23fc40c990e70636020c86f80631f5a03fc222810382061e048754103808a019400782e50636023c0428f0d09d2213c1be90c90616115207fc6890cfa086401e80ab025e16542f986d700464b6c46186fd115622f407f40d1808a05ac041816e811f020c86f800f1f5a011413882651c36063c7f840839ade040c041867d011e3fc412c825b00f243f431886f2811f021478680d11c36017c08180830d66434c27686b121d21a6c33f80651d66003c7d6803d041a0b94055804504c6051c4628881186a5274b6f8179076a0a647aa801506fa023c0d14147810a3c340328eb3001e3eb401e810301061a6c35990d301a2386c131814721b22344a5a90e70b961caa0a3c567292e5ac2068c0d1028e439a068c0851e1a011408184a51fe2018c0b590d901061acc86980651d66003c7d6803d05ca04bc395920f0b2a034418590c922b61bca068c5670156040445688a101a201d41be41478206020c35990d300ca3acc022816b21b2159c2528ff1012a0214786873b061e165c62496150de5040e0328eb3001e3eb401e82e5010a3c340558045025e0ba418d831721ce432407d8e1b02d643640f985970206033e45688a1019e15842b382f281f702147868065001e0b9402283151fe2018c18b90c90636439c1748fad1d6602ac097808784c60694a614083810a3c3402291ff1fe2018c0328eb3015604bc0418e1b02d643648f090e70d960c3c2cb81010ede22bc87591dd09d21bcc128809b0d99020e0428f0d008a47fc7f88063001e3eb40328eb3015604bc13191e121ce0c3ca5a88d7113622c4a6780fd03e6081486484e317bd003e043800f23a603ea007c0831eaa437caff8087039a06540428f0d028e386c00780651d661b0486996b1112e24ccbad85cb21b1021e0ec80651d66051c70d8033010a3c3402f800f015604bc1748101115e226404341d981063d540228595032a07342628374839b03ec873800f008a021478691a5207e0c2457f419581063d540ca872b2bfd06560a38e1b01063d5402a80651d6601140428f0d025e0dd418d832121fe40fc7f886b511ee437a0a3c00f010a3c340328eb301560114097816b21b2051c7f8819321ce07340ca859503b240fc1248375064a27ac86483bd21bd09260a380fa83b330e418d867d22c9073609780851e1a019475980ab001e01140b590d9028e3fc40c990e705d20c04185903f21920b244eb86d709460df20cac0851e1a051c7f88063001e019475980ab008a04bc08088af115a47748df824d0ce21b2486f86b513d630e4140903e8327018c187963e828f01140b591d302dd020e022814723a6020c0c7c16b02df37b4b8f4083808a051c8d2903f001e020c0428f0d049e2bfa041ce1b008a051c8d291d321be40fc0428f0d01060dd20a3c00f010a3c340328eb3015601140978ff100c6051c86c816b1c36073430794cf112a470c45594b521ce03ec1748325049203f4b1e8b0681f703ec7f841479fe2019404285b702de021478680651d6602ac022812f01f60dd44f5896b21be408c86940fb8c1e003c02280851e1a0df457f82c92081003e0428f0d00ca3acc0558045025e003c70d816b21b2064c81f818f00460dd40ca8f550076033444f91af115620ec8738ded1fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x180c6b781011e1a41cc81f82f10df6000439d800f04821b2c1a08071242d004e0199073000200dc03282cf1d6601cc7f886cb00fe3c34735813501562344450801280ff012c73890e9001e42acae385430a72075c8698f550bf6052c45b4073806e00cc39d800f25820e22038c34d14a901960199073008a052c09f8eb3157e3c32022c001001e289a019c60f006e00cc164803b801e3662019c033207d004e0098036806700cc70d860f000200dc0078d9905aa3acc0a28a268067000401b8215001e012c30780651b323acc01d80331e1900ee5838a27040e2b8c1c18323117d00ce0568037107604cc47291a900270334001803f0ac2526c8694001801e004c019860f1b3201147868037059240fc41d88e52352019475980ab026600ec00080cc8077004c019860f001e0114786803700ca3acc0998d99059240fc184883b11ca22c405580fd03e2264451986e70af100ce009803701a200cc164903e806700dc00980451e1a00cc0688e1b1d6620ec47291a9179100ce00782d5010e3662009c0451e1a00dc0079073002600cc70d805f027609cc34e89bf21be0b3c17186b52bfe40fc1e68f55042202bc41d90b3006a01ca019c0370026014483980451e1a085439d800f0066034c0528ff104d2437c0da8545099a436421a8a74806700dc009800f2526076c007803700260144bb29073008a1cec6b7903f0066437c1348ff100da298c5eb95cc8067075c7aa800f006e004c0288e7121d201147868d6f13d24a1441d946b11c247c48694013806e004c70d804b008a3c348398eb3026a003c019807123b657fc1da83cd1eaa42cc0bd8213007604d44df80ab2466228c45a8885031a01740e5809c80e300dc39d86b5071100ce9f68eb320e6003c59284c512d60d744c982231476141c307846a8027011478690731d6604d430182fd006e003c02f827304ce00cc86f8ff10d6a1b548c895ff00e243fc11c835d002653c42068a3280e33d540228f0d1d6602ac01b82150e76003c0118a2b050e0a2c2008071079a0fdc07a4071a192003c4df90b3042605ec44088ad01fa07c425488031b81011601b80451c3601c403f90730cb2180a03fc037008a386c038807f105e003c01b860f1b32386c3398ff100c2020c7598689010a0ba418c8323207e432437d80ad050223848ee825107c60f9485983cd27ea5ada042c687006e1ad470d86731fe201847598033011640fc37d80ad06060224042408b95a20b22044c00f23e9021634486b52bfe3d543398ff1041e003c04283cd2d6e016c00b957f0762220c6214085a07e42cc221903102f60a14504970480ff011470d803700e23acc019800f21be09ac7f8831f234a251469a8105207e19f486490b3088640c410886fb015a57fc1838a71050a28247aa807f00e748dc4704071801e01c483982d5010a3662038c0510162003c6b7827304ce437c7f886b5184e01cca788c310daa57fc202840303821bbc9cb9167130a03a2022c037042a003c034804b0142011405882a500ca41cc04490df0a8a00dc022806520e602c410a82a50112437c0da80708113003c02595c7036e01a405086351ade09a47f88d352b9a4fc487e851b294901c601b800f0096571c10a82a5036e01a405086350e7635bc35a8c270a6614fc9ca81970c425b5c4c29401030a1c443ce840080cb183c14b82d4808b00dc0078d6f008a01c40328eb3006e0114038800f0c1e3664164903f015a43647f8888911ca46a4b8a8f550076053406640719d66003c02595c700d2028431a8d6f20e6180c39281b700e23fc413490df0a7e434c2c9865c80e30cac53140459d66003c01b804b2b8e01a405086351ade151429890df008a41cc30182691fe243f4ac44045806e003c6b7860f1b320b2481f80ad008a019618f894525725362022c037001e183c6cc82c9207e01a402580a10a72434c7f8888927da5c5447090e923e23d5201bcfad008a019401b80711c3601a4044860901160b92044cd6f21de437c132810080e309c41368263011100de01b860905be41cc1bb8065008a003c6b7810300e23fc4241808f054a30c470d804f128e05442d38a1a811f24042d08483011e4fc2038c10300e200dc304804501fe386c064941281ff00dc304907300ca3eb4528924f01fd032601b8071020601141bb90730c12032486482df00ca35bc98485a1011d032623684d50192386c15293f12825040e03880370c120b7c839837700ca01147d6873b06560cbc1438ff1219213540648e1b054a4fc408188d1118a08a48698d330711040e83984d5004623349d68ba0819305445f64071826200de01b86c300e1020e36586c70105023e05d81f7087a0912038c023006e01060078382806f3eb417480411c36011418f8ff1298623444628037001e019418c82e501fe01c486986ad04560ed402d8a7880e316140298b9c8083183c03280451f5a003cb8a8d991eaa01041c1831f06323fc481f82bf2bee230c96d90de80cb011439d80711c364664b8f8fad2e2a3d54020800f0c1e36646b7806521a61ab404582e5008e4a1491a90e90f124f22045c60f001e0c641c14089a0e6020e86f86731fe101c689c8071011641cc0228fad0ce63fc41318089010640fa044c263004600dc15f80891186072c11283b5083d020e86c800f05963acc0a48a2680e3) (q (ReplayFast.packedGroup 6 0x22a047c03b011e321400a82c1068a0fc2047c09f00760b940478022813f00ec011834507ad023e00a80ec811712146ef40879bb61d8c6ee405992d613145d982228077022c0438007004625ac04f8075158a208c01d8c850d76212493a914d21fe2c9452980591922138c22181e30c7619ec46f82af0b3a0ada01dc08b010e001c011803b00ea18ba045c0231766021c4b58ac5011e131411d84e31046016c209808b000e027c243834527662a6c269408f813e481a045c087004625ac04583cd00b5022e2ac8590810f4a4c0118bab0826001c0118b230d7e27a49ec809f0102252c8a680a50a2901ce40385aa808b01140008f33054e3cf2032c0650546382a032c2b1057a37ca022c2ad0c19010648c8e0a80770b1c60b40339e060ac4777402b8b9e00ac3da88308057173c2738832802b00ac00a8007008a550c2da914d05821c1c04082a8805700540038045043e00ac0fa922a8057011400a8007043e45340fa974505ba001c32988630d16094c01980cd276651b200ac041002a036c070803b0b1216042c38065105220b40438045292654ec01586612cfe032403983e1188607bc08383f50839005601d8065105220b40208087008a023c951808b019e005400b96a9057230a4aa6924700ae07bc1f084390aee194a067c08b008a00ec0328829019e08fc01d8065105a54ea067c04501164a8c01d806500821ca42898c2910e60ae2045c0412926107404388d505ba01044ab80450d1600ec032882d0ba25aa44a68e890ed610b419286530dce022a066caa705560abc65240c982fa060c1f04065a782010601d8729010e0114020806501920b7410f808f0702033437e87fb0abe20fc96b91b6819b010433240c980821a5c01d40658082019433240a18ffa20aca2140658082453401d8729008a02742c38381043e1bf443f8871141d010602280a1008a0324022803b105201041b28abd00e6033489a8b990b4e36644e08c7717d608d2020c873007620a44168087008a010403280cf07020b7448d809d0a8202cc55e91fb07c20e044e082dd025207bc5cc839908720d947c58c770316311c0a1813d13062eb2067c03b1052033c2c38581046200ec0678065008220a44168087008a191c07883e10ab610e45ac94a91b320d0a067c0c90089019602280650193366416e40658082011403280c9019b366448d40c9808a021c01d858110522af443987230eae1b64222882d0c9e44d407883e103de10e46cc833c80cb2d64a54404190e600ec39180450b86554402083810eb20b740668b592be5010601d8829105a1ca43918087008a1d4c0208abd189645b4521811b12361504923808508020e840f740418b86155c02282dd14864d2a01dc2df00ca00ec067804501924a8c02040c990ba45d437988050301020e1028af0807713e416f82e525460324070815b02d2589471886910c26020c0fc803b2dee2612067c0452b4a1bf41eb40cd8aae5a22045cc07295e23b2043c0872926022602d841e810f0334045883300b6021c04480448117016c02280cd0116021c40087fd0dfa0f5c10f882b1c562af41d840cd8116016c02280cd105a20a406880cf06ca1d346068bf50791034602d8d990089033e2a082dc819b016c064c0451b320b7a050cd99013901060208b6e813b0b742c382de811f0b8442882af1931022e9518b4481131bf434b821e810f01d404382df05ba161c5ad4087810e00b402284f92d521c8c37b838129261062043c087008a1fec439860b0bb9021e02292250701021610d88b881070c94222407f84d62272039c7392b1626aa032c4f900c9011639782e50e5e13e401186fd254601145b74071837e0c8c9f84065a546170c2ab95512c9e0e54193965c808b4a8c07180412546038c51a92a30412594c5c192a301ca18cc0dc958b2c9e16dc4f3804508da11d423f913f117e2cba022cb7d0ac615744bc91d1161101061c28a3480770b9407185d10302097c3b58a2c8027517c83882611f55003e14e857f1939000600780130002289a01bc00710f5000601d80230026003c519836b20e60004873800f0076008c1c18325006e432201dc00f06c2033c8394037801e1354839838309aa41cc009800121ce0ba4193832106363c347f8903f03e6018c057803b01fa22bc45691dd237e1264b4d867108de0942009c01320e60114020801320e6000487380650b4a00da032c065008e010400983770002439c00780711e1a01a41529435261252a40f285cd06764b2c9864071802604fc83940658082004c839800121ce3acc3018135121a3c32022c1511c35010600991a720e500de09f8f0c8027183c0094033864e5cfa009c0130066386a009c013028a3aca019c0331e1a000487384af00263acc0a690d88067004c0998eb28027003c6cc80131fe2000487380331c3600dc86c81411e1a0c9c020403785aa3eb400090e7230240fc00780371e1a01147a38c3721a603ec85a40458a8a14e486f90b721a500de03483270b4a5012019c2d51f5a004c7f8800121ce003c13181530272436478683270b4a516c5f090d30ac23842009c00121ce003c307827e8003000486c919301a2000486c80131d66053402240138002436401b82d5232500060008e1b006641cc0a880448003183c00080690066004c301873b21de0e22000c0330026) (ReplayFast.packedGroup 6 0x2bc4319928b24c22e044388b6300ee271cb278b3316f611c405040c1800e0324438890f018207c40648b812a9a01da060c0c910e2020c5c196a910e613e47f5954d25621e8c33186650e262ccc5be8b550c4616dc06d87d125021f9a041c0c901062d8c3fc84750182033c5bf40c1800e20e406480c127462bc4aa6856301062d8c2d889b512fe1ce42db91d10101030606480c101062d8c5bf87f908ea033e312886903d5030606080c901a2461c06740d181062d8c51a80c906de0c440ff40838192034455780830192034455788d316aa082451a92bd01a62cca068c0d12e962ccc4698b5501a707b404040d1800e03245788869117a29da060cb81107203240d78af100ee553406080cfa6d228d2066c459000103260038b6e803717e440081a1003501ce25c887309f25aa435b80728143114caea8359231501de4368b7d01422bc45bf86250f5201dc5578633037203049308b631a4626944ad929f16aa168cb87929526425d4c32389208183203c05fc03724e901de5bf80bf00ee2e0a05fc86d017e2d544698b6308a61fdc07140bf8f52189443687d103664a7c453898d16c6240c488838707de11dc59992bd1c9102865be80a110da203c55789e715e206e493a958b2b1e00dc2db8cc924c22ccc5b184531bc624aa050c62b0bb621b44078b7d13ce2bc4a1c80a116f600dcb2080bf16c6269c22987190b7225fc06d800104122ccc39b95b12aee2794a458a3502220dd45ea8ca6817f2dec2ed964126ae2d8a050d6251c91027e439865e8103027c04080ce813f001c4388b068103001c583820b144e034c58480812aae2c32040c007013e2c1c04080c1161e461c580845b09b6082c51380bf10e62c4c3e780a109a216ec57f40c1800e2c2404080bf160e082c9a88a2710e62c4c04f86252aae2c341038ae3037213443e5855d17361c4c4c680f326ba07e43d1928e817f02fcb228b08817f02fc51393c7161102fe2b0812f18f50286003808110022c1c56980d0813f001c040809f01422c4c945841c8143001c04f8b030fa22c1c43888c715fe02840608b052e9602fc57140c1800e2c1c04f8b0308f621c42d889b9161224b48ba8c6c8143001c20e809f800e2c1c04f8b130f9e028457180c11542231c57f894d18b9030600380a115c61f3c58380c1118e2bfa060c00711a62c14583894d081e4d441888b00817f1e7c06640a1800e2c1c103952f144d027e0038b0710e2020443992b1119e43945718de3278e0332040c0070102027c58680c916222c1c0d78ae3138e55342d180a0813f001c5838b1110da038458287f7013e02fc06080e39bc62082060c0c101c5036e1ac921a8183001c04080c9160e2c4443680e1160a1fdc04f89cd0ac2195438c93bf0b7200044cf95772b620304587862b19ee27940ef88bb0c0a1d1457f40c1800e038404f8b05160e2c44040886d277e267c2aa86550192195c2ec8641132e077c9908ae28103036c040800716222c1caa680c081c74a8c58540e1800e038443d800701c2020406d85cb160e2c4c071848125ee0752071cae311a60322070c00701c6038457140e3800e2c1c0d78b1081c34984621891081b7001c0408d41000e2c1c06d84d90525036e0038b0d16222c4c3f8845101b62c2c38c85fe81b7001c6a080818102033e58592a31611020600380c9160e4d445138b1308a22c4438c85bf053e47640408b0d0f1a033c3a18aff02420342067c0070192289c589845116222c1c58485c1019e2c2c14f808081a7082455040d1840e2b8a040c00716222c1c4bc897b11f223744e595d51d1a2bfc58280810ad1033e0038b0726a2289c8aa85c10e7606b2064c00716062c4458380c910f62c4c23d8d3928722c3a064c00716061f442288b1101922c1404f89a1017d032600380c915c62c1c9308aa118ba001c25d81e9160e553495e89af161a07f457f8d25161503361038a26817f001c5878b07162221b44e680bf1606107420b9581139e067c3d194392b1606bc43d8ae324c20eb42d38b05013e4d4429c846f125d02fe58780bf081e082c05040c9800e06bc58340bf800e2c1c588841f017e03060d78ae2817f001c0de92752b1e01bc43d40a1800e319204fc007160a2c1c2298b10811f14ac234408b808e012c304408780263f741378f688103001c629407f800e264203ac32d05bd016e00384148077001c20e402b80c201fa011c6fd000f001c03a81b0800f001c047809f01820c6418d831509c60ba410c803b0046016c03a93b3082627ec04080c9190a12842b0914d0cc619944e18bf30b060f2c0aa81e30e5200aa040c09f011e0204148805b082601d401182c109ae125c0f1808a8103027c06084e3011e0c649d9805b082627ec18d83150076008c0508c1b09fe135c040924b01160f2c10e80868143023c0118965013e030427183192766016c20989fb2872103403a831b062a0ba401d80c9190a128453f8561004a02fca32944b0cc619941e5967f0b0602840f1815481930b140f183dd10c6149a060c09f011e00ec27584ab0652016c20989fb258e59e204fc08f0076008c02d8413013e4e1426b808106fe310204fc09f011e00ec01180c906fe048c27582b50181032603a809f0076008c0f182c4813f008c047868d1446027c57288fc813f008c13d808e811700ec01182c50102))) (q (ReplayFast.packedGroup 6 0x8f434081011d16084416b8ecb0df23ac417481df084210942138ebd1d520c8c18e83b11c9639ec0bc80af24a9077e8f58ec300723ac4ad58ecf103208f434d8e8b2d32238447189350a5611a41e383bb1cb23aa427e85e32cc107464708935030a0b540808e8b05ae3b2c02595c70366073c93f91eb1d9e3b0c3be81d71cb1073e471852b1d620ed408cc11908d106ce7588421084e3aa41e9890b1cb23b3c1e681a5878e07d20a3c6f91d620ba44b08499084a392c1918ebc81f71be4758804b11ce224407d927f047a3b3c34d921c81f73ac407d811990320f6c76740fb876a238c29588e711221be4758872108d21a8c2138ecf07aa3aa2071c2dd056a262a050c6092ba20b72039c51b00ed006e0a38007003628ec05082251436189c0398a31147e1fe423a8865135a029e3738080814301cc51880a708a6028205ed2c700ed029e4388073146226f40538a2f017a286c07d82051476289495884c1147a08ec6918a2b034a356a05ec633014e28bc43880731462462451e8f4b144a006c2d19295097a03949658a3b05d24eec51b81df01c5029e0398a310fa2029c50d8633231228f47a588a7144a006c51d40a78fa201cc518887101f628ec4d080a180ee49cc51e407390e201cc05087cf147d028603987d1145e4b3c51e88d3215d01ce053811900e628bc0508a2b118e28fc9678a3d24ca01dc51d8631003602f2050c119000e5d2c50d8373010101ce0d98073147e02840e78a1a836707440ff8119014e28ac0d988c7143628fc07d92131475074608c80a703a2286c0f08a2b118e28fc07d8a3b227649943d196a9147907860e88a1b0232029c4de80a1147e209c07d8d07147902861748205144a12dc23d93fd01e602849dd41d18366073eba58006836718cc0538a2b118e28fc93080bc8233266449681cf00e628fc08c848108f606ca08cc98d11f2210c08c8a3880e726f403780731899073e0538a2b034a138423b847d036728bc4698a24814f1374003801b11a628ec51780a7145606cc51f891124c2299c1c38a1b147a1f446b191df24c906ce0538a2b000e234c51781e909b2134426e88390fa646ec11289b3136a286c483897f03660fbc1c380e5146e046451c954f111e1c640798a3d2a7a4ff45f4861903a10466aab8076814f001c4698a2f09a213749f392bb147203cc0378a3f0fa6028644780e5146d01be4038a6b15a5001e03f80810dce001a00dc9bd003628c408c8a3d07ce21bc0538a1b03720894ac780e500de332451b8a81014228aa08cc01b146221c49748a3f044a04642d88a1b146e26cc314895b26ba50cc03b4119937a21c4407801b146218ac4dd85db0bc626fc51f822508ea1fe43e785b1143626cc4da80a70c52256c483897f089e26b49ae80770dca1b8c2fa81cf0b9e253c51781b302320fbc38a838e839f006c51882251436029c22781ff147e01dc2d889b512fe21c461e871302331364aab954f1471006e2ed81e901ca006c51581190ade200451f822500ee286c3d889b311a627cc4838a2f17d20e1c6b1411981ca28dc0f4862b137a176c51e8cf70e32000422e81ff039e201c03b84bb220e59042828bdb023208020e7c0e503c228da00dc0e5146e26f4ba5801b039e28f40f0ca3f00ee4c8caab8a3882071c6c08141cfae9618ac40380730a122b4a00dc4b703d2176c4008bcd0036193c224852526fd03ee0538a310bb618ac05e8077254616a205ec57b1449029e1208421137a072c2ed862b10e2081451280770492078428281cf0f461efc3db824d145e1f6c0e284c101f6253c45d80a70c42146428e8bbd005e02e405e424d8c5211bc69f8cc90349073e0e5824110e208145128249147a01dc31496392a7630bc0c38503146e575438c899f13522694000890306f6250c4ad948b0e621c049878a2f036611bc9599289039e0284423828c83c328f403b862b146226f42ed81ff03c2102c2198a2f0fb6130497c8841014e08eca5f4249ad524ac43de805a848328fc43284750b6226e44968c6c847f18c403b423b84620b6a11cc5b701c108d6199832705b908c627c96a90d6e21cc8e0858b25a908ae16f816505c908a62d3966b033600ba003c0070af1089e0038296844b001c2cf4223800e0e7210fc0071151072600381c8843b001c3fa4213800e09fa107c007252d082e00385d483fb001c63a41f5800e24fa0f7c007185507ae0038c4283cb001c1c841db800e480a0ecc0070c9107560038364839b001c26541c1800e3fa20dac007177d06c60038fce835b001c7ea41a5800e3f0a0d1c0071e5106860038f56833f001c6394197800e0b0a0cac0072ebd064e003927c831f001c45e418d800e105a0c5c00713c106160038d988307001c1be416f800e0e0a0aac00716e505360038b608297001c5a94149800e2dc20a3c0071465050e0038aac827f001c5bb413d800e2de209dc007099104de0038b30826b001c5774131800e131a094cc770fc60a846e9411b92d20202083c3f729bd041604d80768207117c0004101800e366416440ff8a9a01da07dc7db038a4aba078d17500ed0396951807681c717649d340e1a67601da06dc0071339034e3a884b92c922a22068c44f03fd033e11786088193180c16e86bb0e61030600383550101020e38c800080ef030451a808301922e0c1048207155e) (q (ReplayFast.packedGroup 6 0x11e2d381b9009e1bcc9518c0b2f0a0172003c08100c6004c0008087000e009e95b80a52546302a003c0630122001c03180130002020404380770372011c951809327c650d4013805c8123004c000808100c6021c04881350372062c02380772546024ca1a805c8123004c000808100c6021c04086e700ee4a8c9f194350dba068c785408780360db404891c720e21d84043833920e9024600d818502de0b541e5831f064202443b08e1d02723c3a048ce1902723c2a031c0810026000442e80c52542018c0c786e70122056c0b480351e165c7c07f83cb230252141908053042e40f434c90c7020e0c1422184bf176902460318e19235a08cc838815d06c23c2c16780c72079021e3bc8e0304d63f72031c16702ca08ca030c1c50075004e031801300c1018e00982d9015e05a403180ff19462f8c2c4862d2b6a20a457e406385b2218c4ab95b48027004c11382d880274f6403180f1256e02940368081002615142a386608027004c0438fee811f024403b406380c64f64040808f00360db477c80fb028241bc2c38c0b21dd03ee0098d471df23f740a090fb20dd023e31985e480c74f6404780af0102018c9c892a32869018e03191ac81eb41bc0a98e02815f061416c409582ae054470b408f82b60564030d3d900c20204031d221163501869ec91ad0101017e83687c3211101760df891e809703941054039878a19b201ac035030a25ac01c816902ca03fa01cc03512d6061476180391d16012c6d98c39219a02540b589930d7e3b2c1df85651d9e3b0c02e83d91cb101760c385e90bfa2e1a025c0351d62012c58e8a591cb20694767404b879a012c765803512d63b0c75483d907b639640c88ece809700e4745803512d63b0c35d898110923964091947f101e15841ed83cd1d9e268c7544039807223844578035030a25ac1098e4b1d6209e43f090cd1b66017c4c080af025e060c17480fd03e63af41928ecd040230fa01cc035030a25ac1098e4b1d6209e43f090cd1b66017c42488591cb2260405782111d8613b4442817b03c100d616a82d705923a2c76586f9006a47ac761805d1c9601841ba80391b66012c0b5823d1d9219f42b294d51cf603ec24c403985920b54745805d1c9602bc01a91eb1d8613b410882d71d963ac402f803900c63aa421396e311c2238c442852b02f63964afe8ecf10320eec234406385aa0174725805f00c204bc1648e8b015e00d416b8ecb0df23ac41c3808f0492018c73d95ab047a0c0424c8ecf0d0223941e388b128de03f41fa81f31d79023e030837505aa0174725803505923a2c07a8b2b1cf60c1460f8ebc80c7015472c80171d620f1c767942b0f3646841fa83f32389018616482d51d16017472580af05ae3b2c01a91eb1d861a9427686f90422040473d811900c61264470893500c236cc0bc803900aa221472c818909f9018616a81011cf6046401a8eb124fe3b3c1e381951cb1017601a91eb05aa0b5c76582c91d16084c0808e7b02de051c02e81d11b65017602e82d5006a47ac109816f064e3b341648e8b05ae3b2c37c81011cf63b0c27686a5028e239c71a87930d9623848ee82e9023205e4030801704a20ec41c58ea880bb0b5401a91eb042605bc1938ecd05923a2c16b8ecb0df2040473d8ec309da1a940a388e71c6a1e4c36588e123ba0c8c174844303a236cc0bc8061002e09441f183ae806b0b5416b8ecb021e39ec08080351c96058c19c8ec90eca3b3201ac2d5021e39ec0808375076a0b24745821105ae3b2c75880af011e3aa421396e311c2238c47d852b08d2206476795fd1cb205ec4b3839707c619e4a6982571b66017401a8884811f0b540878e7b02020dd411783b505ae3b2c75882c91d16242c7678819011e3af4212814f0481023e7588467080e1a2436c82571d9a007c41d83b311c61084047410f85920b547458eb104020ed408c8375045e0b2416a8e8b05ae3b2c37c8215039e126474c94691c963b3475e81631d920f34087877b1da1043eb7d884f021e044c09d86db17d2036a08cc0f5045e0b2416a8e8b05ae3b2c37c821503be36cc08c81b3039e1264b718e4b015201a45e2960483670b5416481b31d15046616a80f505923a2c16b8ecb1d6208940a340f585aa0b5c7658eb105923a2c8f5823b02de051c47088e311f603d42958469101e206476795fd02323964754817b281e566a07ac2c905aa3a2c16b8ecb028e23848ee82e91d62108421284271d7a3aa407a83e306460c947258ecd00c61b2c128423b86ea2cac1808e4b0427058c0af80fe82330b2416a8e8b05ae3b2c37c890b0f36005c1d883af07ea10847588e8b1d7a4714a34880f029d04060c282d51d62040474582d71d9608ec75e84250482238c29581191d5209241098469045e203c40c8b41238a3b3a124cea91d620ed41248ecf078e39641fb95ff0d0251ba124c3b512160fdcb4e41199d963a2c7588ebd084a0e1c08c844316820eec1dc8ecf2bfa396208cceb1084e0ed412088e30a560462120d69f297a3b3419c8e4a8427061416a8eb102023a2c16b8ecb12163b3c40c823b1d7a10942348913235e5a7c1098ecc84770c740b741df82f2061416a8eb102023a2c16b8ecb03be08960e78201884e07861e68ea883bf061416a81011d160b5c765814702dd05e60b7818505aa47ac761803909da) (ReplayFast.packedGroup 6 0x1afc41a848f008217d458a8eb6808303c400a80470066182402c80ea806700cc05a802701e22e62019c015008e0b7c01380f1101e4fb44c983cd12d60754262823700be01144c49069202e0ac48324015804e015400a80470066029ca384033802a011c01389eb05ba1c1435780e52dd9005601380f10b1e0054076402780ee03f402380270c120b7438280332dda1abc07480e2806702cc02380f112e2006a013c0f100360d9c0138033008e02cc9a24027817a21cc0208033008e51fc65786bb2dda4754028806503d203c400d8367004e127c53d8077010e38342e381f7028a104473f842509a2067a032c0410066011ca3f8caf0d765bb48ea80f100ee021c2e380b900fe049458a858c80a30104019804728fe009c24f80f113ee006a020c4f90066011c301805113aa009c02080f1003607540a295e51d422e2c3a08743170a2cd40a4955702420e12028c03301e2006c0238c32806702f4078803301ce019c03b403381ea011c013806501e2006c0a880f5008e009c032805101e2006c09c89d1006503d6078929281db03c40764015a7b20052074c0910235036e2c196628167173403b406180c201da058cca91a56098c689409f8636095204ec3190636454a030c5b7262d010602089190575015635d8b24809f04fc99c813f013a006c1038af9009e01540308b970b460632030c13f00aa07d40308b6b013a006c0278b3b06ae0c42030c13f013a006c103806115f1015609f809d0036081c57c805500c3498404f8061171d027e09f809d0036081c57c88d316ba49845cb8869009e2cec18993cc80ab103c0278b3b027e2dac238809d00360d5c1038af9037218cc0728b89017e01dc0b788710102494456a85bf0dce14847f38fe11a32041c7f1404f80ee04fc04e801b040e2be40dc89f9013e2d7443384bd252a33544fe804f00aa49d4326823525f200da04fd2a3171204fc04e801b040e2be4ba58b6b0372079c4fc846f013e13741f68d59199203a45cb87d3016206fc0798121111e2e3a058c8bf0372079c01789b1012655a418e8086813f04fc040809d0036081c57c974b16d606e44fc809f01620d2c5cb40b1878204fa04fc3e303190276319917300ed018601b964500ed007e2e3807680170a2c00540178c6a01da005c09d01ea112c00b83410d0e002ca72809d02ea005e04e82df002e1c0422582dd0162057400f811b066a216c20d8076803f1a1c3498017003e0b7404e8111022a057416f80b10d1e1254396800b0e02112c030833501b61a4c34782df0d0e1254396844b0cfe217409787130e721f040c78af315ee2be45758af50f52349c2dc90931c5e445480284d917d9018642d86110c3601846d8401f85be0b7400f80b1013a05744e0844b004e043400b800b124e51d4a78833f097217740ec401f8d0e005c005844b06820d0c25c82dd05be007c2ee8614803f270416f892728ea539c6d880270c62027c0ec4017803e112c05980171382249ca3a4017813a007c00b844b0d260b74384810d29da05d2059c68724860b7a00fc0f50139005e16f8693003e005c2f080b30db6475206dd3c70dd102ce2f0800b05be1c0438180b327ca04c2059c2df05ba1a1c349868f01660274225834302ba036a059c49509ce2b3a04ec09d089602cc16e86871816002c16f80b129dd043e2df85bd170902ce16e809d18160b7c343800b010209749218968813b0b7c16e801b0e021c9c04e80b313822e640a981288017112c16e82df00162f5c058d435157e1c9a005c68f0d0e19fc34988bb089649dc5f28bd7024e0b7405882df0e02112c34786930d0e020409d810f07c204642f0817d23f6002cbc2849502ba078c921803705cd04ee34392432359049e22592770d1e1a1c33f869311760b7c093849503c600dc04092430dce38e45908fc6824f0b7c01381d9105a008c27a4119809e1a3c349868701620eac58b872d2259043e34786930d0e079424a8196820f21349cb410180ee182407ec0e522ea03b207dc0f50035031e078801a804f009c023c0f10309009e078801b004e011c26180c6808f01dc06380fb008e173407640fb808e009c00d4047800203d411980470a02031c4f482de818f01dc07d85d3018d03ee0bb80c681eb174c03b40c7803603d40a880c7003503d61b38e02818f051474a40af87b606ea050c6090d6e028204ac6092bea0b72043c16d010d02463a7832b010f30cc00d40638d9209949fb4047808e1dfc3b29074808f41bc3b390da8027004c7a94027812a03d2009d2dd21a100160318007000a009c31995f70cc10016031804700fe001c37992a314ba302c00994f10009004e3798633037a103c0ee943b0bb60de2002c063000e1bcc9518c0b01da011c03f86330102004c000818d076a021c0ee800507b2341464b82631a39001603180070de64a8c023807f0c66077489680b71bae463c002861b108a4b42043c633003618740e980611a66171ca54808727d6471a043cb1b05963d3c04381391ba637d47d08de6810f36f477682631dc5018695187392c550016379801b01020774b3893972f0a2c6c0b780051e12054c6de4047800e018c0309609008d0186030800700c61bcc9518c0b01da18c401d8089010e02c4bc2943701d258dc117812719aa191c3309395272e48d41fd83e0810f006c8e3929502dd)))) (q (q (ReplayFast.packedGroup 6 0x4da048c01901f6007c559820902a9021642e866280673dc40214031956208240a4401981f6142c046809700fe009c040836d0032044c0b589688033020407d80b30a16023404b807f004e05dc0bc928b0cc61b9c0bd81dd032617e401886bd105a1ed4add91f302d20b9400c828b00661002018c02700fe025c28580b3010205dc0bc928b011a1b9c0bd81dd037a4f3c0c985f90b4e008c07d836d0b6e02141f080d7006202440b782e5063a0c7c3898c69266e072423c862515ed00c6013807f012e023428580b3010205dc0bc928b0dce05ec0c985f9076a07740de85a701f60f2c25981390d5600c410f81b505fd00c64078421229611a406d89170062515a06bc1b7037a014c5f187df2296035a09ccdd902720514772945b1cdd05ee040922d2efe1e840bd840f21fa07d41e584b32a720eec7cf417ba45a0634ac0960b273d05e60278123010203ec059809700fe16dc27b81790b4e07740de817d0f464b340bd96432872263c4cc8037128223744968a1f0c7e010c5ab814908de114c1b4417d812e01fc0bc81dd037a169c091808109ee58e40bdc04f0dce05740d78aeb110e2bda0bcc04f0246025c28580b3010205dc07d808d00fe009c27b8057245a5dfc3e687a10dce48c40bc81f52b0224f40ae89f502d206bc02c8af682f30ed4715818d2a5200da0bbc5db0c8a191cab8922d127a20d402786e70d4d05d66228aeb08ee2b9a0b9c46d11a624e40e281a10c8e5c920b8c3931b9a0e8c7bf416b82d6352c6808271192505be04882dc82db43f401d416ba1fa57ba0b4c027048e027a0b3c1370e8604f204fc60905be014c04f416584122a920b1cecb1f8253d478a41618292055492c8136824f06e4ba5805d024d057e4888042804f0394013415d809e2dd40ed85de82b7425c8388819213505662bf803682af020402786e72b95054e25a804282a3228c44f919b235e19ac116414f807e48ca0a6c29100850426084809a828f419c211907a82834dfca088602821304242128423206904a6416812905ca009caa2413b931e590c04040cf80ca04ea051c043050e0b7a03ec0df019d0136439804d2d5101ee11f807c80e3010c051804e80cf4984021405980e206e40f388bf005e26c418e806700b201ea09dc067005d04c61438042810f234c021405d8372079c00b805d2cd607740cd94b71362021a02ec1b903ce019403394b7117e01740178bc3012904a641687b2822b028c02140b98d7602e416840f58a2e045200dc10f01ea006a091c86b009d02fe14184690dea203c39840bdac92010a04fc0b5296d026e221804280fb01cc220809880ef026c0108076808708fc091804304120532021caab025204c402780bf16da04ec5b486250f520534103886d15da050459785a303620d5c5a887d1253e4edc69f9231131a26540c38043013e02f448188db0b4e01f4040824304ea0fac13b830d27a9050655580bf16da04c4094814d040e2bb40728b650372013c436813b16d2277431989c719922d9c2b980650e760774ba98187276e2d4209dc13b029904fe29b8cc882772aac05f8b6d0e7204c402789dd0252081c57681b901ca563c5b28cc9003e2cbc9ce8b66817f2aac0988839017d04c65558633231219845b685b7029a02cc00f8b6516ce155469e8080825f4a94040412981f6562a093c017020a0772092c3e301022b541a89298824703ec330411980e616ba08ac12f0249044e097816e822304bc0c2401b82e6006a049c0930035023e047801a820b041400d410f86ea006a086c15b0035041e0b0801a81fb059400d40f5822a006a078c1130035036606c801a81bf037c00d40ed82be006a075c6552629003e10c800e81d3153c83740e785662152071c01507d1024618a8090817b133c11140b9802a048a05bc6a10ccd02be1b7820e814b1ad4aff40a3802a291204fc01503b1027600a8736810b085404240778aa201da04dc54900ed02662a58076812f14e403b4093812e01da046c52900ed022e297807680ff14d403b4067812601da032c09900ed017e316807680b3147c03b4055a4b61132028c86106a501363a58047802a20f4ad2404580ee18cc95340338c3e187404f4027a64e02bc8f5402582e2006a010c021004a15c499340258042013401292df0a72562a012c021004a461c2f3958a804b00840128c1303ae254a012c02d00425204026801500660094013809b0126006c5d393e3005e020417285e1106a4a3c400824506360c5404e971f021e07d40228fbb078a4432013c027004100ce010853917ce179a012c021004a026c39c850e804b0084012802797ce143a012c02103ae14b400a804d174e00844a991f30d02006c012801502de0a241729435016e16bc08781f506c60ec41d783f510021fa2010c0890066009c026801500421444287808d10020134288867f0a1e028c052822b09f61a1439c40218076013401380330a7a14b401091f30f7620d4322804107c245d4a3192c4808b21dc13290010ec2400a020c3fb07f100860198c3d0bea176c29e9175009a0084630803b0fba173a019cc131b5a5d72010c0212589009e3609327015e476a00ac047004e0054019860900821b045924041802a011c0198609004e022c0209311106a1afc87f4041804e011c00a80330c122c9400a80470066180c304802701e2) (q (ReplayFast.packedGroup 6 0x21c5548115033e2a9455c84771419011e2df820903c500b6104802d06de01cc43889c503c62ae417d804f2d5213e44398047009a1ed43dd87130be62a948958ab2805b0dbc039802d0412081c55c80f5153e130402d407388ea21a441c836f0412081c54f8a0d0b622a944da897f0f1e1cec5fb80730242007c2d94007800a020437380e506de18cc003802900ca1ce400c803e80cb18cc10386e706de01643d1808b009e198c4398065172a1eb40fa408b85f61ea40f240658c66081c331887315f62e5431286330cc621cc4ff86610dce21c400f8b9100ba25f44ad92890fd62d7c30384bd11262cf202ec6330cc2007c33188730dce21c41b791d10f223e64389805d251e115a02cc6330dce21c48828637131e2654229844f22ba25fc02781f523a2198c439866113fe2bec1128b950c4a4e6400f81871f32049c2d3806500b100fe438953b0f46273c068863680531b9c43880e50b621fe433089b3136a26b400c895b12fe007c312910518f21e8ca9d8b8c800f081c04086e710e20dbc83e90f3218e044c229844f009e07d4abd9187000e16c43fc89b5135a25fc00f862518f22e32003c63313fe2bec9f896a3022e04740678228800b0204373887101ca0dbc2368209040e1344002847108ea11bc01490d71ad641c487280190226001c8688eb1026600fc785831f064e0c647f790e1097e40f436586fb043610c421780ad050203d447288e7028a46a4491885301aa1d243c8856b19be25e2014c46f08ea11c423680810dce5824925823f01ea0514027957b0cc206840d28afb044a57dc0458029081e4b2c2d38b9503fe191c0c3977f0ca21eb43e6810a828b21c417d87f7042e084c11188211116079207ac1e315720bec118804e800b1344103820908da21c4072836f028a001454f80870075001611f84d108da0dbc0bc8005022607340ba906f1a8e022ca944005840e05e4109823f010203940d9813103b2198493a95f7003e00143d08dab15ea03d42aa8d3d03122bea0a2c0810dce435c83890e50032044c00390d103663ac40dd814502f2386410981d70ada55140008af707a2004a072c0150206013a03bc07300ed035e07280d6813f039404f412781ca049a094c0e50251089e07294b6828303940a040bf81ca02fa112c0e5171501de072807680bb039402e402181ca0082111c0e516ad087e072956481430394050421781ca2cd2064c0e501910856072843a84270394579409d81ca0272108c0e51775083e0728dbe841703944f6420181ca14320fcc0e5158d07de072957683e70394ae241ef81ca56d20f5c0e5291507a6072939e83cf039439840ef81ca03ba0f2c0e5170d078e0728ab083c303945c2414981ca0522081c0e5013a040a0efc169034501c63fc87f100e1076e0bc81cc83b31914323816c83ab05840d941d3a17a108c87b41d1a15241e440c90a282a302b40a8404398b2010a02ec42100b9073e210960080df01bc021409588420252069c0d3008507162238042837f307402141bb83d6010a0dbcc2d0085015602a8042836b4f9c02141998332010a0d9cba9008506c65ed8042803b007402141ad9016010a0d2c4210359068621081a083472b24021419f8ade010a0cdc7ed0085065e2108196832b1d440214193ae96010a0c8d7370085063eb898042831b496c0214189a20e010a0c2c599008505f699f804282f71b6c02141799106010a0bbd223008505ce400804282e3201c021416f83d2010a0b6c449008505ae21b804282d30e640214165874a010a0b0c4b1008504e61cf804281f312dc02140dbae9a3532066d5cb21c902ce38d80cc816325cc02140998b36010a04bc3f500b502461478042811b005c0828098810b20bc369823f013101fe11f80190cc1010607295b880631ce400cc081010a00c42858097004e010400c804300ea25a4192807e80eb0c8403a407f92d20f2c17f831b084a05c200cc03100320242020c0310032142c04b802701b625a402082ff062e07bc01380850a16025c06d89690062010417f831705ca0c8c1e5801901f602cc046807f008602c422980f90c32176c322864703f256ec41a8e748163010c013850b012e036c02082ff0032023403f80b101f30ffc01d40b1804e025c28580db12d200c402082ff062e05c41e5842b0852021417280c50646006407d801f016616dc30c85db0bae191432381f92b7620d40588e75103605240aa881912a9010604b850b004e036c6f883cb003e023403f846d09a2010430c8617263e0702020c0970a16021401380db08da00c400c80fb011a01fc020828705ca516c1a34041879625a40218425084605c4165803b00821d5206dc08501f605a406d80850062142c013831d062a0b9407c86450c8e190c17084490086109400240f98032023403f816c81b701fc3314085810a176c5f180fb0a16025c0538cbe81af05240aa91d90279021601880190a16023404b807f004e02140218091850e07ba042c0810dce00ec1ff804121fa0bfc08d83cb084a108c166902e8107114c041403180fe023400c8031010a03ec00f80b3012213e406b8137029205540fe813d06262e6c0a581730399035e1048aa515622acc55c80f908fe2e6a048c04f02c208245528ab124b22aca018c713003203ec059807f010a024406b912b0061035e00c80fb02ca) (ReplayFast.packedGroup 6 0xccaff8013800a000c027805301020dac08187a90dce004c88d848d08a61c64164803501ce415a019c00300a600be027810302460204373836b02b6033416480372a760794041819118fd00961028af68007000c00280c6803754ec5ba4003809e000c04e805300fe002ea9d8e9e8013110407040038102002c04e804f00a6006c008814906d607e400482d7059a1b9c8718fc51d9e00940014009813a41dc751909b08a611740018009113e22940649027235e14ac33f80ad017d0096451919b007a114c22e93d502a2415a00dc1f9009e1954005809d0e26048c012834906da0dac060802f027a1fc440e899f149a006c0aa402f813a048c0279643131e237401c813101a61bfc064402580a6013c32a809d0246009401981f5005e00ecb2186e7131e426c46e82cd0072054c058402f8246014c01b802e8037110400d4033876a0222012c033013a014c01286e721360b5c08284b2806707dc04e812300a61a0c0198633004a1b9c84d91231b2e043c01b82590fb63362019c09d011200ec37383fd07ee426c87190f9217e0b3421180b0805f1b9c891400b824604ec0f7821503e6027416980c511ba2504389804f00a6207c02c803301be0364023865501d616e402d881d0b6e13dc3f7802f01fe257c225800b0e0608e459b82eb2a360bb2017c08f020a00bc0bd81b702da04e404b404780a60274023804f029211740f981ef00c61a6c26c8f972e36422a031c14903e6027416981ef00a6079c0f5800b042e0d6417682eb1f2e422ca8d80b72e35011e0a481f303de027400c80470d7207840f381eb0016085c1ac874521490186109820503c5016e32a963080b300442df871901d5014e3d18025018d01260188c4e8073501c019c7f708a6052438c8c9a804b02041b6804f01020044373886b0c021c642df9282804304242ce809a802300140a4400d800a059a004c009001a09bc040400d81020044006808f00121db405c809d059a018437082690042041c7df81fb1425008677481fb1db90046006808f0e0a008400480fb0eda027416980b900c23efc7368fb903f6053c64a8f6c801b00243b6809d05a602e438282cd00c21b8407d80251f7e03fc02980328013027416680090172018407d8f8e80130274166800905a6018407d8e9a8013027405c82cd00c200f4006801120de381c02488cb04e20024a844011801a1a8405c809d059a1b8400c8011009202a401c40498d421b8489884932a2225a41e183b7078a37147008e0f02fe0fdc8bf4039801a02ac04080b90e0a027416686e104e225a46dd84410656536495f812c802346b4701906d0cde124a006c09d05a602e438282cd00c2086400680a10d6e20ac03280111a8e41e483787970ed2110483a814100461d740d540118172027416982cd001a028440780650e0a008401e86a100c2004405480090156016401c8c8312da23242958469039e0ba40318049020e137478340499dfe0cac7f040398172027416683b507860edc01c805b1dfe3cfc02484f280b7041c76d81d7009250e40d440398072041c77b817f1db500e6074817f1e7d004604e86a100225442006c6a1013a0034a7a8011876a0414044400d813a0b34030800d1df2041c837400d80c2027416687050042016401e86a100b63c141e280392a22230c46480a900120034905852b00223b6c034846309a23bec0b595171ded01a6024809d059a08640e782e900c63bac0368329005e3bec0bf84231ded016e01e809d05a602e41668219020e02ec84983c5007254444618009001a482c02d4065905a028202dc06900223cfc024802f02fe419c3ca8397012a051a02cd085020e3bf2029c0b9013a0b3410c811b193e1b644f1895d109620b41fb80e2809b212c01b403f80a603ba010c02100671ae40f3402d88da076a014d127000f2ce43a18b94800b00b4319836f010201340898005042e081c10981b9000e11c40198029009e4a2c1124033842e11c4438880f08a641e48358125006e13041114007800a081c109802d000e019c1124007810201340028217040e07b4109808704450016003804f0e32048c2df8081005a0dbc373820705f61e44002897912f625f447c88dd12b64b9448a910503ea1e8c3d4958115ee019c5ca40078b7e01340898081005a18cc072836f0dce001402c958b2312006402d8033000e00fc9258065003e49c47cc908080672cf4043818f023e03cc0e1803280b700b42df80592b16020400286e7009a18cc1b78a0d0052063c0798b9b003e2cda02cc081000a01340168633040e46245738c6715f50136040802d009a013c52f8005040e01644e4802d14be18cc072836f2312198cac58afb003200a40b9813100b62bdc2ed953b02521394ac7805da26a089a02dc6e70c4a1f9400f8af480b300b452f86e710e218cc072836f03e2064caae958b005227fc00c803f172a016431287ad0f4607d420793cf0fd626544bf805c809b00b43199651040e02043738871005a0dbc002804d0e320bec3c881930b5901363738871005a18cc105821303261fdc22980291042089409f81e4805b029c01640478d7215f40f580e0808708fc00f80768067007c5c8402d808e00b41b78209040e078c54f80871552013402781230e321e444bc88e911f2209455c806f032200cc0218aa504f21cec0798c8c809b))) (q (ReplayFast.packedGroup 6 0x554006814b002e068400780c6802f001c94a80f3133625244da948e801b002406e808080130024063400b888203c467486608013001c043814b1072002406280cb001604dc057800d0922003c009885f09de5a2a009c0070b7e013c50680118dc2010a007c00702aa07f45cd400b82de045407c81b50262013c0d680d706920322004c007010e052c3e98009022a01c40da804f0246055438c8655136d002600385bf026e02bc0288491009e219450683130dc2010c0aa40078022031a000c80f0001000e10180c68003014c02781230006004c00481f50016052438c8001001e0024001804f0016052438c8001032e07d4009800701020d243708123102e00dc05e87ab2c861cec4ca897f0f15002e00481f5000e002c0018123009e014c002845d021e000438c82170256084400b880d102e168c0d78212802f11743d590f080130094003800b0036001408780130dc2000c091804f00a600ac38c80830002367489488110f52005c0dd803b02ee009c01480210346483c0048f99224d00a602f83ff0da61bb2013cb39156a2e54314802e802f44a43d4924b2c1202042078017020a546431c901104c63f3435a802706be0f7c0df802880570094003800b00360014087801301021b840018123009e014c10b802b0062103ca8c822304863fd480a8819202100c601d81e302ee18a411287f1005f11fc4d6402b800e002c00d8005021e085c01280810692000c091804f08a611c4000812b09c2433c10889251252240c4ad8c710446103c2608060804b006c009800b0dc2000c091804f004a1fdc2298083104201240f2402580360014003801301f608fcb0480370016043c0018123009e014c0b88025005600bc11783cd01860b24b38808500d606da017d24b000a00bc1e7815f006200eca3180bd01321b3c3ad809300f500c60c3840f035e2bac9db8af6805f03ec1f081bb020a49e4046402ba496582401b86b3004e01040ac91e103d20b940be816b07c1009600580532a76560401380330075003e89483c5078e3f340528f5e800f002c0298007006254ea003c02b000a002c00986e10006048c0278053041e001c38b871903ca1ea48f2860109ee263c46e896f006a00bc10b835920ee3e5c22e971a800f00ac002800b0026000c091804f00a6000422e845303ea01f410f803505be00bc0078037241e44a489387a9000d003e001800b009e00042298005005e048c029800f01820742007c04f0006000422982df001600140178013001e092c06084d120fd003e001800b009e00042298005005e004c22e81f500fa087c029800f0d3603048509089213e3e4c3d287a909da08346418b3911861cfc39e8958801f013c001800108a602f40b8845d03ea014c0c2800b05be024430480b5000a00bc009821502460664007815911661b4c0b583e1030e00941ac8b2d276e2ce2012c0db21425dfc3d48025156900d601580050026000c091804f00a61ad41af80810dd60dac07d86d303a2023401b80bd007500ae00580130dc2000c091804f00a6052438c86550002006c0fa81970f5644a48508601006e263c4a0915d11ba207431e802b16ea18942f683c31f961ad41af82e3038a0302015d53b0c5613dc01385750401006e00d83b50006013c0a487190002195400580130dc2048c0298b751d3e05743128601131e457446e85ed0072207423187f3122e466c47d8c832b4e3f2c1e690c080370124005c0130006013c02980e50e3602041b0800b0202428405296391d3d002e001801b01ca013c38d812300a600ac00591288057000c00981830222006c027871b0166039402980372a7603ec0ca8e9f105e2b748898c5723020434abc804a8037000c009804f01660394013810103061acc27b86e102461bac0ae81950a1600dc97b40138026000c0278081004e006c080818301661b9c0c08527029a00fa00dc013004e0204001804f00a6006400d8523014e056c1b580c1029201d438c900704c23f0200dc0810dce000c0098019009e006c087802b0002009c040812300a603347e0911b1b261aac1e281f5006a38cc1319007007a0fdc1fe81d3006500f611f95ee806b03b407e8162806700640298169006e0f840b880bd02a6015c00e818d0362077c0588055038e52848b4402b8056000c091804f00a61c643bb87650292085c066803321c65c7c0958211109e431c3d5847708e211f40fa82230336084a019c053009e004c01380330006048c06687190292006c040881908ba447c0fa804d006a12cca6f976d080648fc207807922e2518a01ac0ed01fa3c5ca798ece80673eac40c8fc48057000c02780530056029c86b8819221900ae04086e72211006e013809f022201fa009c003009e004c02980810036178c0a487191d3e1b9c88d401b8026014c00d40138056014c0018013009e040c04087a90dce440c7e290e322361a9422e87192e3500be08780a28057014c0018013009e00aca9d81e50e32000422e81f507c2000c02781e50e320004041812300a6055c0dd803700ce31fa015c0530006013c091802b08ba114c0fa83cf2a76055c01b815f18fd00ae027800300a6000438c953b03c9004e0018053005e013c0018103006623d40fa845d00021c64040836b00a6178c00987af1d4e069c58c90ed21aa387c83b90e303965db40158ff28067) (q (ReplayFast.packedGroup 3 0x1fe447c8a4d26c64a34ad08155026e052cab081348013003c5ba8001009e00240058193026a062c0018839018e008c319821d0f9e00340e48011003e0552008c00701ee2e6a007c0090002013c00a813102e6002c2ed80c728721ce400c976718fa04a40ce805c801b001c3288173002a06f40b0840f03aa029c00e81f502ca033c3d6822103b9002e00181428013031c41c8003028600b409b80af000e16fc0538a0c80070024001813480130024006800b001e04dcab0814b0002013c432801126f5002e078800a801f001c245835b0025002e005864b001d004e17480af0025003e2208118801b00243fc88390382) (ReplayFast.packedGroup 1 0xc7000a000c09e823f000246240274003800e031c2df8839004600244bc8003038204ba001c003008a050a004c0070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40408 : (runProg 6 (evenMask 217) (s40408,get4 s40408 0) p40408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [29] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h36 h56 h60 h78 h84 h92 h94 h110 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3141 109),Z7553,(R u1 Z3 1)⟩,⟨(R Z776 u111 111),(R (R Z4188 u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u92 Z1393 92),(R Z5372 u84 84),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2213 43),Z6818,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z158,Z3319,Z7664,Z158⟩,⟨Z1065,Z4838,Z1065,Z1065⟩,⟨Z1582,(R Z5789 u36 36),Z1582,Z1582⟩,⟨(R u113 Z2508 113),Z6960,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z323,Z3566,Z7817,Z323⟩,⟨Z1160,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1160,Z1160⟩,⟨Z1768,Z6302,Z1768,Z1768⟩,⟨(R u113 Z2712 113),Z7113,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1251 u120 120),(R (R (R Z5163 u14 14) u36 36) u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1979,Z6625,Z1979,Z1979⟩,⟨(R u56 Z2857 56),Z7419,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3181,Z7573,(R u65 Z26 65)⟩,⟨Z898,Z4749,Z898,Z898⟩,⟨Z1466,Z5435,Z1466,Z1466⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6855 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R Z190 u84 84),Z3373,Z7683,(R Z190 u84 84)⟩,⟨Z1096,(R (R (R Z4905 u14 14) u78 78) u84 84),Z1096,Z1096⟩,⟨Z1601,Z6007,Z1601,Z1601⟩,⟨(R u49 Z2526 49),Z6979,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z346,Z3609,Z7847,Z346⟩,⟨Z1181,(R (R Z5094 u14 14) u78 78),Z1181,Z1181⟩,⟨(R u107 Z1827 107),Z6374,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2759,Z7191,Z2759,Z2759⟩⟩,⟨⟨Z505,Z3874,Z505,Z505⟩,⟨Z1287,(R Z5198 u84 84),Z1287,Z1287⟩,⟨Z2026,Z6706,Z2026,Z2026⟩,⟨Z2942,Z7442,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3235,(R Z7602 u94 94),(R u1 Z43 1)⟩,⟨Z936,(R Z4768 u84 84),Z936,Z936⟩,⟨Z1510,Z5544,Z1510,Z1510⟩,⟨(R u45 Z2312 45),Z6886,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3473,Z7728,(R u65 Z239 65)⟩,⟨Z1112,(R Z4938 u84 84),Z1112,Z1112⟩,⟨Z1617,Z6086,Z1617,Z1617⟩,⟨(R u113 Z2558 113),Z7014,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3672,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1197,(R (R Z5116 u14 14) u78 78),Z1197,Z1197⟩,⟨Z1880,Z6442,Z1880,Z1880⟩,⟨(R u56 Z2795 56),Z7233,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z3980 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1317,Z5248,Z1317,Z1317⟩,⟨Z2076,Z6742,Z2076,Z2076⟩,⟨(R Z2993 u124 124),Z7479,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u56 Z3266 56),Z7630,(R u1 Z91 1)⟩,⟨Z990,(R Z4798 u84 84),Z990,Z990⟩,⟨Z1537,Z5631,Z1537,Z1537⟩,⟨(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z6933,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z286,Z3521,(R Z7788 u94 94),Z286⟩,⟨Z1144,Z5056,Z1144,Z1144⟩,⟨(R Z1647 u28 28),Z6174,(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨Z2628,Z7070,Z2628,Z2628⟩⟩,⟨⟨Z386,Z3763,Z386,Z386⟩,⟨(R u56 Z1214 56),(R (R Z5138 u14 14) u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1943,Z6526,Z1943,Z1943⟩,⟨(R u56 Z2841 56),Z7291,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4150 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1358 u94 94),(R (R Z5331 u36 36) u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6793,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z3063 60),Z7506,(R u60 Z3063 60),(R u60 Z3063 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3150 109),Z7558,(R u1 Z8 1)⟩,⟨(R u16 Z794 16),Z4379,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1401,(R (R Z5382 u36 36) u84 84),Z1401,Z1401⟩,⟨(R u43 Z2224 43),Z6824,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R Z165 u36 36),Z3323,Z7669,(R Z165 u36 36)⟩,⟨Z1071,Z4852,Z1071,Z1071⟩,⟨Z1586,Z5958,Z1586,Z1586⟩,⟨(R u113 Z2512 113),Z6965,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z329,Z3578,Z7833,Z329⟩,⟨Z1164,(R (R (R (R Z5079 u14 14) u36 36) u78 78) u84 84),Z1164,Z1164⟩,⟨Z1775,Z6322,Z1775,Z1775⟩,⟨(R u113 Z2719 113),(R Z7139 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z469,Z3848,Z469,Z469⟩,⟨Z1255,(R (R Z5170 u14 14) u78 78),Z1255,Z1255⟩,⟨Z1988,Z6642,Z1988,Z1988⟩,⟨(R u56 Z2861 56),(R Z7425 u94 94),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3186,Z7577,(R u65 Z30 65)⟩,⟨Z906,(R (R Z4753 u14 14) u78 78),Z906,Z906⟩,⟨Z1474,Z5465,Z1474,Z1474⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6869,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z194,Z3380,Z7687,Z194⟩,⟨Z1100,(R (R Z4909 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1605,Z6022,Z1605,Z1605⟩,⟨(R u49 Z2530 49),Z6987,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z350,Z3616,Z7851,Z350⟩,⟨Z1185,(R (R Z5101 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1864,Z6390,Z1864,Z1864⟩,⟨Z2777,Z7200,Z2777,Z2777⟩⟩,⟨⟨Z509,Z3878,Z509,Z509⟩,⟨Z1299,(R Z5206 u84 84),Z1299,Z1299⟩,⟨Z2038,Z6719,Z2038,Z2038⟩,⟨(R u60 Z2958 60),(R Z7455 u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3241,Z7607,(R u65 Z63 65)⟩,⟨Z957,Z4772,Z957,Z957⟩,⟨(R Z1516 u94 94),Z5559,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2325 109),Z6893,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z257,Z3493,(R Z7772 u94 94),Z257⟩,⟨Z1122,Z4965,Z1122,Z1122⟩,⟨Z1622,Z6110,Z1622,Z1622⟩,⟨(R u49 Z2579 49),Z7022,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z366,Z3684,Z366,Z366⟩,⟨Z1201,(R (R Z5120 u14 14) u78 78),Z1201,Z1201⟩,⟨Z1884,Z6466,Z1884,Z1884⟩,⟨Z2813,Z7242,Z2813,Z2813⟩⟩,⟨⟨Z559,(R (R Z4122 u14 14) u78 78),Z559,Z559⟩,⟨Z1327,(R Z5268 u36 36),Z1327,Z1327⟩,⟨Z2082,Z6759,Z2082,Z2082⟩,⟨Z2997,Z7483,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u56 Z3273 56),Z7639,(R u65 Z115 65)⟩,⟨Z996,Z4806,Z996,Z996⟩,⟨(R Z1544 u14 14),Z5653,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u49 Z2490 49),Z6938,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3536,(R Z7792 u94 94),(R Z295 u78 78)⟩,⟨Z1148,(R (R Z5060 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u92 Z1669 92),Z6190,(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7079,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z395,Z3773,Z395,Z395⟩,⟨Z1218,(R (R Z5142 u14 14) u78 78),Z1218,Z1218⟩,⟨Z1959,(R Z6578 u94 94),Z1959,Z1959⟩,⟨(R u56 Z2845 56),(R Z7402 u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4155 u14 14) u36 36) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1378,(R Z5339 u84 84),Z1378,Z1378⟩,⟨Z2175,Z6798,Z2175,Z2175⟩,⟨(R u60 (R Z3076 u28 28) 60),Z7517,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3165,Z7563,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4568,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1445 92),(R (R Z5389 u36 36) u84 84),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2229 107),Z6833,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z174,Z3328,Z7675,Z174⟩,⟨Z1082,(R Z4868 u36 36),Z1082,Z1082⟩,⟨Z1590,Z5978,Z1590,Z1590⟩,⟨(R u113 Z2516 113),Z6969,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z334,Z3593,Z7837,Z334⟩,⟨Z1172,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1172,Z1172⟩,⟨Z1780,Z6338,Z1780,Z1780⟩,⟨Z2731,(R Z7143 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z483,Z3860,Z483,Z483⟩,⟨Z1275,(R (R Z5177 u14 14) u78 78),Z1275,Z1275⟩,⟨(R Z1994 u110 110),Z6662,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u56 Z2866 56),Z7429,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3207 u94 94) u110 110),Z7584,Z35⟩,⟨Z927,(R (R Z4757 u14 14) u78 78),Z927,Z927⟩,⟨Z1481,Z5515,Z1481,Z1481⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6873,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3388,(R Z7700 u94 94),(R u65 Z221 65)⟩,⟨Z1104,(R (R Z4913 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1609,Z6046,Z1609,Z1609⟩,⟨(R u113 Z2550 113),(R Z7004 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z354,Z3632,Z354,Z354⟩,⟨Z1189,(R (R Z5105 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1870,Z6406,Z1870,Z1870⟩,⟨(R Z2781 u120 120),Z7216,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z3882,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1305,Z5221,Z1305,Z1305⟩,⟨(R Z2046 u111 111),Z6725,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2971,(R Z7459 u94 94),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3252,Z7617,(R u65 Z67 65)⟩,⟨Z962,Z4777,Z962,Z962⟩,⟨Z1521,Z5586,Z1521,Z1521⟩,⟨(R u45 Z2334 45),Z6904,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z270,Z3500,(R Z7777 u94 94),Z270⟩,⟨Z1128,Z4989,Z1128,Z1128⟩,⟨(R u16 Z1628 16),(R Z6134 u94 94),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2603 113),Z7030,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3710,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1206,(R (R Z5127 u14 14) u78 78),Z1206,Z1206⟩,⟨Z1888,Z6490,Z1888,Z1888⟩,⟨Z2831,(R Z7259 u94 94),Z2831,Z2831⟩⟩,⟨⟨Z593,(R (R Z4130 u14 14) u78 78),Z593,Z593⟩,⟨(R u92 Z1337 92),Z5290,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u112 Z2090 112),Z6782,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7489,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u60 (R u56 Z3282 56) 60),(R Z7655 u94 94),(R u65 Z125 65)⟩,⟨Z1005,Z4815,Z1005,Z1005⟩,⟨Z1574,Z5686,Z1574,Z1574⟩,⟨(R u49 Z2495 49),Z6942,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3546,(R Z7796 u94 94),(R Z299 u78 78)⟩,⟨Z1152,(R (R (R Z5064 u14 14) u36 36) u78 78),Z1152,Z1152⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6210,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7098 u94 94),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z402,Z3816,Z402,Z402⟩,⟨Z1222,(R (R Z5149 u14 14) u78 78),Z1222,Z1222⟩,⟨Z1966,(R Z6590 u94 94),Z1966,Z1966⟩,⟨(R u56 Z2849 56),Z7408,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z724,(R (R Z4162 u14 14) u78 78),Z724,Z724⟩,⟨(R Z1384 u28 28),(R Z5346 u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2197,Z6803,Z2197,Z2197⟩,⟨(R u45 Z3108 45),(R Z7535 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3176,(R Z7569 u94 94),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4732,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u92 Z1462 92) u124 124),(R Z5417 u84 84),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u107 Z2234 107),(R Z6851 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z182,Z3353,Z7679,Z182⟩,⟨Z1091,Z4876,Z1091,Z1091⟩,⟨Z1594,Z5998,Z1594,Z1594⟩,⟨(R u113 Z2521 113),Z6975,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z341,Z3602,Z7843,Z341⟩,⟨Z1177,(R (R Z5090 u14 14) u78 78),Z1177,Z1177⟩,⟨(R Z1807 u36 36),Z6354,(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨(R u56 Z2748 56),Z7170,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z489,Z3864,Z489,Z489⟩,⟨Z1281,(R Z5194 u84 84),Z1281,Z1281⟩,⟨Z2017,Z6690,Z2017,Z2017⟩,⟨(R u113 Z2924 113),Z7433,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3211,(R Z7598 u94 94),(R u1 Z39 1)⟩,⟨(R Z931 u84 84),(R (R Z4761 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1504,Z5531,Z1504,Z1504⟩,⟨(R u45 Z2300 45),Z6877,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3418,Z7708,(R u65 Z231 65)⟩,⟨Z1108,(R (R Z4920 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1613,(R Z6066 u94 94),Z1613,Z1613⟩,⟨(R u113 Z2554 113),(R Z7008 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3639,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1193,(R (R Z5109 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1876,Z6426,Z1876,Z1876⟩,⟨(R Z2786 u120 120),Z7225,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u107 Z545 107),Z3886,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1313,(R Z5226 u36 36),Z1313,Z1313⟩,⟨(R u56 Z2052 56),Z6730,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2989,Z7468,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3262 u111 111),Z7626,(R u65 Z71 65)⟩,⟨(R Z984 u84 84),(R Z4789 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1528,(R Z5617 u36 36),Z1528,Z1528⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6912,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z276,Z3506,(R Z7783 u94 94),Z276⟩,⟨Z1137,(R Z5023 u36 36),Z1137,Z1137⟩,⟨(R u16 Z1639 16),Z6154,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2614 113),Z7036,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z380,Z3733,Z380,Z380⟩,⟨(R u56 Z1210 56),(R (R Z5131 u14 14) u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z1924 109),Z6510,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2835 u120 120),Z7284,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4142 u14 14) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1347 92),(R Z5327 u84 84),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6788,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3042 107),Z7496,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u112 Z3306 112),(R Z7659 u94 94),(R u65 Z130 65)⟩,⟨Z1042,Z4825,Z1042,Z1042⟩,⟨Z1578,Z5731,Z1578,Z1578⟩,⟨(R u49 Z2502 49),Z6947,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z310,Z3555,Z7810,Z310⟩,⟨Z1156,(R (R Z5071 u14 14) u78 78),Z1156,Z1156⟩,⟨Z1748,Z6226,Z1748,Z1748⟩,⟨(R u49 Z2688 49),(R Z7109 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z406,Z3826,Z406,Z406⟩,⟨Z1241,(R (R Z5156 u14 14) u78 78),Z1241,Z1241⟩,⟨Z1972,Z6610,Z1972,Z1972⟩,⟨(R u56 Z2853 56),(R Z7414 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4182 u14 14) u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u92 Z1389 92),(R Z5363 u84 84),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R Z2204 u110 110),Z6813,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u45 Z3121 45),Z7543,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3143 109),Z7554,(R u1 Z4 1)⟩,⟨(R u16 Z782 16),(R Z4259 u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u92 Z1394 92),(R Z5376 u84 84),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2214 43),(R Z6820 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z162,Z3320,Z7665,Z162⟩,⟨Z1067,Z4848,Z1067,Z1067⟩,⟨Z1583,(R Z5795 u36 36),Z1583,Z1583⟩,⟨(R u113 Z2509 113),(R Z6962 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z324,Z3572,Z7825,Z324⟩,⟨Z1161,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1161,Z1161⟩,⟨Z1771,Z6306,Z1771,Z1771⟩,⟨(R u113 Z2713 113),Z7114,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3831,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R (R Z5164 u14 14) u36 36) u78 78),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1981,Z6630,Z1981,Z1981⟩,⟨(R u56 Z2858 56),Z7420,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3182,Z7574,(R u65 Z27 65)⟩,⟨Z899,Z4750,Z899,Z899⟩,⟨Z1467,Z5441,Z1467,Z1467⟩,⟨Z2242,Z6857,Z2242,Z2242⟩⟩,⟨⟨(R Z191 u84 84),Z3375,Z7684,(R Z191 u84 84)⟩,⟨Z1097,(R (R Z4906 u14 14) u78 78),Z1097,Z1097⟩,⟨Z1602,Z6010,Z1602,Z1602⟩,⟨(R u49 Z2527 49),Z6980,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z347,Z3613,Z7848,Z347⟩,⟨Z1182,(R (R Z5095 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u107 Z1828 107),Z6378,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2768,(R Z7193 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R Z506 u78 78),Z3875,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1290,(R (R Z5199 u36 36) u84 84),Z1290,Z1290⟩,⟨Z2029,Z6713,Z2029,Z2029⟩,⟨Z2946,Z7443,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3236,(R Z7603 u94 94),(R u1 Z44 1)⟩,⟨Z941,Z4769,Z941,Z941⟩,⟨(R Z1513 u94 94),Z5550,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2322 109),Z6888,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z244,Z3488,Z7732,Z244⟩,⟨Z1113,(R (R Z4943 u36 36) u84 84),Z1113,Z1113⟩,⟨Z1618,Z6090,Z1618,Z1618⟩,⟨Z2574,Z7017,Z2574,Z2574⟩⟩,⟨⟨Z363,Z3677,Z363,Z363⟩,⟨Z1198,(R (R Z5117 u14 14) u78 78),Z1198,Z1198⟩,⟨Z1881,Z6446,Z1881,Z1881⟩,⟨(R u56 Z2796 56),Z7234,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u107 Z556 107),(R Z3986 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1324,Z5257,Z1324,Z1324⟩,⟨(R u112 Z2077 112),Z6751,(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R Z2994 u124 124),Z7480,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3268,Z7632,(R u1 Z100 1)⟩,⟨Z992,Z4799,Z992,Z992⟩,⟨(R Z1540 u14 14),Z5641,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z6934,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z289,Z3522,(R Z7789 u94 94),Z289⟩,⟨(R Z1145 u94 94),(R (R (R Z5057 u14 14) u78 78) u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u92 Z1656 92),Z6178,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7073 u94 94),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z389,Z3765,Z389,Z389⟩,⟨Z1215,(R (R (R Z5139 u14 14) u36 36) u78 78),Z1215,Z1215⟩,⟨Z1949,Z6530,Z1949,Z1949⟩,⟨(R u56 Z2842 56),Z7292,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4152 u14 14) u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1360,(R Z5332 u84 84),Z1360,Z1360⟩,⟨Z2155,Z6794,Z2155,Z2155⟩,⟨(R u60 Z3073 60),Z7507,(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3151 109),Z7559,(R u1 Z9 1)⟩,⟨(R (R u16 (R Z803 u14 14) 16) u48 48),Z4420,(R (R u16 (R Z803 u14 14) 16) u48 48),(R (R u16 (R Z803 u14 14) 16) u48 48)⟩,⟨Z1412,(R (R Z5383 u36 36) u84 84),Z1412,Z1412⟩,⟨(R u43 Z2225 43),Z6825,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R Z166 u36 36),Z3324,Z7671,(R Z166 u36 36)⟩,⟨Z1072,Z4858,Z1072,Z1072⟩,⟨Z1587,Z5962,Z1587,Z1587⟩,⟨(R u113 Z2513 113),Z6966,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z331,Z3579,Z7834,Z331⟩,⟨Z1165,(R (R (R Z5080 u14 14) u78 78) u84 84),Z1165,Z1165⟩,⟨Z1777,Z6326,Z1777,Z1777⟩,⟨(R u113 Z2720 113),(R Z7140 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z3854,Z475,Z475⟩,⟨Z1258,(R (R Z5171 u14 14) u78 78),Z1258,Z1258⟩,⟨(R Z1990 u110 110),Z6646,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u56 Z2862 56),Z7426,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3189,(R Z7579 u94 94),(R u65 Z31 65)⟩,⟨Z907,(R (R Z4754 u14 14) u78 78),Z907,Z907⟩,⟨Z1475,Z5482,Z1475,Z1475⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6870,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3382,(R Z7697 u94 94),(R u1 Z195 1)⟩,⟨Z1101,(R (R Z4910 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1606,Z6026,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R Z7001 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z351,Z3617,Z7852,Z351⟩,⟨Z1186,(R (R Z5102 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1866,Z6394,Z1866,Z1866⟩,⟨Z2778,(R Z7206 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R Z510 u78 78),Z3879,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1301,(R Z5207 u84 84),Z1301,Z1301⟩,⟨Z2041,(R Z6722 u94 94),Z2041,Z2041⟩,⟨(R u60 Z2959 60),(R Z7456 u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3242,Z7608,(R u65 Z64 65)⟩,⟨Z958,Z4773,Z958,Z958⟩,⟨(R Z1517 u94 94),Z5565,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2326 109),Z6896,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z263,Z3495,(R Z7773 u94 94),Z263⟩,⟨Z1124,(R Z4970 u36 36),Z1124,Z1124⟩,⟨Z1624,Z6114,Z1624,Z1624⟩,⟨(R u49 Z2588 49),Z7027,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3686,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1203,(R (R Z5121 u14 14) u78 78),Z1203,Z1203⟩,⟨Z1885,Z6474,Z1885,Z1885⟩,⟨Z2827,Z7246,Z2827,Z2827⟩⟩,⟨⟨Z565,(R (R Z4124 u14 14) u78 78),Z565,Z565⟩,⟨(R Z1329 u28 28),Z5270,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u112 Z2084 112),Z6779,(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R Z2998 u124 124),Z7484,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u60 (R u56 Z3275 56) 60),(R Z7652 u94 94),(R u65 Z116 65)⟩,⟨Z999,Z4812,Z999,Z999⟩,⟨(R Z1545 u14 14),Z5662,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u49 Z2491 49),Z6939,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z296,Z3540,(R Z7793 u94 94),Z296⟩,⟨Z1149,(R (R Z5061 u14 14) u78 78),Z1149,Z1149⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z6198 u94 94),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7083,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z398,Z3774,Z398,Z398⟩,⟨(R u56 Z1219 56),(R (R Z5146 u14 14) u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1961,(R Z6581 u94 94),Z1961,Z1961⟩,⟨(R u56 Z2846 56),Z7403,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4156 u14 14) u36 36) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1381 u28 28),(R Z5341 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2176,Z6800,Z2176,Z2176⟩,⟨(R u60 (R Z3077 u28 28) 60),(R Z7531 u94 94),(R u60 (R Z3077 u28 28) 60),(R u60 (R Z3077 u28 28) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3169,Z7564,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4584,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1451 92),(R Z5391 u84 84),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2230 107),Z6834,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z176,Z3337,Z7676,Z176⟩,⟨Z1083,(R Z4869 u36 36),Z1083,Z1083⟩,⟨Z1591,Z5982,Z1591,Z1591⟩,⟨(R u113 Z2517 113),Z6970,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z335,Z3598,Z7838,Z335⟩,⟨Z1173,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1173,Z1173⟩,⟨Z1781,Z6342,Z1781,Z1781⟩,⟨Z2734,Z7150,Z2734,Z2734⟩⟩,⟨⟨(R Z484 u14 14),Z3861,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1276,(R (R Z5181 u14 14) u78 78),Z1276,Z1276⟩,⟨(R Z1995 u110 110),Z6674,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨Z2893,Z7430,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3208 u94 94) u110 110),Z7586,(R u1 Z36 1)⟩,⟨Z928,(R (R Z4758 u14 14) u78 78),Z928,Z928⟩,⟨Z1489,Z5519,Z1489,Z1489⟩,⟨(R u112 (R u107 Z2275 107) 112),Z6874,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨(R u65 Z225 65),Z3412,(R Z7701 u94 94),(R u65 Z225 65)⟩,⟨Z1105,(R (R Z4914 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1610,Z6050,Z1610,Z1610⟩,⟨(R u113 Z2551 113),(R Z7005 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3633,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1190,(R (R (R Z5106 u14 14) u36 36) u78 78),Z1190,Z1190⟩,⟨Z1873,(R Z6414 u94 94),Z1873,Z1873⟩,⟨(R Z2782 u120 120),(R Z7218 u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z3883,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1306,Z5222,Z1306,Z1306⟩,⟨(R Z2047 u111 111),Z6726,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2978,(R Z7460 u94 94),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3258 u111 111),Z7619,(R u65 Z68 65)⟩,⟨Z980,Z4783,Z980,Z980⟩,⟨Z1523,Z5596,Z1523,Z1523⟩,⟨(R u45 Z2335 45),Z6905,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z271 u14 14),Z3501,(R Z7778 u94 94),(R Z271 u14 14)⟩,⟨Z1131,Z4994,Z1131,Z1131⟩,⟨Z1629,Z6138,Z1629,Z1629⟩,⟨(R u113 Z2604 113),Z7031,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3713,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1207,(R (R Z5128 u14 14) u78 78),Z1207,Z1207⟩,⟨Z1889,(R Z6498 u94 94),Z1889,Z1889⟩,⟨Z2832,(R Z7260 u94 94),Z2832,Z2832⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4135 u14 14) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1341,Z5291,Z1341,Z1341⟩,⟨(R u112 Z2093 112),(R Z6784 u94 94),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R u43 Z3018 43),Z7490,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u112 Z3293 112),(R Z7656 u94 94),(R u65 Z126 65)⟩,⟨Z1008,(R Z4817 u36 36),Z1008,Z1008⟩,⟨Z1575,Z5710,Z1575,Z1575⟩,⟨(R u49 Z2496 49),Z6943,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z300,Z3547,Z7803,Z300⟩,⟨Z1153,(R (R Z5065 u14 14) u78 78),Z1153,Z1153⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6214,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7103,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z403 u80 80),Z3817,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1229,(R (R Z5150 u14 14) u78 78),Z1229,Z1229⟩,⟨Z1967,(R Z6594 u94 94),Z1967,Z1967⟩,⟨(R u56 Z2850 56),Z7410,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4164 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1385 u28 28),(R Z5351 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2201,Z6806,Z2201,Z2201⟩,⟨(R u45 Z3111 45),(R Z7537 u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3177,Z7570,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4733 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),Z5418,(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u107 Z2238 107),(R Z6852 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z185,Z3357,Z7680,Z185⟩,⟨Z1093,Z4881,Z1093,Z1093⟩,⟨Z1596,Z6002,Z1596,Z1596⟩,⟨Z2522,Z6976,Z2522,Z2522⟩⟩,⟨⟨Z342,Z3603,Z7844,Z342⟩,⟨Z1178,(R (R Z5091 u14 14) u78 78),Z1178,Z1178⟩,⟨(R u107 Z1815 107),Z6358,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2749 56),Z7172,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z499,Z3866,Z499,Z499⟩,⟨Z1283,(R Z5195 u84 84),Z1283,Z1283⟩,⟨Z2018,Z6694,Z2018,Z2018⟩,⟨(R u113 Z2928 113),(R Z7435 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3220,(R Z7599 u94 94),(R u1 Z40 1)⟩,⟨(R Z932 u84 84),(R (R Z4762 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1506,Z5540,Z1506,Z1506⟩,⟨(R u45 Z2301 45),Z6879,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3437,Z7711,(R u65 Z232 65)⟩,⟨Z1109,Z4927,Z1109,Z1109⟩,⟨Z1614,Z6070,Z1614,Z1614⟩,⟨(R u113 Z2555 113),Z7009,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z359,Z3641,Z359,Z359⟩,⟨Z1194,(R (R Z5113 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1877,Z6430,Z1877,Z1877⟩,⟨Z2787,Z7226,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z3977 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1314,Z5241,Z1314,Z1314⟩,⟨Z2053,Z6736,Z2053,Z2053⟩,⟨Z2990,Z7474,Z2990,Z2990⟩⟩⟩,⟨⟨⟨Z87,(R Z3263 u111 111),Z7627,Z87⟩,⟨(R Z985 u84 84),(R (R Z4790 u36 36) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1530,(R Z5623 u36 36),Z1530,Z1530⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6913,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z277,Z3512,(R Z7784 u94 94),Z277⟩,⟨Z1140,(R Z5028 u36 36),Z1140,Z1140⟩,⟨Z1640,Z6158,Z1640,Z1640⟩,⟨(R u113 Z2616 113),Z7041,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z382,Z3735,Z382,Z382⟩,⟨(R u56 Z1211 56),(R (R Z5132 u14 14) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z1925 109),Z6514,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2836 u120 120),Z7285,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4144 u14 14) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1348 92),(R Z5328 u84 84),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6789,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3044 107),Z7499,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3312 u120 120) u124 124),Z7661,Z139⟩,⟨Z1044,Z4826,Z1044,Z1044⟩,⟨Z1579,(R Z5760 u36 36),Z1579,Z1579⟩,⟨(R u49 Z2505 49),Z6954,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z320,Z3557,Z7813,Z320⟩,⟨Z1157,(R (R Z5072 u14 14) u78 78),Z1157,Z1157⟩,⟨(R Z1754 u36 36),Z6230,(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R u49 Z2694 49),Z7110,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3827,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1248 u84 84),(R (R (R Z5157 u14 14) u36 36) u78 78),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1973,Z6614,Z1973,Z1973⟩,⟨(R u56 Z2854 56),Z7415,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z4183 u14 14) u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u92 Z1390 92),(R (R Z5364 u36 36) u84 84),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2205,Z6814,Z2205,Z2205⟩,⟨(R u109 Z3134 109),Z7544,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3145 109),Z7555,(R u1 Z5 1)⟩,⟨(R u16 Z783 16),(R Z4261 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u92 Z1395 92),(R Z5380 u84 84),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2216 43),Z6821,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨(R Z163 u36 36),Z3321,Z7667,(R Z163 u36 36)⟩,⟨Z1068,Z4849,Z1068,Z1068⟩,⟨Z1584,(R Z5919 u94 94),Z1584,Z1584⟩,⟨(R u113 Z2510 113),Z6963,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z325,Z3574,Z7829,Z325⟩,⟨Z1162,(R (R (R Z5077 u14 14) u78 78) u84 84),Z1162,Z1162⟩,⟨Z1772,(R Z6314 u94 94),Z1772,Z1772⟩,⟨(R u113 Z2714 113),Z7116,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z3842,Z455,Z455⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5165 u14 14) u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1982,Z6634,Z1982,Z1982⟩,⟨(R u56 Z2859 56),Z7422,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3184,Z7575,(R u65 Z28 65)⟩,⟨Z904,(R (R Z4751 u14 14) u78 78),Z904,Z904⟩,⟨Z1468,Z5443,Z1468,Z1468⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6858,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨(R Z192 u84 84),Z3376,Z7685,(R Z192 u84 84)⟩,⟨Z1098,(R (R Z4907 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1603,Z6014,Z1603,Z1603⟩,⟨(R u49 Z2528 49),Z6981,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z348,Z3614,Z7849,Z348⟩,⟨Z1183,(R (R Z5096 u14 14) u78 78),Z1183,Z1183⟩,⟨(R u107 Z1830 107),Z6382,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2769,Z7195,Z2769,Z2769⟩⟩,⟨⟨(R Z507 u78 78),Z3876,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1292,(R Z5201 u84 84),Z1292,Z1292⟩,⟨Z2032,Z6717,Z2032,Z2032⟩,⟨(R u60 Z2947 60),(R Z7453 u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3238,(R Z7604 u94 94),(R u1 Z45 1)⟩,⟨Z953,Z4770,Z953,Z953⟩,⟨(R Z1514 u94 94),(R Z5551 u36 36),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2323 109),Z6889,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z247,Z3489,(R Z7769 u94 94),Z247⟩,⟨Z1114,(R Z4950 u84 84),Z1114,Z1114⟩,⟨Z1620,Z6094,Z1620,Z1620⟩,⟨Z2575,Z7018,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z364 16),Z3680,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1199,(R (R (R Z5118 u14 14) u36 36) u78 78),Z1199,Z1199⟩,⟨Z1882,Z6450,Z1882,Z1882⟩,⟨(R u56 Z2797 56),Z7236,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4050 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1325,Z5258,Z1325,Z1325⟩,⟨Z2079,Z6752,Z2079,Z2079⟩,⟨(R Z2995 u124 124),Z7481,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u60 (R u56 Z3269 56) 60),(R Z7634 u94 94),(R u1 Z102 1)⟩,⟨Z993,Z4801,Z993,Z993⟩,⟨Z1541,Z5642,Z1541,Z1541⟩,⟨(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z6935,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112)⟩⟩,⟨⟨Z292,Z3524,(R Z7790 u94 94),Z292⟩,⟨(R Z1146 u94 94),(R (R Z5058 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u92 Z1658 92),Z6182,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7077,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z391,Z3769,Z391,Z391⟩,⟨(R u56 Z1216 56),(R (R Z5140 u14 14) u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1955,(R Z6570 u94 94),Z1955,Z1955⟩,⟨(R u56 Z2843 56),Z7398,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4153 u14 14) u36 36) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1371,(R Z5334 u84 84),Z1371,Z1371⟩,⟨Z2169,Z6795,Z2169,Z2169⟩,⟨(R u60 (R Z3074 u28 28) 60),Z7510,(R u60 (R Z3074 u28 28) 60),(R u60 (R Z3074 u28 28) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3153,Z7560,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4440,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1440 92),(R (R Z5384 u36 36) u84 84),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2226 107),Z6826,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R Z167 u36 36),Z3325,Z7673,(R Z167 u36 36)⟩,⟨Z1076,Z4866,Z1076,Z1076⟩,⟨Z1588,Z5970,Z1588,Z1588⟩,⟨(R u113 Z2514 113),Z6967,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z332,Z3589,Z7835,Z332⟩,⟨Z1166,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1166,Z1166⟩,⟨Z1778,Z6330,Z1778,Z1778⟩,⟨(R u113 Z2725 113),(R Z7141 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3858,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1260,(R (R Z5172 u14 14) u78 78),Z1260,Z1260⟩,⟨(R Z1991 u110 110),Z6654,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u56 Z2864 56),Z7427,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3195,Z7581,(R u65 Z32 65)⟩,⟨Z908,(R (R Z4755 u14 14) u78 78),Z908,Z908⟩,⟨Z1477,Z5487,Z1477,Z1477⟩,⟨(R u107 Z2270 107),Z6871,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3384,(R Z7698 u94 94),(R u1 Z200 1)⟩,⟨Z1102,(R (R Z4911 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1607,Z6034,Z1607,Z1607⟩,⟨(R u49 Z2532 49),(R Z7002 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z352,Z3619,Z352,Z352⟩,⟨Z1187,(R (R Z5103 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1867,Z6398,Z1867,Z1867⟩,⟨Z2779,Z7210,Z2779,Z2779⟩⟩,⟨⟨(R Z511 u78 78),Z3880,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1302,Z5208,Z1302,Z1302⟩,⟨(R Z2043 u111 111),Z6723,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u60 Z2962 60),(R Z7457 u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3244,Z7610,(R u65 Z65 65)⟩,⟨Z959,Z4774,Z959,Z959⟩,⟨Z1518,Z5575,Z1518,Z1518⟩,⟨(R u109 Z2327 109),Z6897,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3496,(R Z7774 u94 94),(R Z268 u14 14)⟩,⟨Z1125,Z4971,Z1125,Z1125⟩,⟨Z1625,Z6118,Z1625,Z1625⟩,⟨(R u49 Z2591 49),Z7028,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3688,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1204,(R (R Z5125 u14 14) u78 78),Z1204,Z1204⟩,⟨Z1886,Z6478,Z1886,Z1886⟩,⟨Z2828,(R Z7257 u94 94),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1335 92),Z5276,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u112 Z2086 112),Z6780,(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z2999,Z7485,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u60 Z3277 60),(R Z7653 u94 94),(R u65 Z117 65)⟩,⟨Z1001,Z4813,Z1001,Z1001⟩,⟨Z1572,Z5671,Z1572,Z1572⟩,⟨(R u49 Z2492 49),Z6940,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3543,(R Z7794 u94 94),(R Z297 u78 78)⟩,⟨Z1150,(R (R Z5062 u14 14) u78 78),Z1150,Z1150⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6202,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7086 u94 94),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z400 u80 80),Z3810,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1220 56),(R (R Z5147 u14 14) u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1962,(R Z6582 u94 94),Z1962,Z1962⟩,⟨(R u56 Z2847 56),Z7405,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4158 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1382 u28 28),(R (R Z5343 u36 36) u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2178,Z6801,Z2178,Z2178⟩,⟨(R u60 (R Z3078 u28 28) 60),(R Z7532 u94 94),(R u60 (R Z3078 u28 28) 60),(R u60 (R Z3078 u28 28) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3171,Z7566,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4588,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 (R Z1460 u84 84) 92),(R Z5396 u84 84),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u107 Z2232 107),(R Z6848 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z178,Z3351,Z7677,Z178⟩,⟨Z1089,(R Z4870 u36 36),Z1089,Z1089⟩,⟨Z1592,Z5986,Z1592,Z1592⟩,⟨(R u113 Z2518 113),(R Z6973 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z336,Z3599,Z7840,Z336⟩,⟨Z1175,(R (R Z5088 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1782,Z6346,Z1782,Z1782⟩,⟨(R u56 Z2737 56),Z7163,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z485 u14 14),Z3862,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1278,(R (R Z5182 u14 14) u78 78),Z1278,Z1278⟩,⟨Z1996,Z6678,Z1996,Z1996⟩,⟨(R u49 Z2902 49),Z7431,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3209 u94 94) u110 110),Z7587,(R u1 Z37 1)⟩,⟨Z929,(R (R (R Z4759 u14 14) u36 36) u78 78),Z929,Z929⟩,⟨Z1490,Z5521,Z1490,Z1490⟩,⟨(R u107 Z2277 107),Z6875,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3415,(R Z7703 u94 94),(R u65 Z226 65)⟩,⟨Z1106,(R (R Z4915 u14 14) u78 78),Z1106,Z1106⟩,⟨Z1611,Z6054,Z1611,Z1611⟩,⟨(R u113 Z2552 113),(R Z7006 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z356,Z3635,Z356,Z356⟩,⟨Z1191,(R (R Z5107 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1874,Z6418,Z1874,Z1874⟩,⟨(R Z2783 u120 120),Z7219,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u43 Z531 43),Z3884,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1307,Z5224,Z1307,Z1307⟩,⟨(R Z2048 u111 111),Z6727,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2979,Z7463,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3260 u111 111),Z7623,(R u65 Z69 65)⟩,⟨Z981,(R Z4785 u84 84),Z981,Z981⟩,⟨Z1524,Z5611,Z1524,Z1524⟩,⟨(R u45 Z2337 45),(R Z6908 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3503,(R Z7780 u94 94),(R Z272 u14 14)⟩,⟨Z1133,Z5000,Z1133,Z1133⟩,⟨(R u16 Z1633 16),Z6142,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2605 113),Z7032,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z372,Z3719,Z372,Z372⟩,⟨(R u56 Z1208 56),(R (R (R Z5129 u14 14) u36 36) u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u45 Z1892 45),Z6502,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2833,(R Z7261 u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4138 u14 14) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1342,Z5301,Z1342,Z1342⟩,⟨(R Z2098 u120 120),Z6785,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u107 Z3037 107),(R Z7492 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3294,(R Z7657 u94 94),(R u65 Z127 65)⟩,⟨(R Z1010 u28 28),Z4819,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1576,Z5716,Z1576,Z1576⟩,⟨(R u49 Z2499 49),Z6944,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z308,Z3550,Z7806,Z308⟩,⟨Z1154,(R (R Z5066 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6218,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2681,Z7104,Z2681,Z2681⟩⟩,⟨⟨(R Z404 u80 80),Z3823,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1230,(R (R Z5151 u14 14) u78 78),Z1230,Z1230⟩,⟨Z1968,(R Z6598 u94 94),Z1968,Z1968⟩,⟨(R u56 Z2851 56),Z7411,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z750,(R (R Z4166 u14 14) u78 78),Z750,Z750⟩,⟨(R u92 Z1387 92),(R Z5352 u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2202 u110 110),(R Z6809 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u45 Z3113 45),(R Z7538 u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3179,Z7571,(R u65 Z24 65)⟩,⟨Z883,Z4737,Z883,Z883⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),Z5423,(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u107 Z2239 107),(R Z6853 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R Z188 u84 84),Z3359,Z7681,(R Z188 u84 84)⟩,⟨Z1094,Z4903,Z1094,Z1094⟩,⟨Z1599,Z6005,Z1599,Z1599⟩,⟨(R u49 Z2524 49),Z6977,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z343,Z3606,Z7845,Z343⟩,⟨Z1179,(R (R Z5092 u14 14) u78 78),Z1179,Z1179⟩,⟨(R u107 Z1818 107),(R Z6366 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2750 56),Z7189,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z500,Z3868,Z500,Z500⟩,⟨Z1284,(R Z5196 u84 84),Z1284,Z1284⟩,⟨Z2020,Z6698,Z2020,Z2020⟩,⟨(R u113 Z2934 113),Z7438,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3232,(R Z7600 u94 94),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),(R (R Z4766 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1507,(R Z5542 u36 36),Z1507,Z1507⟩,⟨(R u45 Z2309 45),Z6880,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3460,Z7723,(R u65 Z233 65)⟩,⟨Z1110,Z4931,Z1110,Z1110⟩,⟨Z1615,Z6074,Z1615,Z1615⟩,⟨(R u113 Z2556 113),Z7011,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,Z3644,Z360,Z360⟩,⟨Z1195,(R (R Z5114 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1878,Z6434,Z1878,Z1878⟩,⟨(R u56 Z2791 56),(R Z7229 u94 94),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z3978 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1315,Z5245,Z1315,Z1315⟩,⟨(R u56 Z2059 56),(R Z6739 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2991,Z7475,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z88,Z3264,Z7628,Z88⟩,⟨(R Z986 u84 84),(R Z4791 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1532,Z5625,Z1532,Z1532⟩,⟨(R u112 Z2478 112),Z6915,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z283,Z3517,(R Z7785 u94 94),Z283⟩,⟨(R Z1142 u94 94),Z5034,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u16 Z1641 16),Z6162,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2617 113),Z7068,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z383,Z3739,Z383,Z383⟩,⟨Z1212,(R (R Z5136 u14 14) u78 78),Z1212,Z1212⟩,⟨(R u109 Z1931 109),Z6518,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2837 u120 120),Z7286,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4146 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1349 92),(R Z5329 u84 84),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6790,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7503 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z141,Z3317,Z7662,Z141⟩,⟨Z1063,Z4836,Z1063,Z1063⟩,⟨Z1580,Z5773,Z1580,Z1580⟩,⟨(R u113 Z2506 113),Z6958,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z321,Z3559,Z7815,Z321⟩,⟨Z1158,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1158,Z1158⟩,⟨(R Z1755 u36 36),Z6294,(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R u49 Z2700 49),Z7111,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3828,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z5158 u14 14) u36 36) u78 78),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1975,Z6618,Z1975,Z1975⟩,⟨(R u56 Z2855 56),Z7417,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z4184 u14 14) u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u92 Z1391 92),(R Z5367 u84 84),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R Z2206 u110 110),Z6816,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u109 Z3137 109),Z7545,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 Z3147 109),Z7557,(R u1 Z7 1)⟩,⟨(R u16 Z785 16),(R (R Z4280 u36 36) u84 84),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1397,(R Z5381 u84 84),Z1397,Z1397⟩,⟨(R u43 Z2222 43),Z6823,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R Z164 u36 36),Z3322,Z7668,(R Z164 u36 36)⟩,⟨Z1070,(R Z4850 u36 36),Z1070,Z1070⟩,⟨Z1585,Z5954,Z1585,Z1585⟩,⟨(R u113 Z2511 113),Z6964,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z328,Z3575,Z7831,Z328⟩,⟨Z1163,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1163,Z1163⟩,⟨Z1774,Z6318,Z1774,Z1774⟩,⟨(R u113 Z2718 113),Z7117,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z459,Z3847,Z459,Z459⟩,⟨Z1254,(R (R Z5166 u14 14) u78 78),Z1254,Z1254⟩,⟨Z1985,Z6638,Z1985,Z1985⟩,⟨(R u56 Z2860 56),Z7423,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3185,Z7576,(R u65 Z29 65)⟩,⟨Z905,(R (R (R Z4752 u14 14) u78 78) u84 84),Z905,Z905⟩,⟨Z1471,Z5456,Z1471,Z1471⟩,⟨(R u43 Z2246 43),Z6863,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R Z193 u84 84),Z3378,Z7686,(R Z193 u84 84)⟩,⟨Z1099,(R (R Z4908 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1604,Z6018,Z1604,Z1604⟩,⟨(R u49 Z2529 49),(R Z6983 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z349,Z3615,Z7850,Z349⟩,⟨Z1184,(R (R Z5100 u14 14) u78 78),Z1184,Z1184⟩,⟨Z1833,Z6386,Z1833,Z1833⟩,⟨Z2770,Z7196,Z2770,Z2770⟩⟩,⟨⟨(R Z508 u78 78),Z3877,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1293,(R Z5202 u84 84),Z1293,Z1293⟩,⟨Z2035,Z6718,Z2035,Z2035⟩,⟨(R u60 Z2949 60),(R Z7454 u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3239,Z7605,(R u65 Z62 65)⟩,⟨Z954,Z4771,Z954,Z954⟩,⟨(R Z1515 u94 94),(R Z5558 u36 36),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2324 109),(R Z6892 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z251,Z3491,(R Z7771 u94 94),Z251⟩,⟨Z1115,(R Z4951 u84 84),Z1115,Z1115⟩,⟨Z1621,Z6102,Z1621,Z1621⟩,⟨(R u49 Z2576 49),Z7021,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z365,Z3682,Z365,Z365⟩,⟨Z1200,(R (R Z5119 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1883,(R Z6458 u94 94),Z1883,Z1883⟩,⟨Z2807,(R Z7239 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4052 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1326,Z5267,Z1326,Z1326⟩,⟨(R u112 Z2080 112),Z6758,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R Z2996 u124 124),Z7482,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u60 Z3271 60),Z7637,(R u1 Z104 1)⟩,⟨Z995,Z4805,Z995,Z995⟩,⟨(R Z1543 u14 14),Z5652,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z6937 u94 94),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨(R Z294 u78 78),Z3525,(R Z7791 u94 94),(R Z294 u78 78)⟩,⟨(R Z1147 u94 94),(R (R Z5059 u14 14) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1660,Z6186,Z1660,Z1660⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7078,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z392,Z3771,Z392,Z392⟩,⟨(R u56 Z1217 56),(R (R Z5141 u14 14) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1956,(R Z6574 u94 94),Z1956,Z1956⟩,⟨(R u56 Z2844 56),Z7399,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4154 u14 14) u36 36) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1377,(R Z5338 u84 84),Z1377,Z1377⟩,⟨Z2174,(R Z6797 u94 94),Z2174,Z2174⟩,⟨(R u60 (R Z3075 u28 28) 60),Z7511,(R u60 (R Z3075 u28 28) 60),(R u60 (R Z3075 u28 28) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3158,Z7562,(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4554 u36 36),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1442 92),(R (R Z5388 u36 36) u84 84),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2228 107),Z6827,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z172,Z3326,Z7674,Z172⟩,⟨Z1077,Z4867,Z1077,Z1077⟩,⟨Z1589,Z5974,Z1589,Z1589⟩,⟨(R u113 Z2515 113),Z6968,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z333,Z3591,Z7836,Z333⟩,⟨Z1167,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1167,Z1167⟩,⟨Z1779,Z6334,Z1779,Z1779⟩,⟨(R u113 Z2726 113),(R Z7142 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3859,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1267,(R (R Z5176 u14 14) u78 78),Z1267,Z1267⟩,⟨(R Z1993 u110 110),Z6658,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u56 Z2865 56),Z7428,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3205 u110 110),Z7583,(R u65 Z34 65)⟩,⟨Z926,(R (R Z4756 u14 14) u78 78),Z926,Z926⟩,⟨Z1480,Z5513,Z1480,Z1480⟩,⟨(R u107 Z2272 107),Z6872,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3385,(R Z7699 u94 94),(R u1 Z206 1)⟩,⟨Z1103,(R (R (R Z4912 u14 14) u36 36) u78 78),Z1103,Z1103⟩,⟨Z1608,Z6042,Z1608,Z1608⟩,⟨(R u113 Z2549 113),(R Z7003 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z353,Z3620,Z353,Z353⟩,⟨Z1188,(R (R Z5104 u14 14) u78 78),Z1188,Z1188⟩,⟨Z1869,Z6402,Z1869,Z1869⟩,⟨Z2780,Z7215,Z2780,Z2780⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨Z1304,Z5214,Z1304,Z1304⟩,⟨(R Z2044 u111 111),Z6724,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2965,(R Z7458 u94 94),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3246,Z7611,(R u65 Z66 65)⟩,⟨Z960,(R Z4775 u36 36),Z960,Z960⟩,⟨Z1520,Z5576,Z1520,Z1520⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z6902,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩⟩,⟨⟨(R Z269 u14 14),Z3498,(R Z7775 u94 94),(R Z269 u14 14)⟩,⟨Z1127,Z4977,Z1127,Z1127⟩,⟨Z1627,Z6126,Z1627,Z1627⟩,⟨(R u113 Z2602 113),Z7029,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z369,Z3708,Z369,Z369⟩,⟨(R u56 Z1205 56),(R (R Z5126 u14 14) u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1887,Z6486,Z1887,Z1887⟩,⟨Z2830,(R Z7258 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z589 u28 28),(R (R (R Z4128 u14 14) u78 78) u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1336 92),(R Z5284 u36 36),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2088,Z6781,Z2088,Z2088⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7488,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u56 Z3279 56),(R Z7654 u94 94),(R u65 Z118 65)⟩,⟨Z1002,Z4814,Z1002,Z1002⟩,⟨Z1573,Z5685,Z1573,Z1573⟩,⟨(R u49 Z2493 49),Z6941,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3545,(R Z7795 u94 94),(R Z298 u78 78)⟩,⟨Z1151,(R (R Z5063 u14 14) u78 78),Z1151,Z1151⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6206,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7095,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z401 u80 80),Z3813,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u56 Z1221 56),(R (R (R Z5148 u14 14) u36 36) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1964,(R Z6586 u94 94),Z1964,Z1964⟩,⟨(R u56 Z2848 56),Z7406,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4160 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1383 u28 28),(R Z5345 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2196,Z6802,Z2196,Z2196⟩,⟨Z3105,(R Z7534 u94 94),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3173,Z7567,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4616 u36 36),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R Z5407 u84 84),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u107 Z2233 107),(R Z6850 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z180,Z3352,Z7678,Z180⟩,⟨Z1090,(R Z4875 u36 36),Z1090,Z1090⟩,⟨Z1593,(R Z5994 u94 94),Z1593,Z1593⟩,⟨(R u113 Z2519 113),Z6974,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z3601,Z7841,Z340⟩,⟨Z1176,(R (R Z5089 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1784,Z6350,Z1784,Z1784⟩,⟨(R u56 Z2745 56),Z7165,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z488,Z3863,Z488,Z488⟩,⟨Z1279,(R (R Z5192 u14 14) u78 78),Z1279,Z1279⟩,⟨Z2006,Z6682,Z2006,Z2006⟩,⟨(R u113 Z2921 113),Z7432,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3210 u94 94) u110 110),(R Z7597 u94 94),(R u1 Z38 1)⟩,⟨(R Z930 u84 84),(R (R Z4760 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1503,Z5530,Z1503,Z1503⟩,⟨(R u45 Z2299 45),Z6876,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3417,(R Z7704 u94 94),(R u65 Z227 65)⟩,⟨Z1107,(R (R Z4919 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1612,Z6058,Z1612,Z1612⟩,⟨(R u113 Z2553 113),(R Z7007 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z357,Z3637,Z357,Z357⟩,⟨Z1192,(R (R Z5108 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1875,Z6422,Z1875,Z1875⟩,⟨(R Z2784 u120 120),Z7223,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u107 Z542 107),Z3885,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1312,Z5225,Z1312,Z1312⟩,⟨Z2049,Z6729,Z2049,Z2049⟩,⟨Z2982,Z7464,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3261 u111 111),Z7625,(R u65 Z70 65)⟩,⟨(R Z983 u84 84),(R Z4786 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1526,Z5615,Z1526,Z1526⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6910,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3505,(R Z7782 u94 94),(R Z273 u14 14)⟩,⟨Z1134,(R Z5003 u36 36),Z1134,Z1134⟩,⟨(R u16 Z1635 16),Z6150,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2613 113),Z7033,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3722,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1209,(R (R Z5130 u14 14) u78 78),Z1209,Z1209⟩,⟨(R u109 Z1918 109),Z6506,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2834 u120 120),(R Z7263 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4140 u14 14) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1343,Z5312,Z1343,Z1343⟩,⟨Z2102,Z6787,Z2102,Z2102⟩,⟨(R u107 Z3041 107),Z7493,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u112 Z3300 112),(R Z7658 u94 94),(R u65 Z128 65)⟩,⟨(R Z1014 u28 28),Z4820,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1577,Z5730,Z1577,Z1577⟩,⟨(R u49 Z2500 49),Z6945,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z309,Z3553,Z7808,Z309⟩,⟨Z1155,(R (R Z5067 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1731,Z6222,Z1731,Z1731⟩,⟨(R u49 Z2682 49),Z7107,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3825,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1235,(R (R Z5155 u14 14) u78 78),Z1235,Z1235⟩,⟨Z1969,Z6606,Z1969,Z1969⟩,⟨(R u56 Z2852 56),Z7412,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z764,(R (R Z4168 u14 14) u78 78),Z764,Z764⟩,⟨(R u92 Z1388 92),(R Z5362 u84 84),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2203 u110 110),Z6812,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u45 Z3115 45),Z7541,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3180,Z7572,(R u65 Z25 65)⟩,⟨Z894,Z4739,Z894,Z894⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),Z5430,(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u107 Z2240 107),(R Z6854 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z189,Z3372,Z7682,Z189⟩,⟨Z1095,(R (R Z4904 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1600,Z6006,Z1600,Z1600⟩,⟨(R u49 Z2525 49),Z6978,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z344,Z3608,Z7846,Z344⟩,⟨Z1180,(R (R (R Z5093 u14 14) u36 36) u78 78),Z1180,Z1180⟩,⟨(R u107 Z1819 107),Z6370,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2754,Z7190,Z2754,Z2754⟩⟩,⟨⟨Z501,Z3873,Z501,Z501⟩,⟨Z1286,(R Z5197 u84 84),Z1286,Z1286⟩,⟨Z2021,Z6702,Z2021,Z2021⟩,⟨(R u113 Z2937 113),Z7439,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3234,(R Z7601 u94 94),(R u1 Z42 1)⟩,⟨Z934,(R (R Z4767 u14 14) u78 78),Z934,Z934⟩,⟨Z1509,Z5543,Z1509,Z1509⟩,⟨(R u45 Z2311 45),Z6883,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3465,Z7725,(R u65 Z237 65)⟩,⟨Z1111,Z4935,Z1111,Z1111⟩,⟨Z1616,Z6082,Z1616,Z1616⟩,⟨(R u113 Z2557 113),Z7012,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3671,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1196,(R (R Z5115 u14 14) u78 78),Z1196,Z1196⟩,⟨Z1879,Z6438,Z1879,Z1879⟩,⟨(R u56 Z2794 56),Z7232,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z3979 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1316,Z5247,Z1316,Z1316⟩,⟨(R u56 Z2065 56),Z6740,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2992,Z7476,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u60 Z3265 60),Z7629,(R u1 Z89 1)⟩,⟨Z988,(R Z4797 u84 84),Z988,Z988⟩,⟨Z1534,Z5630,Z1534,Z1534⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),Z6916,(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩⟩,⟨⟨Z285,Z3519,(R Z7787 u94 94),Z285⟩,⟨(R Z1143 u94 94),Z5045,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u16 Z1645 16),Z6166,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2626,Z7069,Z2626,Z2626⟩⟩,⟨⟨Z385,Z3756,Z385,Z385⟩,⟨Z1213,(R (R Z5137 u14 14) u78 78),Z1213,Z1213⟩,⟨Z1939,Z6522,Z1939,Z1939⟩,⟨(R Z2838 u120 120),Z7289,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z618,(R (R Z4148 u14 14) u78 78),Z618,Z618⟩,⟨Z1353,(R Z5330 u84 84),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6792,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3047 u124 124),Z7504,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z147,Z3318,Z7663,Z147⟩,⟨Z1064,Z4837,Z1064,Z1064⟩,⟨Z1581,Z5777,Z1581,Z1581⟩,⟨(R u113 Z2507 113),Z6959,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z322,Z3560,Z7816,Z322⟩,⟨Z1159,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1159,Z1159⟩,⟨Z1756,Z6298,Z1756,Z1756⟩,⟨(R u113 Z2708 113),Z7112,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R (R Z5159 u14 14) u36 36) u78 78),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1976,Z6622,Z1976,Z1976⟩,⟨(R u56 Z2856 56),Z7418,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z4186 u14 14) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u92 Z1392 92),(R Z5371 u84 84),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2212 43),Z6817,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3139 109),Z7552,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40408 ok40408)
