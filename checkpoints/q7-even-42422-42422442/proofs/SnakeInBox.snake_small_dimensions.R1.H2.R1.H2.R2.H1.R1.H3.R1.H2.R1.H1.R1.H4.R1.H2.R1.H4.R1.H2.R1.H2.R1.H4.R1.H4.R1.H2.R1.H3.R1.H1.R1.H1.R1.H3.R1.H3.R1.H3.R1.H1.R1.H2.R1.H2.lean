import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s34443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227961) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 92369177608216) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 131955623329876) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 16376389748) (lf 15906726091) (lf 15906726091))) (node (node (lf 92919001325703) (lf 3309929) (lf 92919001325703) (lf 92919001325703)) (node (lf 11142328850567661928462) (lf 954855485616750620) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 778311) (lf 122606285029384) (lf 778311) (lf 778311)) (node (lf 62129856946225) (lf 107761535320076) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7748434236364146507923) (lf 113260637044764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004373065187498) (lf 9150341752166807830558) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810525) (lf 950360686377500692) (lf 1810525) (lf 1810525)) (node (lf 13872496543862660726840) (lf 104464342564912) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10478164998020038557708) (lf 17046986878) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 125908377215173) (lf 9371873823335123632168) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 116010825220144) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 7010591501604692099110) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 131951596797976) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893214409) (lf 8855337980866691924032) (lf 13893214409) (lf 13893214409)) (node (lf 139104396091627) (lf 1062937482117349384) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597722763) (lf 3178869) (lf 9597722763) (lf 9597722763)) (node (lf 16443187379) (lf 16107044892) (lf 16443187379) (lf 16443187379)) (node (lf 1630359) (lf 1071972718918615048) (lf 1630359) (lf 1630359)) (node (lf 16443662515) (lf 882783596853985294) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235077) (lf 954852741804097566) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980091053) (lf 136350046027806) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 116010826072120) (lf 16980353229) (lf 16980353229)) (node (lf 8523833459) (lf 1062952876890751036) (lf 8523833459) (lf 8523833459))) (node (node (lf 123705863954585) (lf 1135014321366990912) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486430125394151096454) (lf 13825835086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986864231) (lf 1062965522482430002) (lf 7986864231) (lf 7986864231)) (node (lf 3162383) (lf 1044936275599491120) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059301) (lf 9371846792941266337816) (lf 103915460059301) (lf 103915460059301)) (node (lf 16175079625) (lf 9371900858127027437632) (lf 16175079625) (lf 16175079625)) (node (lf 9298240007368016167084) (lf 1044909887320358920) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 1098981675520901284) (lf 1080973869248479260) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 16711885013) (lf 1062965519932293132) (lf 16711885013) (lf 16711885013)) (node (lf 16980549875) (lf 10738630676) (lf 16980549875) (lf 16980549875))) (node (node (lf 1253401) (lf 136350985551939) (lf 1253401) (lf 1253401)) (node (lf 35738356260921) (lf 8855446048566051340318) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101272225) (lf 1004393987374891044) (lf 15101272225) (lf 15101272225)) (node (lf 14020088513050675347548) (lf 6272640672762163413028) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1466531) (lf 1135023665269669972) (lf 1466531) (lf 1466531)) (node (lf 15638012041) (lf 1080987067414872160) (lf 15638012041) (lf 15638012041)) (node (lf 66527500509225) (lf 1071972722408276028) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473693) (lf 16375513136) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 7449485355) (lf 9372062965723380514840) (lf 7449485355) (lf 7449485355)) (node (lf 121510599237829) (lf 9150593983432754987092) (lf 121510599237829) (lf 121510599237829)) (node (lf 7449927759) (lf 666609713886167052) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805698697) (lf 10201096216) (lf 10805698697) (lf 10805698697)) (node (lf 16711622825) (lf 1135023662652096540) (lf 16711622825) (lf 16711622825)) (node (lf 1007643) (lf 950362884998135822) (lf 1007643) (lf 1007643)) (node (lf 8523800691) (lf 11007164452) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 106115624272032) (lf 138549740404776) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990887) (lf 950357389050527782) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902529118) (lf 103365099356196) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127004935774343) (lf 927825091356753944) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928551661581) (lf 136352864600136) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803241) (lf 14161576004) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162411) (lf 127556100358206) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3277117) (lf 155659) (lf 155659)) (node (lf 31338833158153) (lf 9150341748868272947224) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556239) (lf 131956428636256) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943787) (lf 6051171642093026263048) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490004101) (lf 3195245) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446953) (lf 1134999473395925020) (lf 62126769446953) (lf 62126769446953)) (node (lf 974871) (lf 1004393985495842824) (lf 974871) (lf 974871)) (node (lf 13577312605488510992432) (lf 81373390077966) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46731190509587) (lf 123158389325852) (lf 46731190509587) (lf 46731190509587)) (node (lf 1126004372394033306) (lf 954857689606422558) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6510321693) (lf 1044951121959649300) (lf 6510321693) (lf 6510321693)) (node (lf 136905641107641) (lf 130852622024752) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551960982613777399822) (lf 900827140743299136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172896167502018) (lf 9298113868637915480104) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 116011630624816) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (node (lf 128105521160329) (lf 7379562404179991855128) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101190345) (lf 8265060184905422045248) (lf 15101190345) (lf 15101190345)) (node (lf 130307900154029) (lf 738665108900970504) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624500363) (lf 3211639) (lf 13624500363) (lf 13624500363)) (node (lf 16443138197) (lf 900825483422728220) (lf 16443138197) (lf 16443138197)) (node (lf 6510288981) (lf 14966390792) (lf 6510288981) (lf 6510288981)) (node (lf 66528306159701) (lf 104463134605326) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237015) (lf 13087604776) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 7527136360068471586846) (lf 16980091053) (lf 16980091053)) (node (lf 1040479) (lf 122608298491966) (lf 1040479) (lf 1040479)) (node (lf 16980599027) (lf 1044939577892864062) (lf 16980599027) (lf 16980599027))) (node (node (lf 12953329817) (lf 954873085252239432) (lf 12953329817) (lf 12953329817)) (node (lf 57729259970569) (lf 16644407416) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 950363987328352312) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 12616958000) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 9150512885654113337368) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069697327304) (lf 7822338331533634011208) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 9298240007367613317292) (lf 8560117987306438590472) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43432789794823) (lf 3441021) (lf 43432789794823) (lf 43432789794823)) (node (lf 1098981675520786580) (lf 1008918473160097820) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 15101272217) (lf 14966423564) (lf 15101272217) (lf 15101272217)) (node (lf 136905641205973) (lf 9002893894868871446548) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573011789929414664) (lf 13087801408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11806208975238779568176) (lf 9298275992726942973982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942181) (lf 950363985986175012) (lf 942181) (lf 942181)) (node (lf 14020088509751603462204) (lf 91270471270436) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10773348921001831055364) (lf 1135030264486920288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302231115) (lf 113262583201856) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 950367286265937982) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440927) (lf 103366441533496) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4228259855) (lf 900806791724777500) (lf 4228259855) (lf 4228259855)) (node (lf 134704470204565) (lf 9372081013107238862932) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203907735783) (lf 846764700271607820) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1155209) (lf 918841536568459288) (lf 1155209) (lf 1155209)) (node (lf 136901614182553) (lf 1144037459110920220) (lf 136901614182553) (lf 136901614182553)) (node (lf 1810635) (lf 1071972719321268238) (lf 1810635) (lf 1810635)) (node (lf 17114800375) (lf 828753601639153702) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579283) (lf 16107462768) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 7600923341861002149928) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1004407181648838694) (lf 1925315) (lf 1925315)) (node (lf 115457101795695841518534718) (lf 107763145932836) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1035920284480454790) (lf 1116976278524887064) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124504285601153036) (lf 123158993305676) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8855486620552901755048) (lf 1099005866588143720) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522863) (lf 130855037943876) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 57728186064937) (lf 1080958478770372632) (lf 57728186064937) (lf 57728186064937)) (node (lf 12322920488879339945998) (lf 136355548954736) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930667) (lf 81372987424776) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13490266249) (lf 3342701) (lf 13490266249) (lf 13490266249)) (node (lf 168232929878050) (lf 131952938975260) (lf 168232929878050) (lf 168232929878050)) (node (lf 1777863) (lf 950357387037261832) (lf 1777863) (lf 1777863)) (node (lf 132507192107241) (lf 1062937482520002574) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190509573) (lf 139651063988252) (lf 46731190509573) (lf 46731190509573)) (node (lf 173731159212093) (lf 1135001674701570078) (lf 173731159212093) (lf 173731159212093)) (node (lf 8389369933) (lf 1098994317488193556) (lf 8389369933) (lf 8389369933)) (node (lf 1121531563521802424) (lf 11946688562) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 105014166282383) (lf 927847081589628992) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670172895966150788) (lf 9298167911833444024360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 134154579509296) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 8781496949281563050026) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962468488) (lf 8265006119719660945432) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1843407) (lf 7822347334334842257472) (lf 1843407) (lf 1843407)) (node (lf 139104396091597) (lf 8781388844198808289288) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1207006482449645572) (lf 3408249) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12416491669) (lf 1008911876090232860) (lf 12416491669) (lf 12416491669)) (node (lf 6510288969) (lf 950350790235832332) (lf 6510288969) (lf 6510288969)) (node (lf 66528306045013) (lf 127552879132686) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2080563219) (lf 1008913530189774888) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956063) (lf 8855301933377975222302) (lf 69823350956063) (lf 69823350956063)) (node (lf 2089183) (lf 130856044986478) (lf 2089183) (lf 2089183)) (node (lf 17114816747) (lf 1062977066146562152) (lf 17114816747) (lf 17114816747))) (node (node (lf 1008911880453079192) (lf 1144024269602144328) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12101532535098123534344) (lf 1117002670294368328) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15503777959) (lf 1071972722139840568) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 1098986069003108400) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674276) (lf 8855446045267516456984) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728707) (lf 9298167931624653324364) (lf 1728707) (lf 1728707)) (node (lf 69826572574799) (lf 107761266884616) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892706443) (lf 3383707) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 954876376337989660) (lf 66524816023577) (lf 66524816023577)) (node (lf 9150593986187708924056) (lf 1004392886386851854) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980549861) (lf 130851816718356) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715631349911) (lf 13691543628) (lf 101715631349911) (lf 101715631349911)) (node (lf 1441187619047669808) (lf 105564391079976) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876611) (lf 1062965521542905892) (lf 876611) (lf 876611)) (node (lf 1139548161054703836) (lf 1044925280483147812) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125905692598437) (lf 1144052856904466556) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772262603) (lf 136352327729216) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915945) (lf 1098994320306765886) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178789) (lf 7231979464182001549372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926082057) (lf 3195235) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449436199) (lf 1008893184392282140) (lf 7449436199) (lf 7449436199)) (node (lf 9002984002601856041108) (lf 9372081019704308629600) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372026984762366017742) (lf 8781388846397831544844) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1543675923) (lf 1144021517937393688) (lf 1543675923) (lf 1543675923)) (node (lf 12819341467) (lf 1135043453861691420) (lf 12819341467) (lf 12819341467)) (node (lf 1826971) (lf 14966439950) (lf 1826971) (lf 1826971)) (node (lf 1144050661371822310) (lf 1098969579281874982) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1269899) (lf 16644333688) (lf 1269899) (lf 1269899)) (node (lf 46734412161093) (lf 9298023796645367906344) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1071972720931880998) (lf 1876069) (lf 1876069)) (node (lf 1148553160883421374) (lf 9002776811174164250662) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 31338833174565) (lf 86871619387416) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906480331) (lf 139651667968076) (lf 15906480331) (lf 15906480331)) (node (lf 1925227) (lf 1099008065611399276) (lf 1925227) (lf 1925227)) (node (lf 3309873) (lf 130857722298476) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 112160387203096) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893197967) (lf 139654620758136) (lf 13893197967) (lf 13893197967)) (node (lf 68727060930637) (lf 87970057420808) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 1990835) (lf 13690830876) (lf 1990835) (lf 1990835)) (node (lf 2023635) (lf 1044951121154342920) (lf 2023635) (lf 2023635)) (node (lf 132507124990184) (lf 6936723447322287325198) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10268876947) (lf 10603749406) (lf 10268876947) (lf 10268876947)) (node (lf 12953559213) (lf 113260301500446) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 122606687879206) (lf 15101305037) (lf 15101305037)) (node (lf 2056315) (lf 12349341752) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843072142) (lf 1080969474624847936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893181639) (lf 9298275998224501112872) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 950362887414054962) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 130853293113386) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 7822320290746845429784) (lf 11611234443) (lf 11611234443)) (node (lf 1679561) (lf 9371873836529263165504) (lf 1679561) (lf 1679561)) (node (lf 139104127590573) (lf 6789149491433807593480) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988683) (lf 3506553) (lf 11610988683) (lf 11610988683)) (node (lf 16443220133) (lf 918844280247222300) (lf 16443220133) (lf 16443220133)) (node (lf 5973286937) (lf 950360685840629772) (lf 5973286937) (lf 5973286937)) (node (lf 13724936101522781798484) (lf 87970862727188) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268893319) (lf 1409187) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117023) (lf 8265060166213724373022) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348696) (lf 1310803) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2072701) (lf 1071986464424575084) (lf 2072701) (lf 2072701))) (node (node (lf 417827) (lf 1144026468625399884) (lf 417827) (lf 417827)) (node (lf 15638012101) (lf 1080977171810222158) (lf 15638012101) (lf 15638012101)) (node (lf 57731273269289) (lf 950363987596787772) (lf 57731273269289) (lf 57731273269289)) (node (lf 3522841) (lf 15570108464) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763625100) (lf 9150666008041444212760) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 9371900865823608832078) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523735147) (lf 6051171644292049518604) (lf 8523735147) (lf 8523735147))) (node (node (lf 927828394254614662) (lf 3506559) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12953526441) (lf 1144027563506122780) (lf 12953526441) (lf 12953526441)) (node (lf 1007699) (lf 122605076348942) (lf 1007699) (lf 1007699)) (node (lf 2023543) (lf 882795697656070180) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576596) (lf 14228414548) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 869299194305118368) (lf 116559507521576) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990885) (lf 14161313828) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 97867541135396) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15369347237) (lf 10200776728) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 113263120072776) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 1062965523690389572) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309861) (lf 127555966140476) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083657170948) (lf 3178857) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7449600039) (lf 1144001175226662940) (lf 7449600039) (lf 7449600039)) (node (lf 729111) (lf 950337595827666952) (lf 729111) (lf 729111)) (node (lf 1144046262788341966) (lf 1098955282677366796) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10134659219) (lf 548892) (lf 10134659219) (lf 10134659219)) (node (lf 16845889707) (lf 7084306415907579953182) (lf 16845889707) (lf 16845889707)) (node (lf 2056395) (lf 950350790772703252) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164312) (lf 11409817642) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478020865789331144716) (lf 16912769148) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681079912863791333380) (lf 8855337967672552390696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 1071979318270083114) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 1071947978161651750) (lf 3227907) (lf 3227907))) (node (node (lf 26940786663433) (lf 8855148807692109463576) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931085) (lf 136353267253326) (lf 13758931085) (lf 13758931085)) (node (lf 8255299691) (lf 1099009165123027054) (lf 8255299691) (lf 8255299691)) (lf 3309875))))) (node (node (node (node (node (lf 90117) (lf 3178813) (lf 90117) (lf 90117)) (node (lf 31339370061861) (lf 7084306412609045069848) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854107422429315212) (lf 136353669906516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 630578717843881992) (lf 15906726059) (lf 15906726059))) (node (node (lf 110511187370119) (lf 3342697) (lf 110511187370119) (lf 110511187370119)) (node (lf 4362477609) (lf 1008898681950502940) (lf 4362477609) (lf 4362477609)) (node (lf 778263) (lf 950349690455752712) (lf 778263) (lf 778263)) (node (lf 62129856913457) (lf 127552744914956) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220629) (lf 113254932701212) (lf 1220629) (lf 1220629)) (node (lf 1126004373065187482) (lf 9371702681051725103134) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6510321749) (lf 950362885400789012) (lf 6510321749) (lf 6510321749)) (node (lf 13872496542763149099064) (lf 107762877497392) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1302559) (lf 17046683715) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 8265096200508301541416) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 116011093688368) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 8560118003799113007142) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 136349643374616) (lf 101716168319113) (lf 101716168319113)) (node (lf 15101190349) (lf 9371846814931498893376) (lf 15101190349) (lf 15101190349)) (node (lf 132507057873069) (lf 1098966279136378888) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476770955) (lf 3228021) (lf 11476770955) (lf 11476770955)) (node (lf 12685041829) (lf 16643981340) (lf 12685041829) (lf 12685041829)) (node (lf 2023575) (lf 1071979315988381704) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 1044913185855242254) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295441557) (lf 1144021518340046878) (lf 14295441557) (lf 14295441557)) (node (lf 12953559213) (lf 138549069316126) (lf 12953559213) (lf 12953559213)) (node (lf 1135030266232471756) (lf 103364831109180) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 8523833451) (lf 1071960076145508412) (lf 8523833451) (lf 8523833451))) (node (node (lf 12953329823) (lf 1144019869408149568) (lf 12953329823) (lf 12953329823)) (node (lf 1646665) (lf 14228488276) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1098994319501459506) (lf 7449927719) (lf 7449927719)) (node (lf 3391763) (lf 12348489776) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 8265060162915189489688) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843401) (lf 8855446067257749012544) (lf 1843401) (lf 1843401)) (node (lf 8855504637150434525356) (lf 1071931485487235080) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080497675) (lf 3375485) (lf 2080497675) (lf 2080497675)) (node (lf 1098981675520901268) (lf 1144024264971190300) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14564368537) (lf 1071972719187050508) (lf 14564368537) (lf 14564368537)) (node (lf 16443662549) (lf 9932505108) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301641) (lf 12885426211) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738356260913) (lf 9150593953745941037086) (lf 35738356260913) (lf 35738356260913)) (node (lf 1013431976714764448) (lf 122606552743972) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14020088513050675347516) (lf 747687701318516772) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 1135023667417153620) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 1117024660526923888) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487820840) (lf 1098994320172548156) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522845) (lf 103366038880306) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 4228259879) (lf 9372080980121890029592) (lf 4228259879) (lf 4228259879)) (node (lf 134704738771141) (lf 9371954912317672259668) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523735119) (lf 738678309214519308) (lf 8523735119) (lf 8523735119))) (node (node (lf 1171593) (lf 13087473688) (lf 1171593) (lf 1171593)) (node (lf 16711622809) (lf 1144030862041055260) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608356753915930) (lf 950363984509779982) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800679) (lf 765703206855852070) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080612379) (lf 15033172035) (lf 2080612379) (lf 2080612379)) (node (lf 106115490054304) (lf 139649252048936) (lf 106115490054304) (lf 106115490054304)) (node (lf 1892547) (lf 950360687585460262) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902398014) (lf 104464611000356) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 92370185240710) (lf 954846689523630104) (lf 92370185240710) (lf 92370185240710)) (node (lf 12249124504285601153092) (lf 138551887888456) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136904835670185) (lf 1062977069569114216) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244331) (lf 9003056050843736145988) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309885) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 11543969816) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197523471) (lf 136354475212896) (lf 61028197523471) (lf 61028197523471)) (node (lf 15772246187) (lf 639585917098639368) (lf 15772246187) (lf 15772246187))) (node (node (lf 92919001325701) (lf 3244397) (lf 92919001325701) (lf 92919001325701)) (node (lf 1369155863667154984) (lf 1409052) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 103367511432038938879508502) (lf 1004396184519131144) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1657386792662171696) (lf 747685508603494414) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 15944596496389) (lf 138546787147804) (lf 15944596496389) (lf 15944596496389)) (node (lf 1548349) (lf 1008900885134966814) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 1062965520469164052) (lf 6241820749) (lf 6241820749)) (node (lf 136904835801273) (lf 134151156957232) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551960982613777367054) (lf 918839888039215168) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7822338331541218279556) (lf 9371900844932887904296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 127558314950704) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 846770192460939306) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 2483101701) (lf 2483101701)) (node (lf 828755251310133384) (lf 7527136356769936703512) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174932169) (lf 8855355995265201438784) (lf 16174932169) (lf 16174932169)) (node (lf 139104396091621) (lf 6789140484234552836104) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685090981) (lf 918839882200645660) (lf 12685090981) (lf 12685090981)) (node (lf 5973385289) (lf 1004380791624548364) (lf 5973385289) (lf 5973385289)) (node (lf 68727329415253) (lf 8781532962685419290638) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677910035) (lf 900827139132686376) (lf 1677910035) (lf 1677910035)) (node (lf 1564735) (lf 7600923336363444011038) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 116011631378500) (lf 778271) (lf 778271)) (node (lf 16980599019) (lf 12751994942) (lf 16980599019) (lf 16980599019))) (node (node (lf 15100813465) (lf 1008916280780783688) (lf 15100813465) (lf 15100813465)) (node (lf 12101532535098123534404) (lf 16912842876) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638257831) (lf 950367285863284792) (lf 15638257831) (lf 15638257831)) (node (lf 3227925) (lf 882809985133166640) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 9371873814539030609944) (lf 130304812884133) (lf 130304812884133)) (node (lf 696403) (lf 8855355999663247949896) (lf 696403) (lf 696403)) (node (lf 1957999) (lf 101164197019656) (lf 1957999) (lf 1957999))) (node (node (lf 5301854223) (lf 3506557) (lf 5301854223) (lf 5301854223)) (node (lf 1515577) (lf 1080976068271767580) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 950340894765252622) (lf 16711885001) (lf 16711885001)) (node (lf 16712114405) (lf 107762072190996) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330573028832560988180) (lf 13423108168) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11806208975238779568176) (lf 9372062969021915398174) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 950367284521107492) (lf 876647) (lf 876647)) (node (lf 139105067245805) (lf 765702099828031524) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1315106069256880132) (lf 1144037463741677664) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5167996939) (lf 116561118134336) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404873) (lf 1062965523287736382) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473695) (lf 104465953177656) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 7449600049) (lf 918821190502694940) (lf 7449600049) (lf 7449600049)) (node (lf 9003002018649834406084) (lf 9298240000213807661152) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203907735759) (lf 10738565132) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1319053) (lf 1080971123154092056) (lf 1319053) (lf 1319053)) (node (lf 1116998273120665752) (lf 1117024657037197340) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 2056413) (lf 1071979316391034894) (lf 2056413) (lf 2056413)) (node (lf 16712130791) (lf 846768000148668454) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579275) (lf 16107044931) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 7822284270745919422504) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1044951123167608870) (lf 1925283) (lf 1925283)) (node (lf 1148555360443678942) (lf 127554355527716) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 126455045701766) (lf 1134990677302804504) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939107644646129676) (lf 131955086458956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150634525732254580904) (lf 15570985064) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211569) (lf 129757942218856) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 1116987275789402136) (lf 57727649128457) (lf 57727649128457)) (node (lf 12322920488879339913230) (lf 138554572243056) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129722712141) (lf 738678308946083848) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 1378164161560985618) (lf 136350985551900) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 2023641) (lf 950360685572194312) (lf 2023641) (lf 2023641)) (node (lf 16175194349) (lf 10738581518) (lf 16175194349) (lf 16175194349))) (node (node (lf 10182728842672787832836) (lf 756694358199435294) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 173731159187484) (lf 105563719991326) (lf 173731159187484) (lf 173731159187484)) (node (lf 6241755165) (lf 14161182740) (lf 6241755165) (lf 6241755165)) (node (lf 9187586568371679461560) (lf 846777895753318456) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8191075032088930599054) (lf 954868685058244672) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302198343) (lf 9371954888128416448552) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 1728560) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 103365502009386) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962452104) (lf 8855301930079440338968) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1974479) (lf 8265069192104676802624) (lf 1974479) (lf 1974479)) (node (lf 139104396091565) (lf 9002749773083725561864) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1207006483456303114) (lf 3424633) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 16443187365) (lf 1080969471201902620) (lf 16443187365) (lf 16443187365)) (node (lf 8120967257) (lf 1004393985764278284) (lf 8120967257) (lf 8120967257)) (node (lf 68727329300565) (lf 130851414065166) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080563207) (lf 1080956280485314600) (lf 2080563207) (lf 2080563207)) (node (lf 8523341855) (lf 9371810767442782191646) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 130856850292846) (lf 1826975) (lf 1826975)) (node (lf 2089211) (lf 1071984265401319528) (lf 2089211) (lf 2089211))) (node (node (lf 303139) (lf 954875284275494988) (lf 303139) (lf 303139)) (node (lf 12101532535098123517960) (lf 954875282731991116) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9076870068535266164902) (lf 1098994319904112696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408153) (lf 13153894448) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 1062944631225090188) (lf 9150593950447406153752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1990867) (lf 8265096221399022469198) (lf 1990867) (lf 1990867)) (node (lf 8523751535) (lf 127552476479496) (lf 8523751535) (lf 8523751535))) (node (node (lf 10671480967) (lf 3408255) (lf 10671480967) (lf 10671480967)) (node (lf 66524279021593) (lf 1008919572671741980) (lf 66524279021593) (lf 66524279021593)) (node (lf 761931) (lf 950350790370050062) (lf 761931) (lf 761931)) (node (lf 16980549845) (lf 747687708834709540) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715631349897) (lf 13691805772) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441187618913452080) (lf 109962437656616) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 106994141370981130044981282) (lf 1071972720797663268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703804) (lf 1071946878650023972) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11342749829) (lf 711652306021744664) (lf 11342749829) (lf 11342749829)) (node (lf 13758980235) (lf 138551351017536) (lf 13758980235) (lf 13758980235)) (node (lf 128108608430249) (lf 14161526846) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195173) (lf 9002866895261339729980) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061028098481635332) (lf 3260771) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4228210703) (lf 1080950779503951900) (lf 4228210703) (lf 4228210703)) (node (lf 9003002017000365523092) (lf 9298276037806919712880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144046262788374758) (lf 91268860657676) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3422724115) (lf 92363473354780) (lf 3422724115) (lf 3422724115)) (node (lf 12685041835) (lf 1144050653250650140) (lf 12685041835) (lf 12685041835)) (node (lf 1728715) (lf 116009215361044) (lf 1728715) (lf 1728715)) (node (lf 2039929) (lf 11141382182) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025429) (lf 16643981379) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734143692805) (lf 9371810772940340330536) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315726437) (lf 1098994318696153126) (lf 7315726437) (lf 7315726437)) (node (lf 9408965512754617893054) (lf 828753594659766310) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 22542605918217) (lf 7084261376612771282968) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 116562057658446) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 1099008066416705644) (lf 7449976939) (lf 7449976939)) (node (lf 3162419) (lf 134156391448686) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 113259898847256) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040714383) (lf 139654889193596) (lf 16040714383) (lf 16040714383)) (node (lf 13429788193594314408036) (lf 828750301493657608) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 12685090995) (lf 13825064988) (lf 12685090995) (lf 12685090995)) (node (lf 1728663) (lf 1044957718224109576) (lf 1728663) (lf 1728663)) (node (lf 8255348851) (lf 6936741461720796839950) (lf 8255348851) (lf 8255348851))) (node (node (lf 117108257235091) (lf 13087522846) (lf 117108257235091) (lf 117108257235091)) (node (lf 16980123837) (lf 116558836432926) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 122606956314666) (lf 16980386013) (lf 16980386013)) (node (lf 8523849851) (lf 855787294031331388) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140077751713934) (lf 1080971125838446656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490512007) (lf 12886310976) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 950363986925699122) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 11945787440) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 8265042148516679974936) (lf 15772000427) (lf 15772000427)) (node (lf 16175079629) (lf 8265096213702441074752) (lf 16175079629) (lf 16175079629)) (node (lf 130307497500845) (lf 8560036922513145774088) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11610988677) (lf 3539321) (lf 11610988677) (lf 11610988677)) (node (lf 16443220117) (lf 927851479636181020) (lf 16443220117) (lf 16443220117)) (node (lf 8120901657) (lf 950362884863918092) (lf 8120901657) (lf 8120901657)) (node (lf 139104933028083) (lf 882793497827508244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671546515) (lf 1409091) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 9150503881753393463326) (lf 17114325151) (lf 17114325151)) (node (lf 193520556818524) (lf 1728672) (lf 193520556818524) (lf 193520556818524)) (node (lf 68727732084845) (lf 15839002732) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1351843) (lf 954876381639639118) (lf 1351843) (lf 1351843)) (node (lf 13490495625) (lf 1080980470345105492) (lf 13490495625) (lf 13490495625)) (node (lf 66528037642313) (lf 950367286131720252) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375389) (lf 15838576688) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 3288686631) (lf 9298239960631389061144) (lf 3288686631) (lf 3288686631)) (node (lf 102762974726248130400632900) (lf 9298167932724164952142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7449960527) (lf 6124958620587021942796) (lf 7449960527) (lf 7449960527))) (node (node (lf 9597722761) (lf 3539327) (lf 9597722761) (lf 9597722761)) (node (lf 12953526425) (lf 1008922871206674460) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 950357387439915022) (lf 679963) (lf 679963)) (node (lf 8121147507) (lf 1044925284241702948) (lf 8121147507) (lf 8121147507))) (node (node (lf 7969822186296669536392) (lf 14227767363) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115624304824) (lf 123156577386536) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 14966620196) (lf 1876163) (lf 1876163)) (node (lf 1139544861982818492) (lf 7010591500505180471332) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8412490009117514285188) (lf 864774695634042904) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551710789) (lf 116561655005256) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899561) (lf 1062972120760156228) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326245) (lf 129754989428796) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10268778631) (lf 3211625) (lf 10268778631) (lf 10268778631)) (node (lf 7449403407) (lf 11274616860) (lf 7449403407) (lf 7449403407)) (node (lf 680007) (lf 1004380791356112904) (lf 680007) (lf 680007)) (node (lf 1144045712696983758) (lf 9395634188) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403094675) (lf 1597468) (lf 10403094675) (lf 10403094675)) (node (lf 12013887643) (lf 7822176178857304195102) (lf 12013887643) (lf 12013887643)) (node (lf 1663131) (lf 116008409235476) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164280) (lf 97867272699952) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10478164980977407000588) (lf 16912449603) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 9371846801737359360040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 14161362986) (lf 7852630117) (lf 7852630117)) (node (lf 3252619) (lf 1098969576328527910) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128487) (lf 9150296712871999160344) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906611405) (lf 138552290541646) (lf 15906611405) (lf 15906611405)) (node (lf 109412288176133265261412394) (lf 15973638254) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3326259))))) (node (node (node (node (node (lf 90119) (lf 3195197) (lf 90119) (lf 90119)) (node (lf 26940786647049) (lf 7822176175558769311768) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 138552693194836) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 7231754255613330292744) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268778629) (lf 3359083) (lf 10268778629) (lf 10268778629)) (node (lf 7583703081) (lf 1080956277062172700) (lf 7583703081) (lf 7583703081)) (node (lf 974919) (lf 1004392885984198664) (lf 974919) (lf 974919)) (node (lf 62129722695729) (lf 130851279847436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15944596496403) (lf 116559171977244) (lf 15944596496403) (lf 15944596496403)) (node (lf 1126004373065121946) (lf 11544018974) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 6510321741) (lf 950363984912433172) (lf 6510321741) (lf 6510321741)) (node (lf 136905775456441) (lf 127554087092272) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10551960965571011592206) (lf 17047249022) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377247941) (lf 8855392010868080934952) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 122608163455024) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 103365233573926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 138548666662936) (lf 128105521160357) (lf 128105521160357)) (node (lf 16174932173) (lf 7600977398250670227520) (lf 16174932173) (lf 16174932173)) (node (lf 139104127639757) (lf 10738532360) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 12013838485) (lf 16912449564) (lf 12013838485) (lf 12013838485)) (node (lf 9076798002143725928598) (lf 1098994316682887176) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 9529851918) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 11274616867) (lf 14295408773) (lf 14295408773)) (node (lf 16980123837) (lf 139648580960286) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 116011094507580) (lf 794719) (lf 794719)) (node (lf 13946306041455445950570) (lf 1098981673909780540) (lf 13946306041455445950570) (lf 13946306041455445950570))) (node (node (lf 15100813471) (lf 1144021520621748288) (lf 15100813471) (lf 15100813471)) (node (lf 40136939708425) (lf 15033794656) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 14161428530) (lf 16040927463) (lf 16040927463)) (node (lf 3424531) (lf 855787287454646320) (lf 3424531) (lf 3424531)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 8855355973274968883224) (lf 130303739125925) (lf 130303739125925)) (node (lf 1974473) (lf 9298167925027583557696) (lf 1974473) (lf 1974473)) (node (lf 9298240007368015970476) (lf 9127198728) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43432789794827) (lf 3391869) (lf 43432789794827) (lf 43432789794827)) (node (lf 1098979476094877844) (lf 927853678659469340) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 15101272265) (lf 1071979316256817164) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028053) (lf 7010609506107596963860) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 31337759285257) (lf 12886237248) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356228145) (lf 9150666011339979096094) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 950360687451242532) (lf 843877) (lf 843877)) (node (lf 14020088513050675216444) (lf 6789149506826970382372) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1315073083908046852) (lf 1144030866671910996) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8560262138234951729288) (lf 109964048269376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 14161510460) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359007) (lf 127555295051826) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 3288653839) (lf 10603446300) (lf 3288653839) (lf 3288653839)) (node (lf 119311307415701) (lf 9298239993616737894484) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203907735787) (lf 747685508469276684) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1319055) (lf 878307490654584856) (lf 1319055) (lf 1319055)) (node (lf 106115288604825) (lf 1080987063388209180) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827037) (lf 1004407180038225934) (lf 1827037) (lf 1827037)) (node (lf 13798732086666477846630) (lf 91270202916902) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 1946378259) (lf 15033983072) (lf 1946378259) (lf 1946378259)) (node (lf 565315) (lf 7379562412976084877352) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 950362886608748582) (lf 1892515) (lf 1892515)) (node (lf 14093884496544365527102) (lf 8560172045895129923620) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 126455112851618) (lf 1008889885857382424) (lf 126455112851618) (lf 126455112851618)) (node (lf 12249052438445024641036) (lf 139651399532616) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9150666052579048063176) (lf 1062977070374420584) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260715) (lf 8781713136357328388164) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 918828892184739864) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879339946054) (lf 138553498501216) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9224444023324234301610) (lf 8781289765007005958152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11342651529) (lf 3260781) (lf 11342651529) (lf 11342651529)) (node (lf 1466419) (lf 112161729380380) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 116007603929096) (lf 1777875) (lf 1777875)) (node (lf 1657386792662138928) (lf 87970460073998) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46731190542357) (lf 138551552344092) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723839311901) (lf 1080958479173025822) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369941) (lf 1062972117538930708) (lf 8389369941) (lf 8389369941)) (node (lf 1121531563521933528) (lf 1310768) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86441664369572064459407374) (lf 918841539252813888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412634141899923931268) (lf 8855446054063609479208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 129756532932656) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 1098971775351783466) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3490121) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468516) (lf 7600923333064909127704) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695945) (lf 9298077853035035983936) (lf 1695945) (lf 1695945)) (node (lf 132507057823949) (lf 7231862342004387381256) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 3277175) (lf 1155085) (lf 1155085)) (node (lf 12685090965) (lf 927847081589604380) (lf 12685090965) (lf 12685090965)) (node (lf 8120901717) (lf 950340894631034892) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867109) (lf 107761669537806) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2080579607) (lf 954855490918711336) (lf 2080579607) (lf 2080579607)) (node (lf 4362592287) (lf 7822284265248361283614) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 127558315409512) (lf 1843423) (lf 1843423)) (node (lf 2072827) (lf 1098986071956291652) (lf 2072827) (lf 2072827))) (node (node (lf 123708011454617) (lf 1080973874818842696) (lf 123708011454617) (lf 123708011454617)) (node (lf 12101460469257547055112) (lf 17047060606) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040911015) (lf 1044951124375568440) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 1044939574134423600) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3473749) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 8265096191712208519192) (lf 130303739076749) (lf 130303739076749)) (node (lf 679955) (lf 8265096218100487585864) (lf 679955) (lf 679955)) (node (lf 69826572574827) (lf 103363220307976) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9961593097067773902854) (lf 3539325) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737953443865) (lf 1135019264605519900) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564270233) (lf 122606285078542) (lf 14564270233) (lf 14564270233)) (node (lf 16712114389) (lf 9003056024455457079316) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330573028832560988168) (lf 13423370312) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047702584) (lf 11544100904) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 1044951123033391140) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 828752495148138532) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11611218085) (lf 1135039060579942512) (lf 11611218085) (lf 11611218085)) (node (lf 99740291179273090748661770) (lf 123158187999296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404841) (lf 1071972722542493758) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490079) (lf 127555697705016) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666164743) (lf 3539297) (lf 22541666164743) (lf 22541666164743)) (node (lf 7449485327) (lf 927828389891653660) (lf 7449485327) (lf 7449485327)) (node (lf 8117540287063797563540) (lf 9298276029010826690656) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203773485263) (lf 6125057699778824273932) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1319049) (lf 1134996726496591896) (lf 1319049) (lf 1319049)) (node (lf 12819341491) (lf 1135039055815114780) (lf 12819341491) (lf 12819341491)) (node (lf 1810587) (lf 1098994317085540366) (lf 1810587) (lf 1810587)) (node (lf 17114783987) (lf 1044926383753330726) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302683) (lf 16107724912) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 8265006128515753967656) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1044957720237375526) (lf 1990851) (lf 1990851)) (node (lf 1148555360443547838) (lf 129753378816036) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1384489) (lf 1143997876691763224) (lf 1384489) (lf 1384489)) (node (lf 12249124504285601103884) (lf 136353133035596) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9150666052579047833768) (lf 15571083368) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244337) (lf 130857453863016) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 105563317338136) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644899552838074382) (lf 139654083887216) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930661) (lf 747685508200841224) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7379454317793297612932) (lf 3375473) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1378164161560985618) (lf 12885426204) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1777815) (lf 950362884595482632) (lf 1777815) (lf 1777815)) (node (lf 16175194345) (lf 8781388847497343172622) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182981044251920580612) (lf 10603487262) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1423205656265465884) (lf 109961766567966) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 8389369885) (lf 14966489108) (lf 8389369885) (lf 8389369885)) (node (lf 1121531562716496056) (lf 855785095008075832) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8191210140627843104918) (lf 954870336271843392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912860231) (lf 9150666016837537234984) (lf 6912860231) (lf 6912860231)) (node (lf 16443547845) (lf 1826864) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 127554758180906) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 9150449835259330035736) (lf 1400875) (lf 1400875)) (node (lf 15101173961) (lf 8855365002464456196160) (lf 15101173961) (lf 15101173961)) (node (lf 132507057627309) (lf 90169080578056) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887797112474035109892) (lf 3449251) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16443187349) (lf 1116998268757737500) (lf 16443187349) (lf 16443187349)) (node (lf 6510288921) (lf 116007872364556) (lf 6510288921) (lf 6510288921)) (node (lf 13724936103172250681444) (lf 738678309751390228) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268893331) (lf 1080971124227833896) (lf 10268893331) (lf 10268893331)) (node (lf 12953575583) (lf 8265042151815214858270) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 134154579869812) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 1099005863165591656) (lf 2056435) (lf 2056435))) (node (node (lf 319523) (lf 1008918479804039244) (lf 319523) (lf 319523)) (node (lf 128106595147973) (lf 1008918478260535372) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 14161477688) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 1071984262045827120) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674252) (lf 9298167903037351002136) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728659) (lf 8855392031758801862734) (lf 1728659) (lf 1728659)) (node (lf 7584211023) (lf 130851011411976) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3441023) (lf 13892706439) (lf 13892706439)) (node (lf 1405189058732695592) (lf 1080977167783411740) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1007709) (lf 1004393985898496014) (lf 1007709) (lf 1007709)) (node (lf 16443547861) (lf 90170691289124) (lf 16443547861) (lf 16443547861))) (node (node (lf 6789122479188201341064) (lf 13826023502) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691421857) (lf 112161460944936) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892581) (lf 1071979317867429924) (lf 1892581) (lf 1892581)) (node (lf 1139548161054572732) (lf 1098968476816900132) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15369314469) (lf 756688302966538264) (lf 15369314469) (lf 15369314469)) (node (lf 15772278987) (lf 139650862661696) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803301) (lf 14966833214) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227941) (lf 104466221613116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205152082650513412) (lf 3309923) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449436175) (lf 1116979577059786780) (lf 7449436175) (lf 7449436175)) (node (lf 729159) (lf 950336496316022792) (lf 729159) (lf 729159)) (node (lf 1080995317913796814) (lf 882782497342357516) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3422773267) (lf 286748) (lf 3422773267) (lf 3422773267)) (node (lf 12819259563) (lf 1144052852273938460) (lf 12819259563) (lf 12819259563)) (node (lf 2056403) (lf 122606285127700) (lf 2056403) (lf 2056403)) (node (lf 66528440393785) (lf 93469226172458) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 33537051025421) (lf 16644595832) (lf 33537051025421) (lf 33537051025421)) (node (lf 55531042086981) (lf 7527172394363048755240) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852597349) (lf 14161330214) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 846767993437683750) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241189) (lf 7379409281792660979736) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832738501) (lf 123159127523406) (lf 14832738501) (lf 14832738501)) (node (lf 7315742795) (lf 15839420524) (lf 7315742795) (lf 7315742795)) (lf 3227955)))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 116558433779736) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717199) (lf 7527172407557188288576) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429734148749317144652) (lf 846764700003172360) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 12416606373) (lf 14227767324) (lf 12416606373) (lf 12416606373)) (node (lf 1826967) (lf 1062965519663857672) (lf 1826967) (lf 1826967)) (node (lf 7852679219) (lf 828740400520232974) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408787) (lf 900827138461597726) (lf 14295408787) (lf 14295408787)) (node (lf 1548461) (lf 123155906297886) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 14966587440) (lf 14832804045) (lf 14832804045)) (node (lf 8389615731) (lf 882808891795603516) (lf 8389615731) (lf 8389615731))) (node (node (lf 10805829785) (lf 1116998271643877440) (lf 10805829785) (lf 10805829785)) (node (lf 13893165191) (lf 13423181896) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 950367285460631602) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 846777889042399280) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 10000343173) (lf 10000343173)) (node (lf 15771984011) (lf 8855337958876459368472) (lf 15771984011) (lf 15771984011)) (node (lf 1843405) (lf 8855392024062220468288) (lf 1843405) (lf 1843405)) (node (lf 139104127393965) (lf 91268592222216) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758734477) (lf 3187075) (lf 13758734477) (lf 13758734477)) (node (lf 16443023509) (lf 954873077803057180) (lf 16443023509) (lf 16443023509)) (node (lf 15101272277) (lf 950367282910494732) (lf 15101272277) (lf 15101272277)) (node (lf 16712114419) (lf 1044923084413141012) (lf 16712114419) (lf 16712114419))) (node (node (lf 10671546503) (lf 1597612) (lf 10671546503) (lf 10671546503)) (node (lf 139650863194270) (lf 8265096195010743402526) (lf 139650863194270) (lf 139650863194270)) (node (lf 193520556818520) (lf 1826976) (lf 193520556818520) (lf 193520556818520)) (node (lf 68727732084797) (lf 15973220462) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 1117009267364134996) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 1044951124644003900) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 1099009158747635760) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 10134560903) (lf 10134560903)) (node (lf 4228259883) (lf 9372026936926361485336) (lf 4228259883) (lf 4228259883)) (node (lf 102762089264516544363790356) (lf 9371954909019137376334) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438291535) (lf 639588116121894924) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805698701) (lf 10200834072) (lf 10805698701) (lf 10805698701)) (node (lf 16711688377) (lf 1080980466318344220) (lf 16711688377) (lf 16711688377)) (node (lf 1007691) (lf 1004400582968360974) (lf 1007691) (lf 1007691)) (node (lf 8523817079) (lf 1071946882005975076) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822190145161576584) (lf 14228676692) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 869299194305118368) (lf 131952670539816) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876131) (lf 1004396186532397094) (lf 1876131) (lf 1876131)) (node (lf 2089087) (lf 8560118002699601379364) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 900803493189877784) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 123158724870216) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108474212521) (lf 1071972722945146948) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162407) (lf 130854501072956) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11342520455) (lf 3228009) (lf 11342520455) (lf 11342520455)) (node (lf 7449600015) (lf 900812289282998300) (lf 7449600015) (lf 7449600015)) (node (lf 974931) (lf 950340894362599432) (lf 974931) (lf 974931)) (node (lf 1974385) (lf 103363488743436) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 107215269134364) (lf 12013707411) (lf 12013707411)) (node (lf 16845791403) (lf 8264898036627138740254) (lf 16845791403) (lf 16845791403)) (node (lf 2056347) (lf 122605479002132) (lf 2056347) (lf 2056347)) (node (lf 13872496543863466033208) (lf 101165807632432) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478164998020038606868) (lf 16913031292) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681115943859833552900) (lf 7822338313941447966760) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 14966669354) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 11140464678) (lf 3260675) (lf 3260675))) (node (node (lf 31338833174537) (lf 9297870665461944008728) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906480269) (lf 139651802185806) (lf 15906480269) (lf 15906480269)) (node (lf 16040960235) (lf 15973736558) (lf 16040960235) (lf 16040960235)) (lf 3178809))))) (node (node (node (node (node (lf 155655) (lf 3244349) (lf 155655) (lf 155655)) (node (lf 57727649128485) (lf 8264898033328603856920) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556295) (lf 139652204838996) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 76974940848136) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520453) (lf 3178861) (lf 11342520453) (lf 11342520453)) (node (lf 7583834161) (lf 1116985074618007580) (lf 7583834161) (lf 7583834161)) (node (lf 581655) (lf 950350789967396872) (lf 581655) (lf 581655)) (node (lf 1657386792662171752) (lf 666610813397794830) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 46730922074131) (lf 116561319460892) (lf 46730922074131) (lf 46730922074131)) (node (lf 1126003272882405530) (lf 864785697058848798) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 8389402717) (lf 950367283447365652) (lf 8389402717) (lf 8389402717)) (node (lf 136905641238713) (lf 129753110380592) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613777399830) (lf 900825489529700416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747289221) (lf 9150539916047970631720) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 122608297689136) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 9003083055948826001446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3408201) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 139648178307096) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695949) (lf 7822338327135587500096) (lf 1695949) (lf 1695949)) (node (lf 139104127639725) (lf 6125057697579801018376) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 3309941) (lf 13624270987) (lf 13624270987)) (node (lf 16443138213) (lf 17046683676) (lf 16443138213) (lf 16443138213)) (node (lf 1777753) (lf 14161084424) (lf 1777753) (lf 1777753)) (node (lf 68727597867123) (lf 103363622961166) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 954846693886673028) (lf 11274838056) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139101174472877) (lf 7379562407478526738462) (lf 139101174472877) (lf 139101174472877)) (node (lf 778319) (lf 122608164274236) (lf 778319) (lf 778319)) (node (lf 17114833147) (lf 12617777212) (lf 17114833147) (lf 17114833147))) (node (node (lf 123708011454623) (lf 918844288233209928) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259986953) (lf 16107536496) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 950362887816708152) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 1071960072789655600) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884139) (lf 8855364980474223640600) (lf 130304812884139) (lf 130304812884139)) (node (lf 1974497) (lf 9372026958916594040896) (lf 1974497) (lf 1974497)) (node (lf 9298226494919463764140) (lf 7010591485112017682440) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080497671) (lf 3416479) (lf 2080497671) (lf 2080497671)) (node (lf 1098981675118133396) (lf 954875276826345500) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 16711950553) (lf 1098994316951322636) (lf 16711950553) (lf 16711950553)) (node (lf 16980582645) (lf 103364025614356) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428896601853558792) (lf 12885450816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222010417) (lf 9298239963929923944478) (lf 35738222010417) (lf 35738222010417)) (node (lf 876645) (lf 950362886474530852) (lf 876645) (lf 876645)) (node (lf 14020088513050138345532) (lf 8560036937906308562980) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1315106069458231330) (lf 1080987068958376032) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1663051) (lf 112163071557696) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 14966816828) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408159) (lf 7010609525898806263864) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 7449485351) (lf 864777994168942620) (lf 7449485351) (lf 7449485351)) (node (lf 121510330671253) (lf 9372026969911710318676) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192090831) (lf 87970325856268) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10805682313) (lf 900827138058944536) (lf 10805682313) (lf 10805682313)) (node (lf 136902151184537) (lf 1135030259721961500) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810643) (lf 950367283044712462) (lf 1810643) (lf 1810643)) (node (lf 16712130803) (lf 801732003874881574) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378251) (lf 16107044899) (lf 1946378251) (lf 1946378251)) (node (lf 614467) (lf 7527136365566029725736) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 950363986120392742) (lf 1990891) (lf 1990891)) (node (lf 14093884494345342271550) (lf 8781532974780047196196) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1035920284480454790) (lf 1080947480969052184) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124496039062568972) (lf 116561923440716) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150666052579048063144) (lf 1071984268823871592) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359023) (lf 129755526299716) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 954857689203769368) (lf 31339370061833) (lf 31339370061833)) (node (lf 12322848423038629232654) (lf 139653010145376) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1941613) (lf 78074452492296) (lf 1941613) (lf 1941613))) (node (node (lf 13490135177) (lf 3309933) (lf 13490135177) (lf 13490135177)) (node (lf 168228701880338) (lf 116559775957020) (lf 168228701880338) (lf 168228701880338)) (node (lf 1827033) (lf 122604673695752) (lf 1827033) (lf 1827033)) (node (lf 1657386792527921200) (lf 846764700405825550) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 46730922074117) (lf 139648916504604) (lf 46730922074117) (lf 46730922074117)) (node (lf 173727132655644) (lf 1116987276192055326) (lf 173727132655644) (lf 173727132655644)) (node (lf 6241820701) (lf 1071972719723921428) (lf 6241820701) (lf 6241820701)) (node (lf 1121531563521933496) (lf 846774597218435122) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014166282391) (lf 927847087293972544) (lf 105014166282391) (lf 105014166282391)) (node (lf 8412670170696942895236) (lf 9150593959243499175976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 130856849883184) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 11408900138) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3539273) (lf 1409392645) (lf 1409392645)) (node (lf 1044928033423917192) (lf 7822284261949826400280) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16175079631) (lf 9371864829330008408128) (lf 16175079631) (lf 16175079631)) (node (lf 132507057823917) (lf 8560027915313891016712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1206980094170578948) (lf 3375481) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16443220153) (lf 954868679756480540) (lf 16443220153) (lf 16443220153)) (node (lf 5973385241) (lf 122606285062156) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867093) (lf 8781695092272004923406) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677910023) (lf 1008898686447255592) (lf 1677910023) (lf 1677910023)) (node (lf 8523358271) (lf 8265006123018195828766) (lf 8523358271) (lf 8523358271)) (node (lf 1827023) (lf 129756533358700) (lf 1827023) (lf 1827023)) (node (lf 17114816755) (lf 13154648132) (lf 17114816755) (lf 17114816755))) (node (node (lf 15101075617) (lf 1135017070347386952) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527523827993837576) (lf 1080973873275338824) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577781927) (lf 1062965522885083192) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 12751192112) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 846771849111306380) (lf 9150539907251877609496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1745107) (lf 9298113888429124780108) (lf 1745107) (lf 1745107)) (node (lf 7584211047) (lf 104462731952136) (lf 7584211047) (lf 7584211047))) (node (node (lf 10671480971) (lf 3359103) (lf 10671480971) (lf 10671480971)) (node (lf 66524816023593) (lf 1144026463994478620) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711884953) (lf 950349690858405902) (lf 16711884953) (lf 16711884953)) (node (lf 139104664461525) (lf 127553281785876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330573028832560971784) (lf 13690830883) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047702576) (lf 1116987276863143976) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942187) (lf 1044957720103157796) (lf 942187) (lf 942187)) (node (lf 139104664527037) (lf 855774093315014692) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 95119098552453) (lf 1144046259834699888) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893214411) (lf 131954281152576) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 1071979319612260414) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522847) (lf 129754720993336) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134925950981) (lf 3162467) (lf 40134925950981) (lf 40134925950981)) (node (lf 2886000655) (lf 954849988058529820) (lf 2886000655) (lf 2886000655)) (node (lf 9003002018649834406036) (lf 9372063005305799114848) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773452495) (lf 7231862344203410636812) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87970460827784) (lf 1135014318682636312) (lf 87970460827784) (lf 87970460827784)) (node (lf 12819341483) (lf 1144046255204073500) (lf 12819341483) (lf 12819341483)) (node (lf 2056415) (lf 14161133582) (lf 2056415) (lf 2056415)) (node (lf 17114783975) (lf 1062940782262845478) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269907) (lf 16643981347) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 8855301938875533361192) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1062965521677123622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148555359906676926) (lf 130852890460196) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 26940786663461) (lf 774706007527112728) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980293) (lf 138552156323916) (lf 13758980293) (lf 13758980293)) (node (lf 9150666052578913616040) (lf 1071986467847127148) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260721) (lf 134155988795496) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 109961363914776) (lf 101716168335525) (lf 101716168335525)) (node (lf 16040714443) (lf 138555109113976) (lf 16040714443) (lf 16040714443)) (node (lf 62129722662989) (lf 765699906710355976) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 1466515) (lf 13422362652) (lf 1466515) (lf 1466515)) (node (lf 1728711) (lf 950367282642059272) (lf 1728711) (lf 1728711)) (node (lf 16175177961) (lf 90169483231246) (lf 16175177961) (lf 16175177961))) (node (node (lf 10182981046450943836164) (lf 10940039198) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581245) (lf 112160789856286) (lf 1581245) (lf 1581245)) (node (lf 15101305045) (lf 122606553661476) (lf 15101305045) (lf 15101305045)) (node (lf 1121530463204868280) (lf 1044936279357980728) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8191210140627843104910) (lf 1008913531800387648) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302181895) (lf 9298239969427482083368) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 950360688390766642) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 9003083058147849257002) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3440973) (lf 4630683653) (lf 4630683653)) (node (lf 1342130965958639626) (lf 9371810764144247308312) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 16174915785) (lf 9298086860234290741312) (lf 16174915785) (lf 16174915785)) (node (lf 139104127590605) (lf 747672308155727880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1207006483456303108) (lf 3473785) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 12684927125) (lf 1144019866924613660) (lf 12684927125) (lf 12684927125)) (node (lf 8120901705) (lf 122604942131212) (lf 8120901705) (lf 8120901705)) (node (lf 13724918087124272316500) (lf 747685509006147604) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10671562903) (lf 1134999473396146216) (lf 10671562903) (lf 10671562903)) (node (lf 17114341567) (lf 9298059819944828796958) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348696) (lf 134155385176180) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056427) (lf 15570567272) (lf 2056427) (lf 2056427))) (node (node (lf 352291) (lf 1135019269370642508) (lf 352291) (lf 352291)) (node (lf 14564270277) (lf 1117004869317623884) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755017) (lf 14966784056) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473689) (lf 1099005860212703280) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1543626759) (lf 3539287) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 9371954879332323426328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 9298113889528636407886) (lf 1744981) (lf 1744981)) (node (lf 69826438324303) (lf 134149546344456) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13892837519) (lf 3473791) (lf 13892837519) (lf 13892837519)) (node (lf 1405189058262794264) (lf 1135020364117164060) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 761883) (lf 1004396184921784334) (lf 761883) (lf 761883)) (node (lf 9298276040563618513108) (lf 846766900637040676) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7969714099905612644488) (lf 14227767331) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691389089) (lf 113260972589096) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925349) (lf 1098994318561935396) (lf 1925349) (lf 1925349)) (node (lf 1139548160517701820) (lf 11006246948) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11611185285) (lf 94568200765464) (lf 11611185285) (lf 11611185285)) (node (lf 8634004080183119200394) (lf 112163608428616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 1044951125180874820) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260709) (lf 107764756545596) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152083657170950) (lf 3342691) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 4228177935) (lf 1134993975837704220) (lf 4228177935) (lf 4228177935)) (node (lf 974937) (lf 1004379691844468744) (lf 974937) (lf 974937)) (node (lf 1144046262788374734) (lf 1044912086343614476) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 82814444134824463330082835) (lf 1335324) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819194011) (lf 92369580261406) (lf 12819194011) (lf 12819194011)) (node (lf 1728667) (lf 950349691261059092) (lf 1728667) (lf 1728667)) (node (lf 66528306077753) (lf 1044928582776586282) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537050976269) (lf 16912449571) (lf 33537050976269) (lf 33537050976269)) (node (lf 46734412128261) (lf 7600959370658021179432) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258181) (lf 14966636582) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 1044926379994775590) (lf 3187075) (lf 3187075))) (node (node (lf 31339370061863) (lf 8264852997332330070040) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906480325) (lf 131955220676686) (lf 15906480325) (lf 15906480325)) (node (lf 7315742763) (lf 15839518828) (lf 7315742763) (lf 7315742763)) (lf 3277107)))) (node (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 128105521160359) (lf 123155503644696) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 7600959383852160712768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788191944845590604) (lf 1044923083607834632) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1812062219) (lf 3506545) (lf 1812062219) (lf 1812062219)) (node (lf 12416606357) (lf 15033171996) (lf 12416606357) (lf 12416606357)) (node (lf 2023623) (lf 1062972116733624328) (lf 2023623) (lf 2023623)) (node (lf 7986896947) (lf 846754799298150414) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268876933) (lf 918841536971112478) (lf 10268876933) (lf 10268876933)) (node (lf 2072765) (lf 131951999451166) (lf 2072765) (lf 2072765)) (node (lf 16980353237) (lf 122607493185586) (lf 16980353237) (lf 16980353237)) (node (lf 8389615723) (lf 1044938478381236284) (lf 8389615723) (lf 8389615723))) (node (node (lf 106113677910169) (lf 1135012670153392192) (lf 106113677910169) (lf 106113677910169)) (node (lf 15503777927) (lf 13691617356) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 1044951123972915250) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 855785088431358000) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3440975) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 9298059816646293913624) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1974477) (lf 9298113881832055013440) (lf 1974477) (lf 1974477)) (node (lf 9298240007368016167116) (lf 828737101985349640) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891447050372) (lf 3195259) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846777896962130068) (lf 1008916274136809500) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 14564368585) (lf 1044951121422778380) (lf 14564368585) (lf 14564368585)) (node (lf 139104664576213) (lf 1098966279941685268) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 711652314142883974) (lf 123158389948512) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1581121) (lf 8855392005370522796062) (lf 1581121) (lf 1581121)) (node (lf 15101304993) (lf 950350791846445092) (lf 15101304993) (lf 15101304993)) (node (lf 68727329366077) (lf 16375873652) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1400995) (lf 1080980471888609364) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 1144030865128407124) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 1062965523153518652) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440925) (lf 15972810800) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 3288686607) (lf 9298275989428408090648) (lf 3288686607) (lf 3288686607)) (node (lf 102762974726248130400632852) (lf 8855446078252865290324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523735143) (lf 8781289767206029213708) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171597) (lf 10939990040) (lf 1171597) (lf 1171597)) (node (lf 12416524441) (lf 1117009263874179100) (lf 12416524441) (lf 12416524441)) (node (lf 614427) (lf 950360685974847502) (lf 614427) (lf 614427)) (node (lf 8121147495) (lf 1098968479770247204) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822190145161560200) (lf 15033172003) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115624304800) (lf 136350717116456) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925351) (lf 122606686961702) (lf 1925351) (lf 1925351)) (node (lf 69827243729007) (lf 101166076067876) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10847144904496058220550) (lf 918817891967795224) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551710733) (lf 131954818023496) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803273) (lf 1098994320709419076) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227943) (lf 134153036005436) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13490004103) (lf 3260777) (lf 13490004103) (lf 13490004103)) (node (lf 11142328850567661961254) (lf 918826688060915740) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 679959) (lf 116009215262728) (lf 679959) (lf 679959)) (node (lf 62129856946281) (lf 104463000387596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 109964249595932) (lf 12013723795) (lf 12013723795)) (node (lf 855787295240175770) (lf 8855193846986918133790) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 9224371956932425629850) (lf 950357387842568212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 113643491687329514818043960) (lf 103364830920752) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10478164998020038606860) (lf 17046683683) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111747322053) (lf 8855355982071061905448) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 116010422517808) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 6936804525309719674918) (lf 3285391) (lf 3285391))) (node (node (lf 57728185999399) (lf 9371657641756916432920) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306960629957) (lf 123159530176596) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846266603) (lf 16376291444) (lf 16846266603) (lf 16846266603)) (lf 3211577))))))
set_option maxRecDepth 524288 in
private def p34443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc869516b8e4e1db28b4c6d30a3e1d528b3c10d0295459619282db06c5458e25985090a7145863b190f50a71457e299833b1fed4576091846ea2b712dc8acc5bb0e01455e294833321c914de2588536a2770c6c89d5155890e05228a9c533066a3fda8a8c51f08dd453e28490e8a22b203c40b88d110d61f144349115030d453619885290ca60a1c1a7880f11a21f14467818709121d9a845c44f2115452e874812d10da061c3e7c81b0f9d452627e8754a28f142425a90e9029645164329143916a1ed28a0c6eb0dce15ba866c8d1219942ce8598186a27f0c7c3aa513d8a3644ee3968754a273203c40b88d110d61f14434818709ae14e2857d0af119d44de35a8807114722ac451511d8a52142488e51358a620ce40ca84fd0ed9441e88387c4a267106c33a51318e621cbc2b750fb88a61cbc35147af889e1eba3e6c7cd21f60d3a7d3c2751f4d44be298873306761dca896c44f0a3a11ba235c44f08dd0dfe1bf846aa257141c894c52510c214ea893cf15068e3c02892c0ad01dd448e1438352a243113c235511f90d621a2847c5210bfa1a44847511d896a43fc29c47b38f7a1eca853c163025a429c0c3511ba002052a88cc13d0736129288bc51b0ea942fe2ea90bea0eb16942c39074a22b11e429c45c790f6171a889c6bd0d9615ba888c28706a1443e08690c38896430a886c30d1e4d442e33286690add44262678158a20b14a4882510791a22182866c5292199441629c886111a243363e288cf2199438e29490e2a20721ac427845ea19f1454867416b82d6033c0c950d3895e112c86951019cde43fe1a690fd90d243ee4358816a1f3040c15f50f78996177c38a50f590c243ce46888cea1e31cb4877c5210c621d5a876c30d215543ae4308e6ea19f0cc486750e9896a14e2873c763119e2344407834ca1cb194c3b250e38a0e42ac86a88c508ee231c4318538a18b14b486250e1850e0d3a86fc8c7118943764318e6ea1b70ecc413c849118e209a425c8b51095436628790d7889612a422f90171cdd4356294871b21561d8c46288c711a5434e22f814b21a3212446387b2a19f14a438d90ab118a231c3e388d3219b061c2448762a1971ccc37490c98a620cdc3b650c79092231c3e350c5898e42e2861c45f109622d43df817ca18316943b5500ba016231285fc6e90a6217242b787310cca1daa85ec6a50e8942ee43587cc8f7b231c3de50b98a36150a85bc4a30e2142d6434886b117142ce1a690b18f8a42be468880ea15b14c4374876ca1571c6c3a250a9850e3c32853c17d0f8a23443dd50a5826e3fda851c6e921431b3484fc4c10e21072601c81c8a13b14741bf846ca1370b4425d814ca133028c32445b18b6216bc25250978c1219ca38bc1bd0b621c5a84ac7f30fa1424e2c385e6a12316242f3508f8b0e190a448c8910fa541c62d59070a0cf1d3c2c786468fab419c3ea50418b5a182482081ea9013224c404508d8b4a19ca845c51708dd422626585e30e25421e052823ea10b0d941f0837c9047217c411505d8cfe4172841c39b004942061b2845906f541fe0d98583038d41f604c80aea0f7116408a50798cfa18fa83bc67d0bcd41d634885e88e2f019c0f4470f8e1e124c38b487d915621f2839c17102de0092838c06303d51e5e46087968eeb1dd4005506f80c608fc2af81eaa0db05bc181506b836a0a42834c5930c81419e455880688031a0c2e1439186d210041c8506586ca160422c837ca0c71eac4558798a0c312fc23743ff87fe0fcc27f505f8f4e1fce45e87f28f7305343c4c7890f71229e35c81170f06229a82ec5f30b3a416e30d875b8aa6221c45e886e8ea71d4c275875aa0b30da41c8505780ce129282ac5a50bd1414e2d285e6914b20843bbc89311490a4e079869d037220743bb87f30525414603181e6a09f1e5c448c8c10fd51e163c288908fbb22f43ee47df910e18723bdc77b0fbd21de2a9878510ed413631f904b8bfe180427f5049801a003c0f3855f047d411e301823e8fef03cc147477f8efe1fda822c369009a16641c6504386d201342cc838e8f5f130423847838f061eba3f0c8bd0fc1410600a823ea07f223c3cec85f0f3940f63cc881f9156207a81dc1bb009a16640ed5039911640de45587d4a06b15fc01a81ca8c93182411f46458c8a155c324503391a21f12818c2cf05a22802817c2d314292d3e5a785bf176140b65cb8b950d5e2e12815c0a909fd40a635085890dad409e2d685fd0cf5409636e870110570d4445988b5102517be44e882a8bdb17bc2aa85ec9c5f07ec0f78e2e9e8314b42638542877b06d40d981b71e810ed61de83b50949408e3048674a0430c1c80fc7370e6a15ba7ffcfff033640760b580248c0b181c30284fea03713340ad5019899a057280bc863202b231c424501382d602aa808c50f08ba403e0bd884b116a1efa806c7bd2017231c431484387920f923c3c7871085402616f90078246056a241c48909061d8a802c7330edd400e39687588cf338dc71f81ff1c8119de33c855f0ced40063e288d10f610c063b1815f8f9a21ac46c415582be12540aa42ff860213f417f4fff827605a40cd4ffd8b1217927fdc6250c6e15ba7fcc6270c7215ba7fbc16d03293fd616f815a9cdf149425485030a7138b60d981c89c0b38b4018802b1c0938b673780291c59) (ReplayFast.packedGroup 6 0x21a637482e30e221c5435e90be904f209c1d547b58a4a43a4434886510d622d445c87b523c5453e292914e8dff45f437f51f7819e034c012518b897614548c551e389760b4c03885c123c547d609b915e8a73149429c51f386660c028f8c2eb1e3147be295812d030d2846508810d177547b6325868ca3d716f43e251e9820605621a5d0af0695479e2e087008e57203c1a747298e561ca42b74829916a20a28f2d145028d478631591e0903712e40a647c390361f0a8f1d1d302994786310856ea3bf04dc0ce808f02ad477638088af119f234429488cf0ec546fe29690b8a20b0b3c1a647f591561fd2872d0b50e01429629490e49763441423c847706012ebe36382e30e1d284e26191be88bb112c22e41e983d2146c0a791df169a2e6c85291dd03d2146c8f08a13098a17b45d78bb1178616fc8f14bafa3be07a428d8b9b214a478450984c5175d284e2968b4d0a8603b422185ed175e284c5d88bc300e216fc7204baf8bda2d348ee908f175e17048f1c2eb1f4147861418b4ca3bf111c0f451dd859e0b3450950b18a5642c23e2c52b06a2203c40988d1116a1f14459818723a71224380515d8f7a2042852c1e9099214b428d91d2a11f16f47dc50018b7a17045d74b0d87260ec244cc8b3116a22620f4c1e917490e6626090a483d30e6458681e9095212d4507851f029d07a60f48b9b073245740b18b0d169a1b1c3968bad215a0cac84784cb0a562e745058071059a04b4800814ca11f1cb437485310ed61c3418f814f211e1d4a8aec331238a282a1ccc3991749430e28790c287332c341cc84a90d8e133c8ae8ba287332c340f48b9b07322d328edc6c70e2147661b88faa8733133c363872d063e0b8c8ae8ba307322eb47c0c6e90e210e66284852b127224f47c08ba70a72219445a882910d221ac44f886111a2233c3e2828902c60cc40c381890252121c24480c10ece192c3288ba10a5e0e6424f841f09d21d64307868f0b7e10b45ce4399927224f47c08ba70e2616d4297868f0c1e1d642738521094a2e7c1cc8b9d238f0dc41d54b0d961a2e923c0c00b10be1e02586cb0d175147162848163229714ac8a551bf8da64572324c1bf0c91440e2c3856e961f04b40a5446f889e147c2374b0d83d22e6c5a68b09859e0cb48e34b07820605f24f7c44b0206117a0f4c1e90a36053c4f748b78e0219448e288b693df07a48df8b0f0a3647544f784bb160e2d34167872d088e2c342de831f0eaa1a943698703161222e4225850f021a440a427c86b109d475e2f68f36a3ab14b426491d38356150a8dfc51b029e46fa41dc8d1107546fe5cd8b4d237e0b3c5d451d1865e2eb28dfcb4d1736461417591bea39f14a436e91cea08f06fc823513f8a36053e39686c7227d051e0a78479028d461628d852d034246128e7c6530d1a1d9c879889483d30c7c0f451cd89c213540be51cb8296450c40950a5889e42921bfc44f06fd4276227909ca39321b440c8352a38f0a0c8dc51c58d1a226e44e889aa16f125485b51c38a4218c43a851c18dd617243865061894a1c342ef83a083d307a48308b04a37314948dc506197361cb419d816d06060c14830872d215a2ea2830d0610e5a0cec85682eb169a0b3c8dfc2831f4541860e0853102da0cec09b819b014a08fc30490049f3f113c28f86d320c107a65d681e917363e7c58251bb90d221ac40b9150a36b3cac1a18f26a2a30a0c19783509f031d4c7c08710a14b1b148a84f9fa36a2e942998b4d17523e7c16690a514153e7e5a68f9f0a52282c141832f23753e7e5a68283065e0b8c7cf51b5a36a2e928b3c4af22cd46d60b68b4d236a0b2c1668ba9127224f450584cf1eb54576227851f22b93d6e09b8533033a064c0ae8159019e3d6a8ddd0fd229d46d6284832b0a522d341418351102e21ac434853a8cf33ddc10a86789f0318ac31091409eb704648bd47e990361fa20f4c1e917592c2e141835283d32d345cd91bb03d20cbc2948b0b22c621a443588171c8f0b3c8da41e98e5a05b418181c1065e2d3436e85290de646f41758ba5059e12cc8b1886910d6205c45c83510e02084c0fd82071c8e3e047ad805f03d200fc2aa81daa37b14cc852c19d214946ee1958529169a0b3c1418351102e21ac4349163174946e687e9162a36f0b3c40791b585060d428d9c5210eb146c611a8306a00340040c351af821a05f28d6c12d23570cb4859c52b216546a6227915ca34f1b7438d832f21cd465637e88c5a32a23128d2d0df10210c062948300a34712ec28a844b021a1abc22f91a1a2fa1bf2873c52921cd467e3528754a317112c086918aa33b049408e8024a33716ec1d851998a3e1d628cbc11f0049458629285070e364582424c50d1091465646388b090931c6c36e844b095a1abc42451938a1e043409690d286030c040c35191898605628b5c53122d5463e27584ed06054636225918b8d5e117a858c18721620d428c4c52d2309461e2dd86191e6146162648542a30742bc1a75181865a0d328bfc08f2031212622f8849109e231c43588b111a6232c37c87610cfe1d028bed015116145ee042807b0049435636e90d4a2f3112c1b8845aa2ef22c437e5175a1e622ba429c8d110a6122a8b9c6ed0dde15ba8b8c803062543f687e835088df130c2374819903620628b7c8d710832274420516d821a)) (q (ReplayFast.packedGroup 6 0x4b762ed856ea5b7133c174815aa4830e4c92052d98b324162814c2bf20520b2296bc4a302b94b564208866a5a704dc0ae52d1890e103a967c1d300494b36195864b0ee54b2e2fe8642a08312f482052c98f7a05ea963c5191e814b16369837ea587169433a50db86e2142c86d845ca583468422f52bf808e0e3295ec40d22de1d8295dc4a303294ae62f082e10e1d4ade41483aca2ab0ecc1d8845922a94ad61f484dd0e814ace27c8402a563178c2ed838ca55f1cb43a852ad8e364a6e36e929aa5570cec95352a98d9a0b8438852a78e661db2952c76d0ed60cac325818b08224a8e42087caa5431cb427f49ef8d4a27ba94fc71b0ec14a7624486fca53719443b052998a261ef441a817b07cb137c1f25297881a4a5626e8760a52713843b152918be615cc2e2861d251f217c43d528d8e364a2e36e8760a5130bf427f52878ac21b5a942c0a50c914a0e22c86f8a5031b743b146058cc61d9a20ec605083a0f5a93fc3e10d1549f61b89262a4f71b748b052798726103a93bc5c310aa21ea93ac041071549ce2c78640a4e30f4427f526f814202fa936d0bb0315403e28a810d201e462a935c1eb045d49a619991c4a4cf04b40b18184a4cb05b40cd52638a061abc80bce6f202e116a930c5090a72058c92fc86120660612876c51d21d949761b8845d07c6496e41c884ca4b3117480a925790c614e2413c50b06e2209c22e52558caa494e20686870f0f1e1c44f525182760092927c6dd249b1c6c3b1524b82da064a924d1cd0e89491e26585e322c7458c1e2524591921d12921c06b0291490632a8412a2ef12bc357850d08be434c80a848922ed22467168891051548fe1e4840ea47b15e4716523b8a061abc91cc539202e117a91bc13b020148d62d681eaa467181433a52318da64482917c473208a0b22916c7270edd48ae3c08856a453425414a5227a3de489685d88d92447194c3b3448b8dea122a910c58b0719487e33f840ca3a7450c42e84bb23a6459a90ec4bb021a462c8688148917b038404388bca42b485437c521b8c321a1a909c5bb0765484642e921124260dbc3528472a4331dd43d35217a16a14f290ac4850755484e2dd8702a42320a442e85bb07561214380520f8e4e1daa8fcc3c90819458e24f8712a28f20ec206511989821c3c890846b0bb6446289cd12108d604941c6511980960e3288ac6530ec1443e83780b0a1db130408190d78d9a11aa867c0990eea1ff21f8c3f109fd429e328840ca11f162c1c4508583aa074c82c485b90b6154a837c7790f3141263ec879d016d410628b8542a06b45148a7502f8a3a1304817403d807a0104236406180c21292817c6cd22410e161c29120a02319543455009820611c2419c61907c6103441d88329fff130c8fc4869899e21a2717c525228d23462929138918f14ac85348c18a1e443a45fc525222922f62998ffe916b112c80848b38512423a456c50321ad22ae18690ce839316140e448a98a2a43b244ec52522c5224e2999118911306fc83748858afa4212441c1bf208121d6167902e90e707e471747f783721fda438c1bf209121be0d9903490d7130c80441898a56062229ec5250a790a460dc8290852b06e414a428f83720a3a11bc1b7046d0de61b2837886f70d941bd437d86ca0df20e3c1b3038d072e0d981ca881f149c207445f8896117a22dc44b08b514ee292853a8ec714a43b1418d8a5606320c2c52b0309062e295818a8ecb14a43b247618a521d823b4c5290ed1105629384148827149c209440d8a4e1032208c527082107160d981c489c721ac271482d90d620b23bcc8ab0ef11eae45587aa8f1f22ac3c7480191562002392c8c10e4921564608854900b230440247a991821ea23e9c8c10fa5217e46088889073227441c47a3916a1e8a07bc8b501ed217645a88b28f4b231c3d2477d918e1df241ac8c7106917ee46885fa9063234441847e791a21f9a406c80d1105209640688248f23217c3c8485b9126216a3d6c8930f59216645e8858879b22f41e64775917a1dd23d0c8bd0f411c9645f87248dcb22a4372485b915a1b922fdc8850bf5154e439855290b321bc2a9485790ea154a42ac8710aa5138e42e84e29063216427147a590b6138a245c85709151e8e42a848a879b20c41e640f78f4a03da3bec7a301ed002e3be800a8ef31de4005520d8b3e077e0da81de8a6f149429b41878a56061a905c4b50a710dfe25f851d06fd1d9e2948766a18314c486051df899a477a85cc5312171419601b9064a0e306f48385087837e421a828c1bd20a142660df9098a41316b481150058a6240121c4c36907110e3e1b4838e8d47114c351410188aa04020edc1bb03b507ae0de81ea8a8714b42a141e7837a079a0f2c1bd03c9078e0de81e288e7113c239446d889e11b2238c44f08e10f5e1b683d687170da41c5438d86d20e321d0c36b074108fe0df823e883f14bc20f47738a621dca3b5c5310ed51dbe298876e833314cc0cc41938a66064a7fbc5331fed06562998194832f14cc0cb476d8a621db23b8c5310ee1481e39390aca1f71bb487d5205826a055a901c4cb0bbe1c4a397c7310e5e19a485f91130e1d066e299819aa4031ee443651ff8bbe1c328fed1750df9430637790c0a3f718848b951f982b2057408d917a82d714cc0b5517d88b23642874c58d0bd1) (q (ReplayFast.packedGroup 6 0x11d42438539220e061a9f1c65127c21d8423b84850a724b5420653e191ae2364420911f081a11d429c5159898602140908156a0d7176c3894f9b8d3a41aa7acc0410b160efc1c64f398c06164c12286428dff3ce478486851e6502fe1218045017d05c6393831b02e21d5c3a9835b0542463a0b8c6ff02e2147c19f8f59265205c49fe93e10a36140418d916b0db2481c319835b05960b649f789649eb30c6c1af46ff86360b6c1ad41718e4e0c6c3aa817127fa4f8437f896c82e34ff49f0856906361c9c319940102e11bfe18d920727fa4f848b587270eaa1bfc377876f0cfa4fcc9f693e312ea0d6c33e85690db20b2c150835f0cea06bc216896522b23d647e28f9b040e24aa9e3c4b3278e14f2a01c89b10cd5006150835aa78f4f1c43353ff874617929fec1bf0636070417f53f98b2216543a953f5958216f453e4e37950a16ec53e4e299c52081c0fd82131c4d38a6714820d03ea38da9f0c31b27f245ac37686ef27fa1b443a98ff927e938a69f08e28a7fb0c6c3939168a003387c77681f31db52d3e5a69001169e2f0a9fdc459170d4fe618d916b0e4e1dbc8b985fd0c124ef43ab53f7801a005c09353f5867e0d7c1ad82db26511bfe146831b0e4e1bfc9f8d18f0ead1bfe393876f0bfa0c6c14686ff02e14fae2c981da8dff0c6c8b586ef0dda1b64393920727e21d5c3aa863d0c661a9436993ed27d606fc7fc835b05960b6c494896d12ba25d44a988e30b7a142c37f810d11f54fce159835aa7e30c6c146918ea7df24a44b692ed12e94fb616c835aa7d70a3418d82fea7d3142497653e78b763f629f2c1ad237d4f8e9ab85e6a7c308047a152ed896616f4872d0e50a7106062d692ec82f305e426b8180a7bf1d749bd8a22a7bb12cc29c53db8a3e18ac3678750a7b310442698538a7af0ce409d53d58a0a14e29e9c1bd037608ba9e8c049009a11b29e7c5630ad219d29e6c5570ce94f2e0f586ef0b5a1dca9e4c1a322a5485e0758e7aa2b312cc90b9158a78f226c345417185fe0c0c0b8823ea78b141c29c53c3838206fc17f52c9a5921f1a9e0c4bb02954efe26e840ca77b13ac2768304a77716c40f5509d897e42728fbc60107ad4076021804708d904ee09d91f7033304ec0cc8197027a40729dcc08700fa0092864c73321914ede2e2880d0fb54ed60d193aaa7670cd40b68302a76305b40cb53af892a12841e253ad825a4d929d5c33506bd195e39186570ec104ee0b4813b032948e62819238a7534c941bc523782d248da9d3c12d1c5d4e961658e2ea747148431e8756a743171403a879111014e7e1e48410a73b18cc3ab525d8ca21d9a928c13d24a1429e1e48393214d487e1e4921f24b94aee36e8aa698b3195462c5135a576150c249849522694e6e165814aa57713b4275833925760ce43b653998c961daa8d0c6af23411bfe25686ff08bd4e5e0b191eea72b1b748d1539386e23cba8d0d1a108b54d36065934d0319496e285837124b54e4681b8798a71f1b7460d538d8c6609628e7c5bb239d4e162599384a71718cc128511b825a446c8f7538989aa14e29c3c76721eb43d429c5385895a12ec52645a98b52169c25253838a06117a630c4a9095e12ac51d4a4f949e12d463053578b124d5a18ac1c70faa0c529b4d3690a714e061b8845ca3fb1c6c8fe8762a6ff1b74603537da6161bf29bdc6dd144d4de636e8c0ea6ef003c11f5375825a2c82823c249208d177605185dca6e708ec2b7487790ee1f6a9b8c3a91e5d4036284889d201a4c02994d329174547ee3b6876f0dda47ec885936f8da21d4a994cb9b035e4ca29b6c3250ea54dae8a19166a6d3233c43050dd8f7a43729b3c33506b54d960868e2ea6c74b54209532995162e6c9948a0aa6a31abc37e5329974a4d44994472f8dd21db43978770a17f42fc38753618b5607aa9afc6dd26bb0ccc913535b814a0092444c0a511114d66363870ea6af161c3a953519cde218c3de850f021a04b48e28e2f26020cac1659350a6ab184491550698c0641a29a9c33317614d46185835aa69f01c416a534da546104a9a5c2990add4d261b684fea68f0c5c1ad5345819606129a1d11f1cdd4d062ed870ea67f128c0cd533d8b4a16242b7533b8c1602a411f53398dba1bf22eec557047d174e2e985dd0add4cde2c793358bfa15ba999c85710460de2998c73306054cbe16985bd0e05445638d9114a65b1864546532b840a3e8a994c1a316094c9e0e59325904a1f6a991cfb308b23b0a990c66f0cda15ba98fc59107194c5e3b5876d0c960cac98b8412a63b16ec25b86dd0a520f241c98651081a20fc420930711ae13643b0531b82c6061a1d0c3a10949496e22d925b07d94a5e41f88d5252d4c1e42e88290f461c041d8812905964c1a98cc2df02b94c5e42287cf03114c563d188d4a6274b440c25311a0660622987c59507114c368068538a61722e4984d11f0a714c1e035815ca4931ef486f9248a60b13741f4530390ba20a490a530182c605f297fc08102724b6a8fdc62b23f54bf61e48830a5f71b9c35152f98926128c0ab52f78946056297ac595071d4bce1c991f8a5e3133c2f082e90e29496628184a906e24962977c0d500494bb603181eaa5d74acc3ac52e98d4a18c429092ae8fbf21643ef52e78bea20c2972d1070a714b8e0468154a5c31c9c96fc6e90ed5) (ReplayFast.packedGroup 6 0x373e1038b4c9b6f00c468e4d29867e37cc6944d8fa12a38b2694cdd5067e34a2498c931125e45ea6c5c58d044e00fc0ed4221844233326c3cdd51b2a0d146db4d798fb21e440394d4f80ea34de3c887d89a5b157c3214d1f88b22b8268bc2ab055a0a6c1578d1719ea347c69b803119a3160c6684c9b81e61a749144c85990a326c1028d4e990b081c6424d1983da345c0f782071a3233346964d7787921c6c9f14d438062026468eccd70395323e6a18c8f041a362a662ccc51b8d054e69e8d5b02a608146544cd98d3a03cc14a4007863a001a668c69d01e6036691481ca800f001c66c829d0a6214cc06c84f109de0c0a581c2a5060d0366581833c800f365400380d919a235dc0f78d1c9aef001c6ca8d7719a307b40f281e30b56017c6688d4f190b084c6424cd183da081c1028cd09adb42540e54d698b5a07926afc29d0605357614c86a29aab16ac0f24d4180c6078a644cc8903de07e46424c89991208146a04d338be61872694c5331a520cbc1998b129a5314c42998b250a5e14c419680cb1871345684a87f69a1b017c0f34ceb80be078a66cc00703da36546db820f042207dc6548ded199a35da668cca900be079c2d58dec999b017c5c0c5ab03cd03665c082512852509c06c4b818a5e14c4a18902701b303645c08d41040e35b25c0c1fb03de353a06ccd431b1607d46af400781b2343419f852f0a62333400388090fde2e046ca400781b20cfc18780d919a20cfc00382a5057a38041888cd1063a13c4277873f19b237da003c00702ee345266cc245060d334668680d9067e001c297853119a233646758b81851619f433b8dfd0a5e14c45c04d1d9a82099c6aa4ceb8fda40dca0f80e51a2d33660728d1c99a30c7400380ad049e343406c833f0a5e14c46688cd91bfa19dca13867d2856507c3e987eb0516365266cccd104da3652668c33f19a23364a0f87d30fd614bc298828b0cfa19dc6758b818caa2e02686c0d9063a001c05681cd04b20b641278d0d1a6633c4694826d1bf934a604c8d5b283e1f643c8879d006214bc2968d5d0466323c029807501620e8c1ec8d289abb03b468e4d33a83a0294a1c822a9a531a5c2244d1b80a601ca66ecb6306662bda666c31d1b8d328e16e91da96070d5c69e4af9a06e507a494c3a30891036657c8cdd12520c7400380ad049e0bd406c8b031ba92be657c80d999ba24a418e8007015a14bc2998259049e328c6728d5d1a1a006c00f80d905ea346a651cd1d05ea34a4651826304d234cc68c81811999357630181c10a5a14cc67281b1011a08ac11985870b564d2a68dcca31a353436a1894270459328e651826b1a19328e6518d869a3733ac6e782691b1d3396296853305be06c257ccaf912520c7400380ad049d2be62998af90a622dcc1998cdd19ca0bd46944ce592520c7400380ad04b214b45b6852f16d214c45b9853315f20ccc3318ce5271a18d45b88b670e36141c1e493e10ec933962978b690a622dcc331853315f2032c33b80e519d5337618e8cd49703194c5c04cd7a72202ba662cdb7068e3652494c31d09e213bc298853312520a746554929863a13c427789291be60c12494ccc5039a075c0dd831d04723354152829705ea335c66e892900493376296849d0a66123c0d8807b02b5335e6938d1d068634a266ac4f109de14c42998caa999306c469e4cc5839a2d42659c71b176132ae19e8302994709b41338ce5283a35a2645c05f0b5a079a640c69d0521001e18e8d952866001ca17802b038a1f443ee8cc9190214bc2988c8b0c12509c33d859b1aee327e02a81de960714c4299832f065a2c0a645d4331bf93206128824f0a5e14cc64080a101b2018c06e8d1904b6346a003d4331b2a33242978533000e09441278c810142036c06c8c8b00c6096c6444c818a5e14c46409027193e335c12d8cd4993f097c6ae4c819af2097c6754007a86636540038249198a31dc29785310a66409c659826519560294a1b4007a8663654a178cc904b2327c3e887dd0fe6001c0748ca298f714c4299833f0679001e0519427000e32241328c7b01ba3202003c6090a5e14c433d859b284e50e46bb826504c6339417a8cdd03be001c14754398a5e14cca1bc05b01b150ce6ca94372865327e0d981c9038a071c83f80350af215fc64f543784da037c67853b78af21a0c2ce93b7038d50d6341859d0b89327e64f8de4a8673654664824f04ce09b4659941d195537ce29885330679376e02f80249a1b09e46af941d04fa336264fcc9f1a1a37cc6ed8469280d50c629785310d2219daa17ccc91ab550b633e940a8c5318a42b754278a5e14c4a13542b9a8209946a154278c12509aa14c52f0a6218242d2867aa843058c284817a999333240759420a84f16b433d4d5d84ca3572a12c73f151150860e68caf0486346c68e82611a66508468e54238cfa19daa10c25f04b6333468c85ad20a1507e01881c4a83b14bc299941b814a018c06c5419899e1c52a0bc02b1c5940e62bf941520721872899c5fd0b5a1a4c8995415806238b2a09d045071a010411954118a8a152c30e4825904a1e4aa07c6630ec9503625192350ed5502e2fe863ea813130428f86c52241501e1df858b00820e3a8b1c4cb22c5496e255925aa80b161c2c7870ca80312c49e253fd896214f282ec57320b94fce03193caa7df)))) (q (q (ReplayFast.packedGroup 6 0x1bdc1d5521588b6213480a85ef11624852a68c5bd0df520ae41586fca0571ccc81583050c17182c1eb54cf90ba4a72a66c36f0755532e3258770a11712f48455083890a47e21b5c36b21050fae3a084dd07d54e061d387a2a56b20d486f92b4904f142c2dd9381104e405424288b122b553261998616a98f1e5c3c6523b865a0a1c1a890b11022138491d54c58d4a48a2a61c5870bc953061988c0ea97f0a1c5e04b8d85060a1c5c654bd888a2f72a5dc6af0e8952e63778772a96f0ccc9274617a06643cc30b54b58b761a32a59c727273952c60659454831b032c0c692a328a952be420884c91331bec44c8686a9171554a4554ad8ac615b43789204a957156c2b185e4a0e308ac8388232a20f158c1b5856906da441a960c4ad258152a616c8362a94f43cc3b34e7987760ee473c52d9809a4b62a52c38b07124114020858b0465528e349876aa9434fe41c4549f878217b2a4ec10329370734164549983c6079403285b089a70eec01e838c87db06ec0df824e87cf0f9c26983eca8cf08cc11585ab1ff9150e19b94670a85525e50e82d316b152560e68258a4430ee49105493895a4632a48c2f5049d18062c886010c7d0dee01c858506f6208c3ec8e2ca91f093ca46c6030c7d522e2af863ea9131cfc7f55487849a1912a41c22d28ca08caa3dd48328f5521679e8f0d0d063cdaa41c5590ace18fa9f0c3c925494bbe1e4866327c21d9a068c0d125dd518636e833328c1520611c8304a8ff0b2c1ad547d818203baa3dc58f0dad51e63938756a8ef0cdc80243db87b6234c92754758c4615baa39c6a51be551c619b835ca8df0b641ac546d866e0d6aa35c6dd182951a64b4896d0049519e24992a687b7437c80a8511095a1abc22d83db120d405e1b89016a05714c4399902b060948be917846a87b70f6c3a0522f897e48baa32c05f03d5518e0dd82bea8c333143b1545f8a0a482a8a2cb0f228a482aa2ec6a50eb14c1e2dd9306a8b71954a2a87870d1533d614386dd0ca60cbc67a54558caa4e7a8d2d1a5069d4e6636c9398a04b0cc4a2a847920495166951840ea8af040c35282c8a8a340cc8799450a60b135498254558dba0cc41a890b1101e138446754538c321d0aa28c3310c2f4a0427091ee8c27185c3098854a89f40cc879818909c24a02a26c4bb05a21c02a25c5cd0bb244c29fac6dd17a94bde6c68de30d0637ba902c36b08a2129271bd3f50b8238da842c0b90176009208dc4c30236481273cd0850465398614b8100826b39e422c8e60820304d40804fd389264bda7e8c13900d13b167628fd108b23f4a483c44b0a161e92482c905120e00928a3c8fb11ee00922a9c6510aa61a3423a9147112922de9cf87870d19154e36e88b680f3048ca224077852a1dfc2a9400180ee000403c46fb8df611dc38154498dba511e328876722de4e7aa22c2df25c5510e48b891b004920de1e486190b7620da981c6190b760f241c99252906f12dc28886af06e24c0c41b83e2a883142c9c053b7840e4eda93ec4b124f94cbe25d932ea1b712ac86d48278956209a6c3c2d91b0d4c0619193ec949f4e1452752638952498a954c4c125511136284930081ef113407b477d889a1df21e6c367079922ae0b188aaa72314c49c8543f864a4d2a234c59508d15036032940c817f028c05f41c9898e3e020d9c1b3039122160198884909314a4424419f826e067a68bc4bd1a2d4f9626493e4a26b069c89a543d8e5a50ee18f9168a8730a6487d516d8a2a45b2a1bc71b06622ec2a19c7cd031150be29b886711361a3a0cfc19f22a550ae37786ed2262442c3b7441d87261032053c4ff014e1072419c3c90a2220ca350c2c9057e1a8436b542982da14cc396852109fd509e0ce813702ba05ac8bd53eb879249e29c8c45106d6133c37484a4a24f449c1a083431df94d2e3638752a5bb02342f4523ba1be1d02914c4bd0a2e448290fc32306c5441e339841ea12b030403580eea08f13f43ab4d958caa198c4e748739c5236544398f47040a38ea813c489030d3806193836285ef0bdc27f4df78e5a1d5a6f9c63306521d4a6cace291c823d440f98f769b0f07341194d858d8e133c1718f809afb26e44d883711389356e16893c09a7b0c74694c1cd0581349ea05863f0bfe1daa68cc3930a2612e41b8810d08ba209c423883b243d345e28b846c88d311a41c748c18ba24b723a4c4af11811d0e3a184d50e9133f626490b899e312cc91d4cb382c632ca664c53b220e0622302c7cf11b61812662c4d509c2452a65bcd5509e10e460238591072113be0038b9b02a7054c2778cc4995307040df8306991f028c8234c858d4615ba0a9c153190a0bbc69e8d951afa037412f8cf0990b13bc6c345dd8c1a15ba277c33f0a5a13bc16f8533199113be65b8d9509de054c6ad82051952039c68c44f1990a323a277c153000e13c427782ab008a0a740ed85dd060d33d61a890af0ecd33964688350996f001c5a64caf808a4faa644c55703b531ee2c6804503b5054e0a9833f1be6361a0a9cd2919e231ec6fb833f000e14b429981b105be36540a98b4c98f731ec68b8cae98f737dc63d800709e213bc1828303283a0a7c6448caf1a4e37f467a4c89853e0cfc00380e119ca322465b8d8519fa37f60bb8a8a991332245a64df798f613c42778d5f8556357a6f6c69d0529) (ReplayFast.packedGroup 6 0x403e5548085292628c2381c4b3278a2194414885d1552021450a84c300f2048c5a88445178a170438187010d4a1214a66847096e70e4c065923a955302145e98aa902c604b4807808516e62f2a92ac83b2961403e807921d231602b40358847206651f40c24b73a0822dca554cb73087a02145b992ad1566110c2188aab0c322aa492a8aaca55b111c5b9cb73010a2f325b9c08517a64f44a654b6989664f1443090f316de2dcc956842d16d153ae1998c22a9cf021450a54e181964e7aa67d0931e6d532e0428a94a927021454a8a1527a312cc9e288612066058c09691c5030a09a478653c18de617b479b85bb0b822dba8a5c507229545162839144a6a3016c0125263895a4d42908c33d1e0145761a7915d02fd47a60968a249cc34e24940428f867e060c147416f82de3982734c26d0ecd22ee18e8b4c810b39a404288bb05960b3ca738b6109922eac8d5c1cd011a057481fc233045604e49b0408b8116047c0aa48bb9cd222ec0b18085207e0cb41a8880f20660624065843117f5418e77982651d2540fe0428447050e304a450c859114139a6734901d810a3032734ce69010a22ec0b1889d10c240cc1968187031204a480e82cb059e2d840658bfb00f251148bf8c0502062f8c92c842717dd407645d889d10c240cc0b1832d031202148dc80cb050e32265fd84331825028e02280a30486322411f4e69810a22ec6c7c10f144922ee0428aa48f6704a4a78428f866235b2082c11520c602c2042c7b3020a02146c78163061a0a3c081812317fe12b435790c2851f1ecc0828085051e0b2c1678155011a2d6a147c0850f66363c18681631cd22ffc25686af203a1bf414788baa03b12248d54e69810a04143d98d8f061a058c80e8e6900f22d6a80ec6a5065a3c96a67834c9cd3041426180850f66363c1868163225a39a419682832866032c790c43317e9363e3d98085153d1ece08284b3278a21b440c886321be1ef443090330a0e363c0b1830d201a05fc081802f0f663c8479286af24c61d143a1871f0afa0f841968189069e026414380b1207e1872792d44529c53c8616584c3065a47a23d9cd8f061a1eca6c7c4b3278a218c80a85071b1e040c09194931539363e79082cf1b1d3c8625993c510da206419683510506363ea228a7a99cb16dc91547b389664f14436828f90324602082c085020a058c186828f29d6287a147c1050a2a0c340b184b3278a4034431886d02061ef440c817f015a043c62582cb2062282c18e81cd1dfe093c15f834505ea3c6a087c32d238904160428a9f13b2041425993c510c240cc096832d0316032c085c4331535041e36186a2820b3394379833f010a04143578f3f02160b448bb8f19021e041c17582a1056607b47888ee1038a1f443f9828e820b04140858aa1153a12ec09682d10a3a2a7c9e2886522864f04081909d24222a5a085c9d9020b0c34793831d14160c34793833f0de60b4425d8f190f660bac157829b0556042c08281ed1e7e3c44770828f0d5a363a78ec579039533960428e6915422764168812d09760cb46728a9e9cd30c34793831d0c8a3cec41b8b9e9adb0cf47954b7f95ba0a245404085888e4074a7f93d1010a2a6455086af242a110c54b4085a03a53fc80e93d102c6111c0424b4f863a2eb241bc619174d021637984570d5e0c345bf84ad2186040c0848111169e055422b84430862511404280e9071620da5bfd47b0c8a0c74792483796fe0c7441b4b7f8de617b47908f1f1cd23c741f08b7e906f2e745d38b9f106e2e825a7c2df08861bcc2f68d6d1e4a3cd418e8b4e9adb1bcca3d82a105660abc7878ed71e420a3c2bf8d6ca7a341049e88a9ca95f0b7c78c53d1888e41041868163180210c45238bf28a930a542a481ca93ab275c0e689d4a03b10f480e523b8caa540a82fc6d92995407682f8a99088e538482f90411542186409682d10a222a74357923a87070dc4a5792f2807b0e0c01e901d27a2013aa8bc283150953864ec905f82c60c34a75905f14311f363e68186a0bf111ca8b861920be0b44820830d143a1abc3a188cb109e53841b895198886285aa8bd05f2a0f0b44510505fa0be0c348d6c1632359417e1868f271e320a6c15682af05563c447608f3f1dc203cc35786a7006a045482f8294948f0cb40658287286528f65238a3d07920e4c065945903111ece58787b32a0d545625983310dba04b4a288cc52a272184a848300aa2312cc9e2550782c60c34a83550f82065436286949298970c348c04b7faa1a312c2e08b7eaa1b16f42dd8b74aa170b4488d50e1917e43828f4c163061a061c0be812923d133961438ce4a56f4adc432550989ae14e2a83c51502f95416283937d89664df2988d311101d540e3468787082554061968287216153fe28c9188a53b11e494e54cfa99e42caa7ec2d1161d49561e483930b7649529f5c0cb27d553ee1968188a9f314443a394f789ba0f8aa7acf0d1c4a081477054cf902611e4a6754f382c653c61968186a9df0a241a954ed85064092a75c2d1235953a630c8ae4a9cf0b4451254e5859e4bb2a71c2cf16b1154e1e482890aa552bea5794e0a42b142c1b885bb24295386256850b08b5537e81584fea9bb121c0c354db859e2d6aa6cc5910711485625b9214a9af0ebc0358154a9ab1b44360856ea9a712dc285837108b6)) (q (ReplayFast.packedGroup 6 0x45c251cc80911191f562a98001074601e439c87271e323c3455e943d063e52847938f2f0faa3cdc1d48a388fab07b411482251c4a3b8401685851c5a1f541894a399c4a087407190628aa7154c51c800116ee16ec5ae4b7780020e8c37991d70aa7154c2238a3916b5154e5bb81631472154c0008079113a21844318865206640544148b790e5a284c18f832d29c643bc0c38b55090e534a5bcca390aa6000403c872d07463c64509831f157a2d64a50939316a92dde51c8a7a96eb0e4c9fe8ac190c220ec8fc4a399582058c16780010b8212dc51c4ac180020e8c3798ac10bda170479b4ac19582000422382cf0b822dd4a768ae896eb0cb416785c1096e0a0c3e294d706a12c26984881695871b74561870109aa4c2a561c6dd23b92b0603c80010b820e8c37987271e6e0c7c86093570bd528e619682830f89236e168812d096e14ac36e945106620c0445787b123de1364380909b27021f222a9d0310de647c2000c079147200042648cfd088e110c2188553011a2b040b182df02ba04a45f286dd0662061c3e788db0ece2f7c3288bd8958328e400080790862110c2238cfd087a2b0c5608ab915761ecc06594488aa7000403c8a390862110c2238cfd087a154c0b18b75059e10f467e8447088610c42a9816316ea110c2238cfd16112dd65bd8b7716ea2de436e83310ca21d9c46b88d9108242eca6e91f896132f948128bde8aa72b0c53e8ac11c6e2ae455d82cf0aa505be08c816e8003000451c8b09189213345d28e6185be46aa624cc4900022c240b194db088a0cb45c690b118122d6c23c91ea9893000454f4805863e0b7ca4947b386622a9a090c4b31891000651c8b0900022274430903310c61ef40b1808f0242040ca1080ad065a51f40c4412182c613343d98156800328e4584807929e60004165917f153a04a47378861065a40cc0c580cb085a2a6a000c31f011e050439c84451cc2386c789812103da00043c688050625398622282df02430cb40908351102e447ca73412185060a1c542403d899a048401e4b0996122f72583cb0708d53126407881717af43cc88f8e60961328e45eb808d152e2c245a94bd794722f5c54b889d10c243cc5f286dd06621d9ca2780c1113a218c3de8c4905960554a7fc10329234494a104c4984da46e25ebca3900f253cc259831f17ae31240818a970a122274806886310da1ef480a881928422f6c5ce80ad08be1a94a7f82df039a34f4a489126a9ff2f7c5a982cf147531260aa82cb152e2274436881914762f7a5ebc31f09661cb48778c492942218c4368f2f0f7a2064a7f8103152e50845eb8b9d07c218cc79d54ff9c4a51140aa92f905961db43b5832b1ad20d4477981f916a553ce51c8a1300f131267378c490a7153c640887bd2399539e7378a9ca04b0a242de9024a9af205c26b9308989314146244f11865a3caa68ad4030d1928e651c8443142e01e41688a390de60c7c396851b0886410421e8f190eaa0baca5082b505420acc0f68f2f1d823c4477080370b0a345471654cf8da6422a962d0b9092645aa888c6a5211528e68888a1f00f2444416884bb025a28e4222832d258a0a1c8588163153d4b1657281632236040c0868f9f18bd444688892c5147153361968d6ca99740cca27818902c627b2962c079258a2184819832d13b2058c0c480cb085a286aa49d1271e25517e1a083451dfd4b16259889d1cde14e44f185050da60dfc4ef51c38b7a0a243464f1ba24e3c6a888ca3900f20b4409684452386482ca2f889d1cde135ca809110a3870b4443688191476466619691c51541444656592c515b931369fc9058957f1b4c8cc4abda3860abc8774a3b865a444251cd49314722af451d8abf05a2058c086832d22352af650b8e6f10ca450c09682d122ce2a5a51cc079147250f46264a398e0628e40878abca92712cc25d8a3aa55b04b4a794703a87a01e60428bd3010a1c0c21e80791799463633b8f3ca01f01ac081815480f31c0c80792ad00f212b428680851cde218c80a918d0206511421c9492a55b10fc381500f8e0610f4807523b863a2e6a5b6c2cb0e0101e6042923b17960214381843d16da2f1428e84c300f2048c235846d06de2f3435284b7010a4f1443292ad0b822d42956c82910ba12dc37d86f905961214a6b4b6d8246427231ac63504b12aa619981888e0702145e38703010a2db455486af08864ab490a8bcea55b02145e24aa9955202145e54b6d888e1c0a5b2c39307592aa68208703810a2f340428bc70e062aa4379808516ca3cfca3d8f3b0c322f3a5b2c0850d5e2f2a554c703010a2f1c22284b30a0e2f2c3579017178928c63b5943922151c0e95686f30e062aa40428b65146230a403c861916da3cec2de948b299d2d965548703010a2d941658a1500f2048c0aa808f29274f045e24b698b22163c8904b6589664f14432885d29961c0c9568515010a3c6480782df29264fd48ad92ed16d22d92a49c085178e2d4430c85bd25da3cec79b86d90b0e349a956c703010a2f3a381caa9010a14ac38182cb179a12cc9e292ad10ca4fd469c8a150986048c0ac844502522f143d1839327a310cc5e452ada9961c0c1658163010a12cc9e28861206620ec91d84c3024605647e9844502522f140c3832b0ee2192c3358bc725e62f2291dcaa929cd1c0e04287031799) (q (ReplayFast.packedGroup 6 0x4f6203cd2b70a6d000603c8a290766000461287cf1ad9309621f83b2984716eca174c1d8a124c34a104a29945210e41d9408b85be022a381c0c324550ece245800100f214ac60e8703188e12dc1d98c29184e132467e8447089630bc61584310dba30941c98651260e4a5a1d9c48b07661324623807919fa10c40008d3918462f5269cc3b30002111c5e74c4780020ecc2218bc498474c745e44c218cc64bca60ec53507652f6628292ee96db49544304a45a1f6442a519c65f24551ece24992d6876700045e68a450a1228cc25b853910ca20a442e83a3091601e4509800117962f1c92c8371020651145a885c107661ecc035848516da0552519c00114662f3251bc5b50d0d28ce5228509096614e4430883b000228a45e38445179e10b4a588bc8945300045e248b58e4e43ba22fc10d08bd1ea605681788917000403c848b0f521f3e5cd84d98c7a02f419494948917000403c88b50a36111c221848b145628cc51484d9146e1f3c2188a2c8f9f1b7425b85bb07920e4c32890a724a64af441f860f0e3221745cd86f90642517226cc51b088628a42238a330b761c9c85c9041092628bc218876b242a28b432586a507920e4c3a8860f24a5122e45a8447148a058c000848b09b230bc9af8c2a89b3000452288b5088e110c24587cf183a12ec096852b17b2308436e84d908622f22610cc411a3210c461c4bd9897630f45ec8c46983b058c6118c210dba308ca7592268f9f22d425e80790a36110c3699229255e164489c448b897604b403c8443088e058c000852b0e4e42e496290411a72124c19584310ed647bc32587c70f921f2c3e79015228621047348c1d184e3094287810d22ce0e4c245845e9cd312ec73492f318620434a204e69984252c460f48b5800222d450a4c3b8652526a5ecc51306e2043422e94c9108d22d625d812d148a058c0008bd90e0639a46148c3b021a0dc4a2088b5108e214405690330f12061484a81489cd3000425d8163025a453c4309033030a0304432914310c61ef47cf8e69248538de39393db14852f665ec8a45000238dc5e6812d148a058c000914f10c2218c81987bd030a03045e280911f3f5244734c10d179538de0008bcd00022f140b1812d229e2184819818510c61ef403c8091018253fc7cf4d6d87464f025ecc0010f512af61ee89068f531bcc17587a91e311366853865107920e4c41f92bd09b21e8a526c46b08e612fc8224a4580022a52521d42b0ed928f6a588c3093af1b6496647c58b2241623d9cbc5238e2f2a3d4c87516a1154e77081ef1de5136e87394f1069900060c194cd215200042a982df09b60c2c2a2c8051e31136e000807919fa154ca228103011a15148068c0905be275c79340018f520004196818309b60d1c90844db8f8a15143d9800109b6058c8a647c58f5200041688a2689b70b442238a20800301e43d987a90a8a058c00084b7065a136c2dd87c489b70cb42238a2102c612dc26d911b02060434a678c668f671ea403c81830f660b2c1688a2706620c7c19e8f1a8f671ea42a28001065a1ecc50f937b113a46e443090f3299639a451347b3a38a136c60747a980020e8c03c86f30e4e1ecc33e85bb0f52146c79b87d5a182530c7fe87508f5300043d985bb0a8a058c2a981ed096e1f5416888db11ba2384284889d10c2218c43290330f7a2174414832d27de061c0c483b1075612240998131005a1be4039878b0f1a1dd43d4809920f650823eac0010f6616ec2a28163096e0cb43e2c2870f891ece3d984472a0e01e400083a3096e15143d98431258a0cac82084470a6a058c3ea911b021a30023eaca3d14891ece3d98c0911b601e4393854500020cb43ea48db85a2287a3eac4b707463c6455e943d063e528479787d514860dc452647d582c6446c0868bfe8f6715143d9810f14411ece2a280791e1a1ecc16888050652282a3d9c89d10c240cc436881910ca21740b187b3238a061c505947325391ece1a191808a8b01e400085450faa1ecc55088db17b210f42648431154e2a6498e8a9a97b31ecc54f48db99fa2a7a3d9c7d50aa6000403c818311b60b2c5ec8e370f6635b271bc4b70a7a219c44d886d103216ec97181030e4e0cb4143834f0d1e0c2c3078a13153a49644568a990d4a46ca5ecc5451541236e2a994af0fa911a6025846889b704b425b852b0dba0cc4a2888db115e1ec426d84e117b21c02624c817223e4ff2528c2d113b12916528843d14892f5e45f834e8fab01e42a280010faa0b4485489e68fab1f5418f83a3153e410421e94a11e5e2a741b88a988fab276425b812d065a234451d8aa08a8b111c54f85530a8a01e43ea8a1300020b2c9718103153a496445692e91531275e39382b7046608aca06815d09261a543b547d580f2151416887d4900b3c341a38f268fab3c341a38f270652275a2a2c545088e2a7a2a2c0790faa154c00081830a8a20125bdc8af17ae22e2402c33d10091516396808d02820e8c712832d0a8a16d41d4843f1e5e4ff4822886d045e2064a06834d061652849fc91590719151678c81ed1e6e089410f8ee11de600ac02a80730f161e343ee87d31c5a151464f47d5888e000425b852b0faa2dec57494c113ca4de4096945111b622bc3d884db09c251345ecd09b25020e9c98a4b7b8faa2a9ca8a89d896f321849fe4b778fe6) (ReplayFast.packedGroup 6 0x55a40568beb01624bac21c879918262f7c4008cf1269d55a61b88bdf085a4b32ab3c1a3066a454c1ac8129274951fe0b191ef161e0caca3f52eb8a4218f49755565a8424f269e48b1eaac7106c33b540d8aee5032ab0c16d0e660cec1824eaf9d5e3aac1d48e0c9fd339547f683a91fd1557e36e87669c0b00b470254b983ca35a4a5c555d8b0e18fa86ac50d0d5e43528abc33322ae057c98d501985be024c80c555b849e2e6a8f2d1e50a715566352913c984320ec61050ffa1fe453aaabc103211544f618f913caaab07040df8308aaa704dc0c94d1d8afe34725dcc6530cc62ee2aa8c33102c61c6c18690e72167122485945a98b4e16a41da838f098217b2a44d4891fdd4c9e01c932706f105c619b8170a903361c116805f27954dbe0129073290118ae315936eaa9f06748fa554d8a4218f495752fb8ade179c80f86bd05324beaa0ac57f2829420e41d90f32105552e30c8bbaaa9312d48b0554784720092aa2c33324f5550e1998616aa8314840a7534d87264d32852c71b214954fe19d9206aa7b18cc9a5553b8dba50aa891c86d1032448a93dc4b324f554e6584834e91430cbc35bc71b0a0e12d4a8e853922c2218443186e30dc243cc86f87650e8e1d1432c857b11421adaa9bc32d2a6554d62428414aa67058c18687cca04b0b3c8125531834247d2a97d2710add54b614391ce84a7095415b8252aa570b4467a55298dd24aaaa93c6e9284d54961719108aa47518c43055218e3644ac949d0f32149234640788d1117e43cc23b9292aa3f194c98547298eaa1c3c38885a70e51547636e82d121cd546e28d863328bf1cb419087568e570cc4985872a9feb126c2468ff480f312c41c98078a6671b2c2c3870e9e370d949994f139e36449ca2f8f1281b3151c2a780d8914b16ac82845dd88a2114c27984f50bb91fd61dc83888fc7116484088a50d6d15263f190370fea1522a8ac5f7046d544e38b81e700ca1292745ce8b04da09ec7724e8b9d1a099c7455509848a362a75ace631d723ad40f78eb69cc7542476b81771cc55426a8481771cce07bc73255099dfe07bc7754ecb8d0234ca01ac03500723b2aa83c0f3022934de0168d3700e9231e19888c6aa07162c2f552bd867205c2853c619050e516a1f4c0e302d2064a0bac61907921454328871b0a520e4c85392bd107a11f441a90df0f4a0fa40ba8746a31306b48c4545981960cb40c493ef28b153fe09c819d01a6064a269c4d302a9044e0798112a9e707cc1028f7ca9db39341d48fd6a9d74c84a13849f22e6539e1ea841ea9c71a0c3428ff0a9bf522c8494ac78a0614142848ac6a4bf058c92f853a9a6f34dc0d94c518a26145462850e589664392a6ec50928421ef4431853a996f32dca4c54d785b606a490f54d189664982664c16319914e6e0d1833522a60d64094939a8a9b1f743f98c9f0a9a0a5285ac4b30b7614dc85a86f8a99b1bdc6ff54cb80a652be0148074a94f0cec0b6949b8e6614c4a6f533f814e4cfaa49d3cb27e604f40cd41438972121c0a183b0a353130c8d45491835a4ca211ec23d0add51f60bb8116919f1c6c1988163061a1f341a78489119d51ce259853ca8c720ec8798412a8bb14341869382a8a312ec16886fca223040c888544fa1e620ec3319083a1061d82a24c01503cd51062678710a86f00bc0bb80ae9ebb081ca0a4f4d813202c276fcf4d1eba07ec7a24ed982ee2a322d8cedf1d6a116476c43a18b620e8288bc727222d4d2e194934aa5fb149c28292fca85f147c3938750a8570cbc911516f834204dc925447b867e0002203c47b080e1e92209c4130822121494a476983160624243848909be138420a916f0ed1509e399876aa81b0ea41bc53f9842e078a9edc51f0d8a44ea9ecc2e31eb73d6c0b49426a5e31ba497853c18c06421a9c9c10d22354e262848538a70704344635313866243cc8199312a703062c0c484792a110ece3e583b3108211d420946c98a0e14ea1c2c6c909820e129bdc31b21e139a625493828c0312a473443f387e618028e0c4ab288141868e09060a2ab12e48aa535f8a0e50da498c08d12614d26199865326194c762d69096a62b0cc460350cd86624332989c1890316138424147cf81961f3a467c8cf101d4c36430930ba06643cc3b2876709c2409a468c331101e205c46890f3223e4e24241530985961c4a983c5bf285d4bbe2e78714a5d31cd439b88c1203e1bac38952d786da0da420152d58e361d1a936c33324d94b360658bf6a56f228435a5297a7c6286a936c71b281e495446c8479223e4f1292ad40f11b2032c93652538e361d92921d2d5081d33161998653198a1d9446c9227a23e42ec90584d723dd484e260912ca3e312d48a251dd8666503a8ebc12d031546ce25a93c4a29b0b741ad4b7b89662dea30bccc5025a12cc36e86172a2535b616f8d6c8baf175c8a651ab86e2484a8c0c32d1c8d45c60488232a29b172c2b750fb825a5402877c2d12a0142e62289348a1530b3ca68509ba94e218284ac5bb0d0d41ee28390aaa0c70704a31500b8c7a1d627fec1cd28ce0b227cfd00b0e8d39a6281845a9adb024c80d4d39884a2fca623c83b2066138426e9312870f0e1c2364c2b8666488a612c2d325d928a635786f88f9f1dac3b6864b06560ecc0c484d709be14e496a841087671f2c819884110c2))))) (q (q (q (ReplayFast.packedGroup 6 0x478c5ae86c317d6218c86f88350f7a55ec35284632afa0c2c18e88370e8555f63528c0917be304402b8a211542304c25a93c510ca2174abe8bcf061a0b4479386fb01da53b2abec0571442302460984b5278a21948a18c1110ba2f7c8f18b5d05b20d8c0769466aaf711cc1b78beb15420f94185830d245e0b645e743e58a2a53e43078837063a096405683e502fd4e96260805714422a846048c13096a4e9458f91c50d9a11ac081914505963e041998c14a74b015c5108aa11812304c22b896912da05b4ab684c10d9a11ac0819577019e066c09493a5216d55b602b8a21154225ac4b3833506762f3c60a94eb861a2282a3fc0571442453c55046c38d86302402b8a211542304c25a93c510c220ec1e78bf707a613ec1e3896912da51fc58f956d2af62f3ca758c1105a243fc1959577213a2f7c93c80c1033612541c39250aaef04948ce925101a6066aa75c4c10d9a0fbc890547f80ae288455084b5079e04b496692608d87015c5108c09096a2a8460993c510c22194819885d22861b0c185830d2ada2f3c58f91c528fe10e4195810317be4fb48448b5d23c63042361c05714422a8460484b5278a218c3de95772afa2c7c22692610206422460886c308d6124c02b8a211542471419584b5278a218487992a7296e3052361c0c100ae288425a93c510c6437c4b4896d0d4a1b0c36a907b182a53ac966557d80ae2884604957b179e14cc227845712d6259c0b684ff0e66228460a557b83460c5c7935577aaee3022abcc2dd1f0155de22781290912015c510812d163e14cc02b8a21096a05b427f8733182a45841959575832a55c60729264aadb2a84185830d276a2f3a944c2fb251155ae3318c14a903143c22f54418616493c9afc32b06b14916168929d1ab5465e42584e12489435e263805714422a84081810d1802145c86b50cd861a0d4a844c6cd24253c4e287810d02f528ce37490888ffb2a84186943d18251c0e28f84fe8c03058c9af45b98cee2fdc209c6631e790fa67fc934a80af40341f48b1f00ae302419f87fd035611ec60882e3174e0c7419e8f1287d30fa402b8c09099240344b4896d05062d7416f8f5a87d305bc02b8c09099225a44b681ab08262c7c09b916f02d60fa4069919702ad104e0d5900d0ffa305455088cf08f655ac6094057a01a1ff460a8aa10a1214ec430883b21e6015c0609313163e030406b8bf70cc6104a02bcaa1201a1ff460a93d9163e0cc40b1805726be304a02bca13180212a43fe8c15201a2a84284853b10ca21744319015106a2184819896b12ce05bc396831f27b22c7c0b193ef262643340c3930b00ae137439187210252122409885b901da28cc081811121b23044a2086f90c0216742bb8702a8831a9422c87550ea6148430783e317d5436626782e302b528ce254850921b2307422e80330132160451945b98ffa30545508163201a142429d8861219a1c8439184a910ca20a44b4896b12da259c23d8c11099e0b8c0ae917f221201ac046917b17be040c5ae8097075a0ec486c858106e616e491553d9826e0674925534f8db25102975c5210c7a517a90cd2eb174d479e3258764a393133c9ec512b82c60cc4186817f0f7640cc879931b09124932806cba729ae2f3a803c33326353ff644e82cf23911ff6aa787fc87d304dc0ce816b07d245ea3fec73315422c7c7fe8bcf0ffa30240b181ab19fa021460886e9088610c45ef8bf7259a0e4c98b4ffd8ffa30247e9c1ad05b6312e18b94708ffb312c86487fc9adb0734a4047fd963e2f3c3fe8103154214240b1832d1ada304c186817d0f761ef48198863269e4c6a6b6c1031b0a0cb4550850902c63044259889d201a218445f8c1d061640cc72380ad174e06245ae81cd259a0b7c046822b0466096421685ab29851ff65e78aa1163e14240b1896b12ce1ff4609832d1b0a304444e8861117e40cc7238a1326362d74600812905be35b40468bdf1fa60c2c7fe8ba69fa7058c44e886120660624061931b026604c424388651052218c80a87bd0a1222fc806834d02fe0444a69910e9c670a0c5ae47fd979e2c7c7e9832d179e2a841868e6f10c240cc43688190a12058c43187bd02fe05f40848111028225ac4b39101069e4c6c0c482cb025204cc04c87750fa21e2c3fe828316ba0b5c0398ba7283e02346b681cd0de61abca338e329fa72f3c58f832d1fa640cc8954fd395420c342848163028225ac4b3931b031211e40988133278a218c3de817d02fe00bc04c92190229312e58f956d1802048c24984a30db21ba46088c4b179e06a416d8fd2989712cc550889d10ca21b442e881923ce401c37e86a5024611ac28f8c4b1825401e1659006aadb1ba460884b30db2128c249956d18261abca88923910ca040c42e926305963f4c0ad81a923ce2f3aab6cb1f2ada1ba460884b30dda1bbc36c84a309262a84284816303522f3c44e886510ba479cab8815b05960b7c3808b5d0b822f7c216843917ee2facab9c3c928b155c6608831f096625a44b6810324721a945d38ff90ea5479e047808d17be2d7416791e6aadf02340ad556d8dd230440b88000aad743146085569865e2f62303c60707ad559e9238b5ca69f11e49e252578b161c32400c503096a495c22c87bd06161a94ab38b1f284204b4019833f096a0dbc9c48e2f24c2219404c91430292) (ReplayFast.packedGroup 6 0x1e2c32b885886e70b2c1da896912da132c8b187110b9e1b9c1f48ba6813f0ddc60a80f717be2a842848057144212d4425845d06de39a4352809f22ce05246ad82cb059a01acab38c10813f015c5108aa1229e218c3de886121e6142425a884b08ba027c016803323ca3c4c0bc84e10682120a04fc0571442212c7348aa10a1212d422e8bdf0cb6160404f837286ef03dc5ef884b1cd21a94550850900ae288425a845d28fe218c3de886110760ed4393865b080a1604225866117d60ddc04f936505960f94205939f0dca2f3c16882cd182228cc5ae46e5876a4af494e440b80ae28845508509076a192c20592e124be304458f8d5b257a2f3a1f2c52523f24e643d1409f90c61ef4430883b00ae28845508487025604bc8fc840f013e0f92330c3b50e4e2a844b4896d0a421d443aa86370c4a0c2c8b9844d25562c7a32dc3c906e710e45f540f79542142402b8a21096a212c22e836f1cd21a941da91c117d6453c43187bd01ee137c0be817b061602b490c40f780ae2884550914f10c61ef4430883b0726142425a884b08ba0dcc7348581089614941da8739083a49e4428809f07ca059409580f710624d943d1869d0ebe17e437a85a10e4a1b9204fc099013e3c4a1f2c64b076a25ac4b386610cb648ac3548c1125c255aa1dac05714422a844b58967182614541da8c01021a12bc1f28c090f121acc3558801179e0c349e2886110c6219441d87bd202a437c8a191cd02fa05e422e874709be05940b3803307c22fac213843917ee2f7c20e92790be62144330922a90a3014c09781489003304c1da8c011542015c510810d095e0f9460493c510c621943de9143062e2004226939b163d2006550805714420ed4600810d1826145425783e518124f14431901508ba1e244008ba68f130ed46008aa100ae288408684af07ca48e460443e59542015c51083b51802043460983e518221abc8c58851202a1e244589245179e06bc1f28c111cc6304c1da8c011542015c51086af226a2c7c8c982cb1895398e60983b518022a8402b8a212316212c464884721e61abc28a8c1528d622a48d190ab179e0b2ca2043e587ca14645f584eb1542015c51083b5180204347318c1508862f7c21891c117ee30844234e639542015c510810d25be110c3258bdf086247045fb884710764bca1f2c3b51802304c02b8a2115420f946088e33179e45140d28b1f1cc6517460a91ad8656466637492a6a28b0f947a08c109c6706bc7a043e59542015c51083b51802043460985150d5e462c4238851202a212c8798789116223248bb924505962f3c0d78543182a510485543b5876a304c1f28e33035e06945e78b1f1cc6305486bc6e9088610f428b84bd0d9a48a492b91389cc72a84186851500ae288486b88c69c670ed428b8f4107c91b0e096816306620c021f2c3b518262a841f2830d179e118e0d7904087cb0ed4608904100ae288455081af034a2f3c58f82d123590ed622b8c1318120ed428e8beb0d860f9460a8ba71542015c5108c131812304425a93c510ca450c42e84eb1c662c7c09691c524c2118c1958bcf06464ef4966823b085a2f7c8f18b5d05b235b41b1955d01d65252719c33b1542015c5108c13181212d49e28865228613b4275896912da0c74a4983031c660b2c14e914503460b649cd93d716ba02ec731514580ae28845508c09182612d49e2886d10322f3c18690ff06a6098c7c24e339542015c5108c1318220c749b38bcf061a0b447e4483783460d62361c05714422a8425a93c510da206428e8beb08ae130436683e5182a55e45e7830d08c62c7c36182cb05c238cc1a946c389821b345d386e90e260cec275896912da1dcc2d2943909da0c749de823b047215bcabb858b08e1118e02b919914410f9602b8a21154212d49e2886109da13a438d83e5179e118c9348b1e88c743cc0d1944f17ee035c0c9819709420cac8f3841e87cb015c5108aa112d6259ca7543b58d862fac02b8a21181212d45508c13278a218c43287bd106a437c42e9143274a30441da8103106e45148908495097e2f7c8f18b5d174e0c740e683e5061a2f3c16c84632aca155405682592986520a1f2c51502f247341f283e10e8d4516609810300ae288425a93c510ca450c42e86a50daa0aec9228bcf174e118e55080571442304c25a93c510ca450c9cd8b1f228a53740568462906f304c55080571442049408184b5278a218c5f5836f25322e9c056831d106e4114a09d31f04b120de55080571442304c5f584b5278a218c1b78ba7063a040c94c80ad10ca450c22b896912da0e042318e2f161e04a458f816d2ada066c067957688c7015c51082d316ba0734a478258876b4e94361844f08c611ac23686d506de1a9455080571442304c6048c11096a4f14432914310ba218c86f88350f7a218441d8beb0a2a2e9c0038837063a55ec5ae83e5061a2f3c16c921f057e068c14b94130b6a3d6437c946704561b641da8065027d504e1198091282555ee5f580571442478c1698bdf26fa1214a35842d17ee529c1e4840f253b4b3458f4837800e1a9402b8a21096a0acc0e68b5d05a61bec94e814d04260804a4c8f7288c7015c5108c1318124e9460884b5278a21948a1885d097e2f7c8f18b5d08c607345d3446380ae28846048c13096a4f144329143274a304442e84bf17be)) (q (ReplayFast.packedGroup 6 0x1ba439987ce91ff25542b4856311fe432c33d48ff8c962dd428283c9088a23fca2c898891ff2dd447f514d862e4532a91c57724ed542ea9489a4a9df032c331833307661da2a2cc16328b135de2828d76a7374e6c4ba47fd86d2147489087fd21711cf639e91cca9bb0cac98d4aa981962aa2a3fd34511e12c362df8b0ca7374e6caa0897ca7374e6ca3f895524da26129cdd39b2887004c011801f0036510aa61c8630f7a530a817c369205d530e9b28341235d51fe2b185690e664b7c21f8674a73725542b48563273654a433d8413130951d618b946ea73715a42b1843f27361ba433a912ea73710fc0d189550ad2158c338894906da1144a14897d0026008c00f801b228e261438d819d0a6a4e6c29d830d10c6437c3a3860f11c626141b68451285251d4056947ea8eb0674009802325ae1474093895d00ae0434a3a548f861a4b52a3fd14f10c61ef4a3f8103021a42244ae547f82f20c344be5345825a058c9a251af8a1246ba94ec2d3253951d63288ed0835b1abc0d68f3ea463032c7594ebb8a3e0da491849ad821a3aea495c92b0b76170449a492b935a16f4495546b938a1abc4e85467937e1abc4e649af8d5e26baa2dc6af1fe551060ce942f826e45fa462c8c524c550362df83aaa7e30da436992289afb069421e90411af94f960868ecea7af14d40d850178952405a9e4c563003607aa972d2e526354e6e9cd89090a2a143c4e4539b8a0e4e6a9dfc1af1319138e23f84e28bdf06742f7539b8a12140c9cd5391826e4e429d2c0130046007c00d9146a6e34dc479b539d86d22714a0489d093930da44e4940913794e6e1b480130046007c00d8905281224329ccc6a5059607229c9c2cd29dd4d861b49360a7071cb485c53618d9a48a29a9c1b101094d0e36690daa17314cc0b690b8a64b0c8ca4a50db8986436a98bc16326a532ce1998cb2a6233c340fd8ef2a08f13b482352f38e5a4fc2966c65518714b163179474a57b15d41d48a20a56f131c386483387260dc4419529d8a124bb42448e2ea53303841b1529589d2107a514c4ab0b7628a28c8c12323214a2e9e28477249949e63288f3ca3fb02348f3c22b26c208ca2f7c1370bdd45de18d93b48cb7194432d4e69850e40d25dcd34311b12e9e46b884125e50dde3968376962328cc5d58b11173606948628ba921360e8c2238ba70b7647f48758bac962328cc0c1913516222eb489a8447086219dc5dc8f3c9467479c0d78a3323ce06ac5054a3397562c1490c8b9b0a362a2c0f4925f1752110c21e8431173a2e7c5d084b91a322e8ca0486c5073239a4081804b059628cc98f942f22ed497e16890faa433111c02b4b1197564f945885205863e43c28f3cbab23ce2c128fed0c50a361f5479b51e7a3ce43145d451e7888e426c00093e50862410421e805714162e845d18b9f1a322a2a8c4d0f3285545de1988baca2c70b446ad47d58e4e1f5287dc16321f545161c98651277e4a2a892c6a50c1e400a0f8c1f11f41446ea4083972233160495b50eb865e54b286dc12308e142f63d190ea8f0f0e4c1438655296a1e1c8fc50ab82464222841c30d1755230e30c871b25aa194484188c2a137110c5ce50818182516a81ad1830ec93fc61688800909304344244b1f8c323fc2588c1a7163e2c42734c6c528121c3c1dc91189cc70cfc9944e2b865a51726adc32d179d312e28c918898930b445e743a1a0ae0e8260ac1630e91304e84592290b16012c91083b9087617a2608ce3f1c7207bc7154c0983520d8a600c18d090e4c5a5fbc02d28192fae332860c97bf006c011813f24092f5e7c182071ee5206e038881a979f058c257939296bb01c408690da963f0cfca1e932886934c441a44aa18a1e4e0a519c1632235288601b90808a9b03cc2a6496b88b20a4c442496980824c7a4b3c459006e229e079869d114d17be04685ee918f02b412c484d8356000241cc32d2a15200608691768ffb1c6485e47a982c60c342848bd68f470cc49854789a64a06ca0f9cee51daa07cc70c475f82061ea2392c32727391b9692884a48bdf133c2f74661811a03ba32dd5231cdd195e26e95348bdf0ba40ae45b998920d42245c4ad09071abc36e91fc881f1a043428de687cb360c39f8d90876b14dc3318861107643cc94a841c872f043422e43778a3e113c1cc86c528121d4402583ff263d027e0d8848a80af015c5108aa1013e0ed40868376813f0ed4550809f18120e5c5e781af088646fc820843d17be129c600843117d6143c5fb91c106e20f241c98847109a20ec2f78839081e2d9442180c100d644921cbc3b5013e30241cb8c1507ca2c7c205c1a507d30cec96243e5865a2a840b180571442027c60483b5072e30542218bdf0972446ca8582cb18221b1c0e443979542015c510809f18120e5c58f812d02c60cc40c387c7202a110c21e8bdf17d6144c8e088c70ffa30021cbc75d013e302421881a50b710e5619891c4813f0ed404f8377a87a30021b9c2631efd027e02b8a21154240d402b8a211542027c432914e813f212c04f8bf7085a2f7c8e0842717d503de84d914e813f015c510809f179e03dc094812d279103de1bb8c1501ee2f7c4258e691542142402b8a21096a11742c0836f0d4a112c292896b12ce459c0a4806b005a0dcc60886a90dea4f7416987a310c20e541cb90f300ea) (q (ReplayFast.packedGroup 6 0x15a4475812d021a487476483a91d9919c61b492290de626cc21d89bf295615a62dd8fee8ac70da4914856312ba0da41b881af1e59158e0098023024e0da42b186af06e223bc0d789ac8ac70f6437985690ab6270c0d784470c7e519ca55918687070db44aa867112560e0c47e890902e253bc4884383925619c42b1872d06da104c4aa843f129a0c6c0b8896d136a272c49f86330e4a1d4c28f86a5137a198c2228383135525b64aa841306da158c338892b129a14242598171087e058c29c8861019653bca688c47137211fc97e494d887e265c4c684b307924f54430883b01964b44a68492b8ac61ce41b68183125519c62b1873906da060c338892baa3628ca46ac1632ae51f3e554815f135d19c64b2836d11aa25522b1c56302e20db43e780010825158e3e785690ac619c44b6895524f2261247dc493241d1f3e1b684130f9e24ac4b288fb12da1bcc009802308862134a55894d27e2238c09385bb27ca2572495c7cf06da25544a488d5890623ea3e7c36d12aa1f3ca77841306da1f3c259817112aa24449c48861206606a4a3f47cf8ad2158c0b8867111aa1f3c0d789ca91ab06bc4e347cf92aa19441b680e52461150609680cb29a1120e28480cb065a33221b6c36d088e1f3c4aa8413288623542418541094605b44e7843d08864f3c8978d95125626844c6899b26062622495c3350de652ac18b946f12563cca3e7c413288623544ca816d139e1f3a4d2cd17056a48a24cad4430906254e25192aa8a83128c0b689cf031e150495387cf91c625f44c282d109760da40098023003e006c8a38ff10f9e53144ae4483a886120c0d2915e921b0b444714483a886120c2a09153129115060d389488907104c37994430a6652b42a084130de6510c29994ad097a129c0b689cf11aa3fdc195897d12ba238c4c282d109052356a21853308261bcc09b88d506da1324a56436d86da259246ad54f288520fe41f88d522890db6a2188e506d9241e89082bd08d923c6331946291cb0c5c9da47fd93661abc4db4501821a48e21b6c36d288504ae095922a86db104c29986f312aa14041b687fd134a254c472892311fa453c43090f30cc6241a3fec50108260db4491816d12aa24344e88911061a22744368819132a23c4168834d06561ff424a95748ffb244444e892313a20c3447882d110c6437c28387fd13720f244d84995882614cc3798953826e130ca56490d86da248c209895512a62184a88889d1219254e87988a912f9248e28f9382920b0cbc93d436d8a02104c3798955002615a42b68023003e158c2ad801b06da1b5c4918995138a24344a98904938b1b7444e886121e626be331832f0ecd26564aa84130a020db4491856d0de6156c36b85690ac626544d089538d5e19ec3318ff286db25241b68451285214044c2895308261b74ab48954924715b4379855b0dae51ac491819d1e7d248e4d289c513a224447f888f0920f1b749468767065e2682462c9af1351140647d890712461ccc85c8501082612cc29c88c512aa257428e894912a60b441e4897d136321b440c886110760c3487f90cd04d609a420849238e6642e42808413096614e44319015118a241c8c5897c920f553c4714743861a1abc3a148c58e6642e4280833b02da104c259895525561dbc251864b0336030429c886110764e7c1b684512852254a454c663251920f61d491e48f9f1b748ca88a88a4f0cbc86a45198d5e1b7446288a888271f3ca218b1f1362104c28c89a5088e248a28cc41312ea432c4c24413963e14643ae89550ad2158c0d784470ce2104a28cc9b1163e2b0428b899511fa058c4aa85270a36268438d8519131a0f2448388d3107a2db4223899a96db19448fc8485253d2b0656089b1163e25545b6899523aa111c221843d11ca266c47e89891a3226325b6c97526c22c7a560c9751c662c7a22fc4af0a1e1f1c3e490152286117c9cc9166939f14b41b684510a364a824d8c975163e131c3e78955002615a4011801f0ac6006c22394691246261433883310a5a26c44718bdf025a1b6492e88d921764c6c47d49b18ca206ac79e492392ea15a42b186e90cea509a48fc1630311230e4d890cc8f9f1f3c4ba88c312ca10f448f89232a160694862855b0ad210f4223863f12aa0da42b191350ce2273c4e884431afa195430c8fe4924726e489a898c923f10f44aa8953034a4314223844312da25f447d81751299230e3e7897512aa247c4918ac1163e4314223896d12fa23ec288830d11852c7e3e7896495831f3c0d289649247259421e8952923f1f3c4ba891f1246272c4d389b893634dac40949a78a3206947a0491f923e248ea948974923f0f643e7897512aa15a42b1855b1396111c0d289cf0ce243144e8863f0caa2c7a3e7c9750f9e247ca948984923f4e6c3e7895312aa141433188ff2ad22f64195891f0182518c894491fa762068c4a448ff8a0a11dc2428ac10a711f3e9cd89530f9e23fc02b491d811e406a47fc9550a0a510c5b6853a8f9f4e6c4ba895511fe1f3c48e95270cc6248a48ec95512ea4e6c47f9527088a247c258891d27aa218441d93ea923b53bc4dc47cf923a269c2588b7529de1f3a4d3c4452a4e247ea7789b0923b111448e48ff888a255432588ff123b247c5ba891c91ff111447f89a7096225542b485630f9e1d7433d47cf9372) (ReplayFast.packedGroup 6 0x1f443f087f3046e153c14a424b8136114c22881bb057237e466c87fb0efe20343f29515046e34c46f785f10a8e152c12d825d0b26092c2b78d711b9a16ac1aa8de71736084437b82870b85187e018820303890ade6b28d73057234fa129c4f709ea187c129896b056e2c0a4b5cd81089e126c246815b19f6273c22c8a1c907302b4273836f09e6100c2278459141e2ecc0a283e11b5d0a4e05684e706de13cc201844f193a2b0c63e42538c3e0dbc056858d09e6113c2738839080630444b58c9d07c2094c0ed8bb30092116463e4253993a0f84056825504a60a8c63e8293192125ae05684e706de13cc2018d7b0b02113c24d848d195e095412982a30646056c4b5820f1992342c22c814514093326019809b07c217dc0588b670f3e1e14143861c92d736bc680896b1b2d32be05684e706de13cc201844f03b62d34024820f1a022b0c6d74c119af6086c6088c8784b6358a608cd7b0c3e20e410d81cd1822113c24d848d190e040c22c814502b6283a643cd7b0436073435284f509ce096c6b78cf9056e1d640508d649823096c64349d18e7e325241ccd7b0c3e06ec227849b091a2b0441c821b039a3044657810308b2056c507825b13a132be10d8d7b195e0adc687827119f132be6bd826109ee13d45818d0e982336c41388d629073187c6bd81bb158220e460882a504c2343a608c61f03762b046bd88391822323627b84f5060d304615b824b1a0231f41078b4c9073113c24d848d020611640ad88390496283c5a68c11041e0b3463fd32918fd20e6081883918a305dc5104c1184c236c2510c44f153920e6246849b02b6113c6d38c951442083c502461f844e187c3528499091a20e25bec2611af520e634b8711293d187e5be8d7b107230446e285f707c2160404d873f0c3e221c613c7e12a29304627b84f51606342a41ccdf508b220e44424b7d844e362c1b780ad09e6113c27382b70546092c19184031822309c6cb8da119fe35846bf83e108b207dc5be4c27982202b4273836f09e6100c1138c2708b2340467d8d0b07c233e40fb8b54984f02b4273836f09e6100c113844f18a22df46138293050633ea628c227089e0f846c68daf182235bc0fb8b589823089c6664293852641925f5c823111e2204a0885c497bf19f4a434bd987b24b625ebc1f716a12dd61d1904296db01043e24b1f8b0e1a5c2f44ac18b4a2b02561c45907c22eca560c45308a2161c99a4a338bfa19d2518c05300e9028639f8baa807700ec228845501424d42510cd03028a32524e8cc87028a33e24e7ccfb028a32324e6c1d90581272e2559178938f43f436449c5861a058ca1949c386a242bc3b249bf8dd20cf217bc2f905ed26f61b185452ab503f607e8126826b04d473a49b98a7a141c7cf49b782da4cc24dac389261e495a4d9c507096643d494648d186622342240c0311a39101e240840691df00bca3e480189662b0a286c50d11dd00e601c8800936300a468d4501895214024d6c515291d26ae0c193d692cf16044b349a98e622faa330c1a90cc10e5e25783969343141480b437d8b0a0df24cdc24520d1265e37492b6932b01ac702498d895e52024c4c581144125b610f8d5492ab142462840858e7202124a6d107002524fe1268cae8c1702a430543858a3a0e12495c433002524460099060921b1ccc518490989d240aa47ec4ad2355209e256882691df12b48d048eb9cf2529231ac0bd0c690df601c837c91d31a34a018e6e91cf3c3478c81f71de5231628492e4914f1cfc45348398bee026c40e87e1046d20062c293a9036519e62bf8e2c83e707cc40086791da520060fc81f718210e1e28e83868fc74c8c7e0467984063ba2105c5810fc507f60fe820b0cf208441078e3a841707f471c8f7304263e0a0fec1fd041607e40fd8e48841707f471f82011f4107f60fb81ff03fa39020f8c20b03e23b7c0fb81ff1ea1082e4008bd70406082c7bb48019e8a3d0c1088f4683e307bc0fa81f0832b14cc27f849b03291ff630190668e4b06fc007801f014a066237fc57f282d19c637f86710d021a0c79846719e0e19fc782456d8a1233222b4d15f094644ba2b1c32d1635104e19790a486db023496d40c98132032488741ad839a0b7c115401388264e944aa836d002606b444e88612066058c4a4855b819653ea1c1c2df2add06b6209836d07064e940098163035a156c2b189a111de0b442b48d5b138515a647784bb06d2345c08188388ac7004c4a48413274a06b42b1890d11c620044ae456388260db49d2830d0a2a0e0c00981ad0ab6058c1b48d172452040c352817d0f7e21748a1924511c5156e0c19353132d06b64b2841306da2134009c01312ca0e0c4be81ad130a0db49368954835b0cdc0d6836183520b6c1b04541866649520d6c95508260db49d2801311c615044b240138706104c379856d0ab6004c23186d680471c6c09691568027110c1b4922912ba0e0c4be841306da0e0c9d281ad06d248a40098023024e158c47388c5135204340d78ebe8ac70da491485630ad219c421d87fc8ce3004c01181270de6519ca5585bb0ce210f44d946718d5e23bc08681af1d7915a600983692452008c093833f0de619c4392843b295615a447789cd021a16ec766472580260da49148023024e23a408693bf1d7d15a600983692452008c09386f32956)))) (q (q (ReplayFast.packedGroup 6 0xacc14e80a11af606fc30481df09ea114c228854b0ff6342468881fb0c3e4a1412281cd03b2342c3ac86850e7e2e5c8858cf306ae064465547fb85560acc14e87fb1007099467747fb837e18240ef84f509ce4a1412281cd0eb237fc0bb87ef1b3e36840fd94248fdf05dc22780f319b21fe43f98783100623bc18984590e7e37643c0d2d90872410a2a5c2530a9e02846bd82b3053a35cc67c8d6102ee152c94282451ade336439f8b768a9705dc2a5454f842e35a22a5c02f1ae635846698cd920fa1e743fc42ef84a60aac14e84f709ea0c0a129c0a11af601641298da704824a144418cdf04ca358a129c05904a636a40508d7b089e0c2c1a182ef17360d640d4932885df06fc304845308a207642b785ad04c6358a129c0a11af606fc304805908a6114412981d90ade16b46b1826519be0394690425385de18240df845308a24a1466f82f504ca0b0c6b185970a95077e22984510b4a16342b740d99106359202cc0d9014235ec0ef824105e60ae49428883014235ec177831717360d146b38ce31a0a37446cd81b5013201640178f9b01e61fe449d878083bf03640508d7b0c1206fc229845103be16b42b781d51ad1077e06c80a11af618240df845308a2077c2b781d503b216341298b4c83bf03640508d7b0b4a094c0ef8d6519f235ac2a7834702ee00bc40588090f3a1fbc83e8cd3250a09146b786850515077e2d2859b01b202846bd81df250a152630f8dfd0efd077e12980a11af606fc2288455048a07340eb8239004a01442a48a7b0ff6340c6848d0b068e1a1414581df0fd91fee0bb80e51a49152630f877f0a92201c0efc77b03bd1dfe1328ce08c3f0994665435584a6359467c8d6b19a635bc1a3802f02ee1a1483e904f0515094e0fb82111ad5036616580a11af618240df80ad04a60d54164825901b2092c2d6822d03e20b2c15f80a11af60bd43bf861f1a8e33dc0bb8a7a8eff1f5c404854f04c636e42a48d048a9f359467c8549868e05dc1874355863a094a176cd0b07c2341a129c2cb014235ec30481bf04a60bcc162888301b20b2c4754253814235ec30481bf0592220c47580d988a6114499e40a1815a113c24d848d046a153c3fd82cb05da1dfc050824f01b21a546e28d59137a37ac1a393291b9e056c040923481b3153c17680a1015a08d4127825306aa2a42050c54f0efe16b417682530ff603640e08235015a114c22882a70a920b2c0e08499091a02843498ac110de1c4c6888d090dee2f0a050c235015a13d4273875901422eac4378b031b8a1cfc6ff486f891a0b2c24c89cf0e2621bc5e18dc30dee36f24e7c44f0936123434a8d8b1522056c50848eb845a07c45a642ed81b20a8c12987fb0596153c227825f04ba1dfc2d682ed139e35246718dcb040641442fb903907b20f844758dc8939f44cc1768ce284a70364129825d05da374a129c2531a2502866888d0309ea139c685875904aa0282129c7fb0a9e094c6ac861f0fb21e74507825b04be273a507c09b286d094e05687fb01b207042a7823508a6114422782a704a607340ec82550bfa2b042b785ad141e05dc5de8de91ad607dc54084591bae0fdc96c4bbd891a0b2c24c8713042253345434a0f891a0b2c24c8713089e370c5078dbd1b761bdc10893fa84a7036415387fb059608d42278499091a21bc6e18a0f1b76116412987131b7a1bdc5de4a0f889e4b6482183f7077236fc3428dbc90df139c16584f5089e12642468177151e1d546ff871117561abc54947fb81b21fec6da829d1ab11fee06c854f013600c43fd8c27141e21bc68082a11a22160c0e587d90f3a3044057486f8062070404d84f509ce36d41508c8715821d645d58caf0f3240dc43781cb0b0637c2657d437016218646df4c87838608d40568deb1b9e0b64143955a99033c740e585831bd1283e50780d8984f070c06c8235015a093c507c29b1b691fee06c8a0f04ba1fea507ca0f0386153c11a80ad049e2c0c5488c118a9e0d5612d825f139e05dc1aa4b038d2637d2507c031013615fc0e58c270fa1273e6b2818119c11fee14d87fa92d700c40178cf68ff70bb46d447e58ae618723f0c05f24691dfe12d8d7481b303646d245519b6611646d5454f84c237ea146c59d04221bdc20040d9846a13dc27a828d01b20c2c183454983b24cd412a435599f2098412f8d0f0302332a125c45308a24cda11bc2191a19079e0fd8d4c81b3092c0f380d9046e321c155825b1ac908de12d8d3e81b3092c04d81c30062036407983551a01079e125809b03ce08dc6808d45005e03cc06c423783ce026c1aa802f01e6036412f8ccf030209846a940d981b2152411b43558136340c67b82af006234442c181cb06aa1f420f3c24b03ce34041558d0283cf092c04d8235036e02b401780f30fee1fe43bf87e504c208dc2a8878100a2079c0f182171b61151e64982ab1929079e0de84f709e6114422a85ad0302079c05592ce84970a3404d82cb04960d543e8861f0a8e00bc07987f7036e1fe43bf87e52a2a08dc2f8855104b61e040288d7508a611440de85ad03ce15bc0ea82c50b1e35422a3c09b04960d543e8861f08a611446818cf703760ae42a3877f0fca545411b8d0b0be2096c2c98cf90a9716b42b74547990234421aac7e10fe608dc2a782908497098404d8d0f1b8203cc1258d530c3e) (ReplayFast.packedGroup 6 0x5dc6f0844f15020dc41e08a7c8a8f02b4273821d09e6166c20181e700b2151c0bb8d0f1a16341c679857d0ff600cc447879d0162038404c8cca8c3f02b4273821d09e6166c20181e700b2094c30f8c7d192e32740bb83e10a8d187e10e859b0c3e37841f08df48c3f02b4273821d09e6166c20181e700b2151c0bb8d0f1a16168c683857d0ff5168e014888f0f3a099c0588cf90132086c2d590511995151e53f81cd1519094e6df8c951a0637046dd80290afa0f843fd888b111e207c3c7879d110a02c405b8005021a01ca10ec1e7014235ec2408245043a17345a6421d814235eca84824503ce094c10e8b4d05663fd46538db51a260abe0a28a0a84a702846bd899b063e371210ec0a11af612042d59509048a180c0f381bf08a611442278b4d044a23042e98ff52086087467c90870c3d08762278177151e2a4c4ea8551028a0b4463f41e780b202846bd84970932087440181f903ce094c24082450b66362c6534253900607bc6ac41e7900607e40f781f700b202b4279844f09ce094c67b81e71a8a354c6418d51280e100c6a5857d07c21fec445881f20ca355c15782591db2351a129c80303ee016412982671b61094e2a3830b100607ec0da8059053a0acc3ad8d091bce367c6f481770b461a74129475b815a139c279859b080613d418587591bea06d441c8d0f1a0e33fc68885a30be60d942be87fb0d3a1d6a41cc1771072099c6fc4839836a1cfc2bd890b159a0f846ee8d9d0b461a042f9869d20b5151e40181fb03f207dc0da8059014235ec2a388391a06369c6df8dc11b7a0a7415985f30b46166c6cc8dc31b761a742bd845906ca215c4118884907309041558d8b1b59200e10e8d748ff71a042f983e10c390a4e2be861c83bf06fc229845103bd092e3f98dec843b087412585ab0526152e0f68cea85270a4c103820519310a4e64182131a99092e0f681e4843b092c11b854b014235ec125848103da1fec10e8c95194a090481d8293192d08762a587fb014235ec1258481043a07b424d848d041e084c4018241055640ec6d9815b107236aa401c02f1b7e370c6d38dbd053a22942cd8d9919c236ec0dc80f30132014c1b284590eea207444247fb85720acc64a820f1b4d152e0508d7b049608740f680590a9606fca2487fb194241441368c788ff7114422a803f1bb51e6e6f1877f8e7e37a22a5c48103da083c109854b02ee00bc15382b31b2e36b40dc80f3114a166c66f877f1b55152e0bb802f0a9636cc6f4829d114a166c6d18ced1bbe06e4079877f8132014c83e836520dd152e27384f506161d640bb80ad09e6113c2a588a50b36100c3bf8dab1b5e154439f83e1189d1dfe0bb844f053a1dfc6d08d9d0e7e347a3bfc177005e06e4079877f08b216044538df48eff3764673873f0132014c83e890b20dd166e22783b92085152e2278dad1bce378c14e86810e7e367c4b38aed1bae10fc96c4481837e114c22886030b2615ba125c21d03da01640508d7b089e166c2d5824b041e084c6d68de7053a0acc1558d9f1bd236f40dc869d02ee094c122903b151e0bbe22c8dd684a736f46f484f509ce1d646f186810be61cfc2bd861b12161d6a125c5ab043a07b402c80a11af613d4273824b19423264108854719260c2c0bb829d0566324465281b90d3a094c1228c9d0eb21cfc485905c84a7113c81d8a8f08b2325a125c1ed014235ec2aa803f03b6114422a81bf00be551a10ec059014235ec0df845108aa343c10e82530b5634241098c7d007e017c01280a50495094e0508d7b043a016468781ed046e31f41098d09114a092e1368cca843b07b40df845308a2113c4b58cf7040e08146848c7d114a16aca038ccb1a0e02642c281cb0fb21e7405882ed03bf180c88140599a2602846bd805903be4a1418e8dc483bf01640bb81df014235ec0df9285015a0c7412c8ac1030235d40f3821d0e720c4c4039037283e35620f3c1ef03cd087610e81df12d602846bd9285015a0c7412c81811aea35640f781c520920f64349948a843b02846bd81bf250a077c056831d04b2114c22892c501b3106c811405983be01641858177100603640f6821d199e334c10285ad1a1a31e210ec1df12d602846bd80ad013241f43cc9037043a09644418d3f090235ba10ec1ed037e2b0410e824b0b5a34fc1038d6a843b32046b48d3e81b3200c18581df12d602846bd8609037e02b4229845101b241f43cc879b206e2024a0f8d3f0b5a220c2b782590b1e0c3c163834305ea352206cc30b0c1206fc2298451199e334c0e285ad11061f5c2b782591012163c18782c706860bd46714059900603640ef896b00b202846bd80ad063a18240df845308a2369c6a38d6504b216b4560856f049636f464085911b861f646dd8823257a079410e8c9481b3077c4b58059014235ec12980d905de0a6c15788831ae635846688d3e85df220c6b1425383be25ac02c80a11af636d40df80ad09e6113c273825303de07e40fd8d471a9a320c1578ac1280e355c6a884031586352a129c77f05360abc1328ccf19b633b464d81c483bf01640508d7b0c1206fc0ef8253053a0acc155854f05de36646e18d031b7a35940fd877f005e06fc30481df1b7a11442278455014a4a140eb802519b2014402d87f90a8e208c3c892bd00ea2dd46dd42ef85de13dc27382530556)) (q (ReplayFast.packedGroup 6 0x431c9cb47fd9df23c3412f8e928fef3d2c1388f428e07113c38145538aa63c32239c51f08e51fd62fe869121191fbe2aa92868fbf0cdc1af45e7a1960cdc2f390530dde1dc23d3ce1303ea38523cdc8fb237d1e0632593c68eb71cb43abc52120151d3e57e833317251c7e28e84c122411bde86c80e7221111f62bd87de83ab0cc492686e10dc611f438d85290a2a058c45581d522561f1c86f87a5135a17d42bd83df0fbd07560b181d48daf0a1c02b46d58e66290a0e9c00d05b2074c8f346bb913a219c44d8509059e0a24a7291c313ae46e2351c2e10122491a34fc1a52189191e38f92e70e8d1906194949c8c5b403c47e461f8e660c222d9c34f101e205c879911f2515168e6058e6f1805167607e82c08b3729ec1678aa28aa3103c81882cd1445153624c933e8a93132c37491fe8a8f0cd418b835c8a1b14549244481899e0b8c8ed4453867626da228c67f1a6510ee2be803306f1103e5a8903116bd100e2bc820d1c5910063c794ae86ab003482c430f8aaa34b2179c6bb0d450bbe0df82f519090bb636a846a8573293c9c284a9095e294a15bc2611df10abe7d48ea7055709947c242938c32310a146d0dd235d094e1428f7c848f162c2c49120848346943a3423d83623c9a10ec6e9098e07242c4871483cf45ec0ab41df83023e120eac3310387409c92640a183564b8a040c681135901de170906a80b301640f3807712d602040508d7b038a1f5c40487d10fe637146898177061e0d0c6e982f50fee369202cc1e700ee25ac0408059014235ec0ea81c31a26077c1238603038a1f64411821d1bfe0c7c322864107b216448328de0843b1d3c93941df848e37ec68981c50fb620343ec88230fa21fcc0ef82f31bd636942ce80f30af21004379821d0ffa37b46ff421d88a6113c1ec862d07ee18c436b8de120ca37fa0efc5cd03bd070e0ea805903ce01dc4b58081038a1f6c3c28df50386103c2bf844f1bd637ec9db85f30ff60e8c81c8de107b20e241c592750aaa003493541d583ce22ea0e1c44f1bf637d42bf86810be61fec30e8de107b2162c3fa40819ab201de0ea81cd00ee070c10e81e700b202846bd823d1b8202049e0826d19c108f60ea81cd015a087402c80a11af6113c24b8499047a12042d993c10432085c1498ff5068e4ca4077423d843a016411e840f25ed08f60ea81cd00ee08740f38059047a090434c8a90847b08746f541d580ee070c10e81e700b202846bd8b4d048a020411e8d091bc605dc20781d4847b01640f3821d038601dc0508d7b169a0914040823d03aa09060bb8d0f1a1609042ce85730ff64a3c2004241889e343c6858d070b3a4b6482183d907464a4211ec68525ed02062278dbf1b8236f420785f30b3a15cc2e1887b10be1fec30e8bd91b7501de04081c3043a079c02c80a11af62d3412280771b7e342c97b817703ab1a645424077814235ec0f38081169a091427381c3043a016427a844f081e0754165829d05661d6411e82411bf237a46e18da30b3a15cc0bb80f315022a144798a8900ee1a7ca82850d15060f8421d8a7e80ef06e42f9807684831bcc2278699205908f66878d091a0633fc68881b90d3a1cfc49b905c83ab079c0408b4d03b202846bd82450de6070c10e8453089e075436b823d1a12344437b8d00847b1bcc22784530dae09040bb8a8115121abc3cd8bbd1b65075627384f5038602846bd81e701022d3412287568103070c14681cd03a6139c10e81e700b202846bd81bf09ea114422a8081014a2224012805b04620a74159875917560754129823d1a1636843f78df084a7113c3c08252847b1cfc1338d7283ab37046f7873f1bf1020602c80810526085c0ea8d7104ca33a20eac26704da334a040c1d303aa087402c80a11af606fc229845108aa125c24c849b091a0b2c155815b0102086401285b304790aae0e1828d039a02b410e844f055e4ca407782190a920d52149cdb104da337a146c1cd0386087402c80a11af6125c24c849b091a12042d98219042e056c6da844f055e2e6c125d32906c509066de8da70dee370a0e1c21d014235ec12082b90556070c125828d0c06164c15b428d8526378a125c1c3091a087415c849905561c4c0508d7b0482079c02c844f092e092c81d8b87051a164c24081db10e216ca146cd0b1be211646ec424b83860aac15c80a11af60bcc10e805905da378c6858def1b4237c46d780f30aea0a34125887885db07540508d7b0482180c15bc31f133610fc32342af85a2282a149cdf10dee36ba0e1c44f0f02183c246821d057212641558713014235ec17982410616079c02c80ad09e6139c201829303860f8430f8ddd1bae36746ef8dab0be616742b981b90d3a1bdc4a0927683872d3424684990e26070c2278bb3176e15441578df91bd2377c340859d25220ea4652821904ce0ada157c6f705dd0a4e05684e709e6100c24684990e2634241768d111a021bdc5db421d83ce01640508d7b015a13cc24d84e7091a08742cd84030a8e090417982b90556362c0ad854d055e343c63e8d0705da1a042f985a305250abe3ad8c97055e36aa3adc44f07c22ecc50684590aa20514652454d891a126c0ad859b089e342c64e8dd91b4237c46d7802f08b20514a838a050f4e086c2a68d6e8c3f0f843408ddc8a8f371430f8227043a166c0f3854705da) (q (ReplayFast.packedGroup 6 0x9ac9464a11943a28445ff890b9216301a181c4f909f60c0a508cbff229e21848198c05142251dc3358a8396364d145f94a1194222ffc5f3914f10ce226c25a8b1b00ae471409692610c3229f6134827d0d150c9619285210d8e50fc31b8728942310f45084a4f82c64d72521c5a50e291986060866094230f64507c19517fd283613e868c940b035c00948c7839a231a4ebc1d7271927562b58024939f023c96e49c18dba30920cac1951539250634791250df10c8e191835a916b032c9204195832a2f9c4a088b512b22f2c4db890525d62e8a4dbd54f163524166038c05120a300a4aec32f136d25664ae895923922c6a4dbc30d0b6524b63298b3e916b25040ca88b517cd22fe6038601180922d645a8bcb117e26dc0b18c03113a2184819855b1a7122fe5e581630a120cb445f8c031c8e2d6426c8ba2916b22d46c28bcb125a26da4ded2ff039a47f24dbcc0512a70f1c02b492d9b0a0b8c26792f12a4e19ac334866523323e04009832b22262704496893b85061ea245ac8b5063e0c744db8bab0c022efa45ac8b5137a2e8c4e7893b12a60f1c63449cf8d8e1d6a45ac2e302c6142487889b7262a22fc4e5834f050622d42f0808d046607345d149cb861a301245ac183116a2e2a4a9c95318cd26f60b18c3d18820ccc329930b10c24e2423c8477244a061a4dbcc41032e30fa4b3c6d7069d25065f389410329254e0cb8c64928325044a9896692d716d46c34967980e0d8619b836092a7067c58d893b0eba0cfc9bd900d18064dfc44e886121e630aa4a0d0cb180e067c58d9541127714240b1833317621c6c60242e785ce302249bc71b249a1d8413c826b1ef922d657d819717110f1e19682870f51065e2848cb2832b2f9c0ca8a1d032e2f9c6028a9d229e21b440c886120662f2c186895712b64ab458d88a1180e0cec1e38057050e43341689199180520de4ac895d010e03b409d43c7aa52300c16890cd05062e8c1e38b58882308c46af822e832f287425a8c05278a219c44d88652286217443090330a0e2a7418b8197180e0cdc9f690cb18062d64a4b91e317b6104458d843700ae4bb42de828509ab1b648f6912e88234d1420841978a0e2a7418b871b262e2c6c19a8197153a141c38d931716360cd425a93c510ca450c42e886121e60c5c5ac84d518060b7441b46158c2a4d5226ad28d23c6198c5ed841188422fca1e7c3f904b10f1e18e81cd0c69065e0d1946e832b2f9c0ca8a9d143a14848a7886510ba0c7c0cb8c07116a015c0a78c0317465534352932f09b22d620cbc31f0e5a2f2c8a7886510ba14840cb8c030dba467ca284197863e1b1c3ad8ba2832b05c449b8c070e5a2f9c2908535029e0ae49bd8a1d03460cd40b68197032a03041e383cf12762b7456f8ad10ca21044a31884110c2235c29c84d5253524ee060914f10c220ec02b8bf308231944208493782e2301c50e8a9d121749a458d49078666547a47ec4d5161123ee4a9915e91e71ccc2a648ef866e4c022a6c16d0a660cec955854d200922ee35285b5132d1cae32982870e55229630582f690e341144834823897201c45864789954e2f945fe8bf1180e346402b46178992068409b815686fb1e241be45af9c9a3d841068fd889cb035c9ec44d1958e14e2239c4b523c90b9639688392275012602481a922c90b0e0d482e525c5012630b831b009108fe6a08ceb01dd0126024823f008a18ac0ed82d901d60d8a125c0550b3e4e82101c2031ed638d41098f568093012411fc23f287a0cfc994836305b22d3407dcee11e6e081c78640a59d4e097c7c8826d1d3501260248871067e0b64369824a809310fc3a98049009a111498f4049814a0b0c1528049287a049c07d83a18e5a0c1a161c871088a1d4c0dd823f08e60b641b1870f035e068c26882c327920e840f08822874302940f585af08661cb489d84e509ce13b41d0830701fe04fa161c871037608fc11882c312560d8c07080a5052e4ee489d84e909da02aa438c62b03b600340f1823f0c56076c024803f20760cfc5a681fd056611cc99493111e6d20e6276830690470b0c14c91e08413080c7af8f57041e38d2101c2091c96080c722420984124caa11fc6970ea6111411f836305661d4c1b1935705b221c45a685ab0aa508fe34b833f10464ca2052c0a5064a05c48bb87530da6111c11f8838814b0294a1e88a4914f29c40658ad2914b185c7314857852e41b211fc17122ee08fc42b40a586360292437c2dd26b118869bb81da847f08fc30b8a8a814b0d7c1b186170c42111416c80a4847f0c6c4378621088a50f425a85090a72218c80a886122ee185c45382d9114a029611f8c8f06ae005400780a5012a03ba453d03306b60cac11f82f5272e003c00e812705861a944c68b1a8b9b17342b748a5867e2292437c61710de208c18d833f238a0cac452d32906bd21be411886f26d921c616c87070bd521be437831b276a2c6a437c6a50a01185e31983270ea64ed4a8d817128be147c41c88570c2e1d4c352886f180e217c592486f8ea61a9493485011635217e0969193131a0b2c423835b2066537230bc857154e299419986172a7a2a8a42bca2713e210cca778a1a9073303c50f8b1d0d4a2a7c09690070f8e40544c68bfe8a17142c4e548238a3e0c6c6fb404fa942013a404c0110042049c8314803931a) (ReplayFast.packedGroup 6 0x1206240856786764012240c4810ac3035c2abd2ab0a930cec251926489031694240867520461cc42a482a306130cec0b683088a9300442d284810cea155c2f280910e62408c19d816d2926187c14d822a890316948119560883b3b9478282011c3107ce8238ca882ab16bc5a64011802205540a7c6e905c6506434a952680230554223815503e6004436386a50dd2115ca9392a70cca19a4495832b2226053c40482cb2326107418688ec829f0c7449c40118a9231843748457254e053ca1c892b065600441658bcf083a0c348f488c514a910768808a1e8023004485f41f383e60552162c66b002500460e08011004206ec09382c483e71ba4955814f03e60aee1868b2283e71ba495592a7065607cc16582ba829f549c33580130e661ba418f86c7029e18ac2768ca912190aee8808b1c83e7549c33580130dd20cfc95581b10cd219940f9870f122e444a0f9c6e921ee549c33580130cd2199495585d50bc235a40f99113121907ce00c80110376244c04a81f282ab10740aa8480855315842b3421d8c1e0c7446341558dd2133c1718715043a07240d591d5086213ac276876b2182273c0aa82bb0552408c1834905a2624b7a240c057083a1204254850f0a721ba4a13864b10ce226c26782e30e2a22362da86fc8e2316d43748287069e0cac8f687708a1b13dc0c94481883a133c37482e30e221b2c38a888d0e6643044e782870dd24a9c19584810a1a22ee1868c0c8a1b1204606834f1022133c17187110d4a1434081815b025254cc58e488d85c6133c9c8887f92c23d6a41ec32d15410aee15d82ad0391159e2b38674906f108450b441daa5210722b6c60f0b6a1a22268c5bf0d19029e29180a6883b134420e856d2a822c5a2b6d207065615b4aa08a18883b134420e8837087a286241bc4d1083a27c402b8a1f078e289220ec837083a10f458b441d906e015c086850f163a453c430886310761ef45918b17061a05f426f8439084e2c5458c8655083920de0968777106e117c95648379c5630323bbc12d02c64714a61914e8b8b032c60044d18b8a13423a8c51b25c21c9c36381c9132e1d4417090748dfb0a1c34645c58b8a44fc970864b143e12a49c4805710ce0a1c44d8a0b0d16183c9a545c5a40e0cac970856d227e192c363831f0ea6183c58e914f10ce226c02b82870d1515b619f8163154247bc5e7812d0616117c0d8880489a313442b68b230dd20c342e289f913ee0a1c8cc94270656192c1a786318c32204440a90df1136514c45d86888b8b0c34287810d23320cac31891cd00ae09061438619048115b62e28a2502c6143c18686b902fa015c186832d050e0d3c2b688108d730cb4318c7bd1022259a2e2c4d1255a04b42e2845f181917168d6945c89a30f6422b84a909a2218481986310b8a115c1ec84a909a2218c80a87bd0a1e26341cb810d16460c3439e817907c226e2318d2ad12a628922e2c45707b212a4268886321be1ef44fe89f9061a1864a2985c50adb437c41a86190ada514a2e2c73d137115b622c94f887c7300c1f18a1c8a9b45cc11d89a887c70f8c0118b0d16120f8c205842f0ac624b4168854d13960d322a6c90b101d0f8e6018a1d07c614b619d88fb2556128cab843e38a9a102c584852d0816301c39c84bb05a219f436e832f0ada144c5ff889d21fe46e45bd880101ee218443182830dfa15d432c865f21e620d494084dd0e421ae43bb888d10fe186c2e2930507c605dc41e456d8dba2f9c0ca85210c6210949578c530d4a26bc8ba93388a9b102c584852d120a2ffa296c52d0a87069447d452d925a301c602832f0e360c34a8e4483863e47ea205c0571806102c0118b09090610c442689b70cee150c1438fbe89072c242058bff113a21b440c886121e654ec60387330d762d64aa78b1b14760b2c0468287113a219c44d886510ba12cc1e38483065a30145f9856d118a2e8c19480c1091207348f38233073a16d434689410c964a5226ac0d300d1102e2058056884705b4396851b0a5a0cec8b5854d200a126437784232465102e50e8c031612284426a8837081654ac603483796120b4441b44d580ae287426a8c02906f43ec58d44d596120b445ff914f10ce226c5078a110e5a144c5ba816d174654ac1438c0706761aeca498b59039a20dc11785b509aa43925bac023161b06c40118001163528466018a1d00ae30145848b0d061a0b445ba8b77034a3c9c21e831d14212dde603955116352dd61688287219a203c819883b255a2c6c0d2843106764ec45f980c1087a51545f34b0d96120c341688bff2246453a584c02317952c0e0968ac3850e54da417c16321dd1ee6a5892a3268918363dc882e87ab0f5430640239586008a187c1a905b60c3a561d4d717451ece2f081cd29050c3e267943f19462b0c5d7830f2666273c3d94a83850a3ee2011c023153924b639c951b1621242e8198a828047008c223890a8047008c9da83191745008e485802302e206bc21886771e7a150e58186630ca63152011ca1d1216150c0d784310cee3cf45818663125a315c0118c54960731646334543921606bc19b87330a864324a3b84ed0dde10c4811831706092bee0d7921e95bf1ba4a028d2695870b7490f4a1197ce1914aa58f3a92172a7450e8a1122ee2ffc508817112152a4e18c93b4942323945084a8da4f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ee3638ba52a9a194c143850f17d22c740b1883d0f461eec423889502f649fc22e427f836a0d14396831f02da32a44b291c8836f0bcc3638521255e18dc7fd86252282174438941b5836a00440db8a2704fe194c85e89f084ff287c0dbc345036a004422b831f0f860cbc32989f7036e2ddc3bb80f715ee12241669364836f0d140da80110f860c7c3df41b580220d1418f8b0d0d8e115c0da8a1f065e0a1c3298e6f10c221b44338a0b21e6206444d8b7728560d4450086d905961bf42da85bf0e26132c50b41b580220d1418f8b0d0e72143c086832f050e194c3df8e6f01ee218443186e30dc21f9c87990150eca0e5c3918365115a06d40db827e8f7f194c143832f068a12bc39c850f08ae2e944b1895f16ee2d6c16687bf06a12dde36382e1039a30ec2ce93f716eb021c8f34b0d981e289c2878e6f10c640541cb836f10da2064430883b021a0a1c18f86c7175a1d6c5f8925917ca1a8c5b182cd1c5e0d44094832b24ca030406b945517f91f0e3e18a2694ab047c52a415d827201ec0ae42f38e5a1b9c14c82f294ab0ca40eb82c894230ca46944a0f8b7e471a4fbcb050eee2e923e1cc0f0eee2c92040c71b0f761f0c04049ef89ea13dc8d849cf839a34f415fc9ef057d1d262878748936f515c8e0498da2821c4a3a4c749232e2632456ce6f10c6405425488ad223211724d4cb4f1e4d233618e8b0490b7194c85e4081a1e623340408764909706f40dd822a907b0cc423c8477030e057ca1547bf9386203c40887230e4243cc80a911b0dc6488a2e2c287065e18eca78834e868b0d1400885c518361efc02b82870ca606ac21887c18cee3c223dfc5c5068a289402b843117f610f45f78d1908862f8a1a2c5c50b420d123a2c72b00ad1686186871b0c76015a1a2c011067e16840c1833d068a06ac78843458022015c1a28a268b43168421e8057164a2fc4143843122de18648408bfc8b43115c218843d144e110c3c4434582c614ac18680110a1e112c08684af182a2a84096817d0d4a1aac359898312fe1eec3df87c10f86450c425889b119a2c3c0a483970c8e0b2c1a282cd00d60dbc5b1924717ca0e941d488530d1a168442d45c580221714186830b183630342548e6f10c2218c87990150e8a20f459190bd12cf194c02b483d833a0b8c2a247458a1e015c4bb897b144a0cbc32992230eca1b8c3708723223517162e2883d0e8923ae25490bd1cde54e4430826d262520f619f833d107a0cc47ea831d11d618045d548eba97e233c606483d981e015c1e38c1a8e8b17142878057163a2c9425489b68bdf0cbc59245c58b8a133c2f7813727b20674171816f1a82033c06b942f02ba004c8bd8f270aba15940dd831d0bd223aa2e2c0570b8a20f43a2850f021a12bc8e689671cde218443190f321be26a460d89b7850e0cbca9c49a98e8e18642098bf092cf30345f48c0f065e0902485c31d175517162e2850f0e8a05f4086883d944a289c50f832f2a411d163dd87bd21e6218c7378c0d0826303a31dc653065e39a22e2c05709c205b428785c5084e143c31d84e109be289c94b8a1e8c77138428784af107a55d4195874517ea18ec607483d825242dc16582e126ca2e345fa8c0f0cc60cbc4e14745850e54e231dc6511cd1171635285c511961d1460685011449171688f884f1cde263450f45a38eda0cac2e242c5850e0a0c5ca422d86524e8a008c2c5002208b40d58cfc802300442d1862b861a305a314c4c9035639822d1c90b045a0b1422381ab00ae0a1c18e8efe8a9b18ec31444e9861a2c420f9c2d706521c9c49594b30c6618ac27481f322161534a1342c5858a0c34185890b002220f4116850f08ae302c4b889750b462c8460b84a910c2218c4328163065a0b5c81987bd1052156c98d8bf9090e109c3208bed16be10b45f0843306e2503402b493984b2094405682f521f205ea320c2df039a02340d691e703c23fe412c8251015a08ec0bd94d50c810b5e3609438858b20f4008850f08ae302c2d18b2109522184431832d20661ef4a9c9101050608b40a080110a1e058c226931b123e05fc084811112e625bc16b8133219d0ae615c82c52459244e2aa85d92905242e0088ba8907b553c116c0111446242c116801116420cb441e92ad28ba0c2c3e38c17202a445c352898c9217150c1164483a556242c2b3422d8022288c116801112250ae63998482845b0cec1168011144508b6086822d0022115c15c833f0a1e1ccc0b695552926302c29c886110ca20ec8a1893902924d9403589750596154411885d90da924e6094848724ca030406b8bf9247e10fc5f6422d845a004449c4941865a2c8249cca231227302c3bb8b20890346d478643058a1e459c8688396845b05b419d87330902004419f9493045a244c18285690a92038411881fd16bd244e175822308210c1624083050aae4aac06b890b8dde408a116c33b02da1ccc19f80110902524c11682eb0822242c2b480e10a91242e240833b02da1ccc19f8011292608b41758411060a242c81186ef254d242e06b80ed276108b60f8822d16bd0c1619d816d0e66524c18285e506120a6c15188ea8ac34ee411544818ac21204008890b11da03942b4490b921615262a4912e9217004424088ed8b4a4f3482948c7a41e189c8b9473180d242122f2c31d2ac116be74f8fa71f15) (ReplayFast.packedGroup 6 0x19762278b692099185e0089529180d01e603c80112a52185c39c939d0152301a1ebc137033a05ac299816d0e5a1394a7f84ff13aa0f5a054c72d02da0c7c65485330a3e05b4227872d09fe0e64a04804b0d8a130418f82f3255e047498f904b16d245042b788930b9e009438980a9053e0e8230bd5290022185c60384c10d9a136c6078629944e306c8a7886d10320c345d6847d16c60b34585447d8bc20b8423e87128c2f0044a94807912aa301c26084db0c2e2fc41e8ca271836015c8a7830d10c61ef441a90df07a1185ea948c0e8a4309bc7c244db826e0674091952487a3514c352861907a21d1a212c30d28a50f4e186861913720f46a7c91cd06de40221c0c2cd16b50dde1c08470826b18643454079934e01e2062c53302da0dda03cc011026a0f64a9480c5215640bc0b685330d9a1c7c1bf836f181e14244c08425058a289c5f28bfd16c601c403c42c58d9a14741c284c1089e178417092e90e2613fc1e89140826b004409a852107b214cca9f816d0e5a031422786c528120ffc9574135aa522eb4213813502e70c3460d41358cee2ff402b8655063a3f72067c0bd019e0f4c11c9012818b06546314011858a05cc274830d026a031400884db03060cc430b865d035618a419f951b17320a0c908465d835613248df81ab18e610c431ac6532319185e0b984e9061a185ca8d86348c2f136c30b80c5067e288c2a88d5a8c2f136c0b984e903da073409a833103060314008833f144625cc4b78057067a293c0968803050e3d3c37186e122ae41fc2c1872310ed17e6069845c89b705cc274830d02e6031426d951b182d136e0b98011026a03145908057034a10c414386530f810b1626d861702e6111c09a833102c603142fc82c50f9a0d3c244880f21e618dea1580568bf305cc0d59445020617e230bc4db018a2c840b78173018a4f64069897108bb06ac09b816b0862004c22e44db89b6111c0b944db826a05cc062861714b20cbc143843114924f7c26d4617821a17e62e2805688bb45ec012811f0c2d08b6276914882e7117409a8e6f10c240cc2fc830d018a0cbc116863712e625bc59081730ab610cc5fc4637818a015c42d8b20845b17e432e863706161b4411680fd8e5a05b465484e5002603f2116c6d1026a17e422e865d065e18dc3968e6f10c243cc062822d00ae2fb4329922311fe13945fc46d18bf2117432e86370da239bc431901506160314511810d0a021a943ad8bed238211145f046d1826a17e422e865d065e18dc3968e6f10ce226c43190150f7a0c34062850f045a25cc4b78a2300ae2fb40b98f13072e0a1c329927e8cbb03145d44637861a18d60628c16857f0afc160461d8da227322fcc45d026a39bc431901509520314287832f2a72440414382830596015c5af8ba9063a073431a844517da2f844db89a088bb03146054135818a004460c40fd82de06740b6813702d653fc84289d70049032611d8250818b04d4223813501fa18dc22e86f701920c343a4833102c6143c60690bd1cde2ec42fc897712f62184390843f20664c4c5f7931b026604c4062837588662fea062ce6f10c620d4287865d018a22b4088817724560dd442140c98e920cc433e850f019223ac2fac6371819032619881630a52143c225860111561c6c359912b12be258c0ea88d311b21ef486f87a5217605f496a809d0bea247c088810907be187406483cd110d1d2631b82bb065e18dc59182e3163a12a487191610d4a4d3a37bc0fd08ba04d40088637088e306c59286f7181e2d8c312893a8def0c346078e6f10c2218c81987bd089a040c1b681290c4a4c6a32fc2cd16c1195e196893a8c830c744e74637975e1b1c18f86970ea5117609a844708b905ce737886121e6143c27081730eca1d8c32c865f0dc222b226dd183135d11f637587b288bb03f422e84e509b6004c0ce8137099e0b8c7ad952508fa510408192591295136e00984cf05c625447ad447d8026133c171887e88bb10fc09a40fd826a111c07e4345859a454207ec0fd026a06d619f86c72a7a4ae40f44179865e198c0da89ae81fb04d4008834508ae05e45128a1f065e0c3487185b30d4a0a0c50080fd141505e62878457095e05e4606832f1cde140443686a510321174a9c835121060b3407e8b6088bb0a0c5b080fd175505e6257810d0cfa143c186871b0e921aac22e93c510c2218c87987bd202a437c0bc8397135a0f841b2843f129e0cbc8b087650dc6196423e445d861a1d24352810d08ae0cbc5d280fd16b60a0c16684db0912230a07ec31d0bc20b8407e43458a1e306c6078a27061a12a49e2810d10c61ef480a90df239a05e41cb874707c210fc5f840fd839a34f411982c9010e03f209ac135227e0d1209ac13500ad09fe13687a2836b195c3b2413584fe04d473788671136218487981b505c60d1436384cf002211745d686c72a9a0cfc312831f067a4f0c1798e6f10ca20a443187bd10c240cc254850f164a26145f881630ab64c6c3208bfd090e2d8c2168a0f17c918961968b2488bb194ca1586d9111a1c4a13fc1b5068a1cb418f816d195205ee9ec8a05239104d61a281b5002209fc19f833d181e194c143832f063e0b8c363845702f6040c1648ba52a9a4b647628177163a1e8c44a845d2856236485d900702521bdc09a445d899e1b6438985b50d19)) (q (ReplayFast.packedGroup 6 0x2ea4069c33b0e6605b4aaa892b063a1794229823904760a5c14c93b901a5029e0408019065600441f1897512e238dc60b830d0322029c5d4419180320cac00883e312ea25c471b8c17061a1ccc0b69493050609a41318b5f175205b4399831d0bca114c74c8eeb04760a6407080d282ab00645118019238a2c82069d555082217642e6408180ae055404080d300f105560aa8081032213940ce86348323006460c4155810201e4aa7805701a7004400c840b142618ac28480d302c6065209fc383039a023481f40d380322c82053c31d1f51020600c8a2300f202048a78861206600649568b208103004400c840b287a020403c80a70032298452f8a59050e2572053c019229e21848798c1900ae104c60b40a186523fe455f40818e6623ec95585570ace1bbc06980d701c2408cab085e506120a6c151820923ce2d3203ccc0b00330064223801900f21b3484581252452145c2639041088610f407580ed244221c498f870f05c20ab412c84e902a901e600c913f003201e400880a7163604fc4e5931502c6301402b8c070a2a5544467808102fa0b2c144810301422d6209fc9cb235a1ba4399876b0c96301402b8287069e18c421e8be6814f00440538c0500ae2c0c50e40a780f2004458d4019803206d400c80790022029c09f8191036e07541cc8103142609fc02b833102c614245d88719072a23441cc81251426130475d94090a3e1b1c19f81e906521d5c55f931f16d2189c46f8a0105e63fe48a082890b9e4c241a8427f96c6289c16693a683ab284c2f7805713e22bdc8a78289059a43f20dbc1d5065a47141708399024a284c2608ebb2812147c36388df14164abc0db862716d24ac44c641d58bde2c941cc82e128120dbc0928a1309823aec28f85090d8e245c4f881b7096a453c95792b1162e218c3078713106a1b64a7b93688323029c09f8b1b00ae4c54284853b10c240cc879931b180e1224615413f8dd21c9c09f839921420ab48b4413f9b0a481c19580a71636471450e40a7814e2ffc58e94c11426064409f8a1f02c604b45c690b083232c740c882e1067e284c0d8833d224d06463a28c0e814f1c9c5ff839922d20ab4851402184fe4c4a00cc0a70d9a01e40c880190042048c17190ab268607542229045059223344858601169d075600c90ab03aa2c72137c2e30d9a09ba0eac9550cfa17d4a6081630a56303c4af896317d21c6c0ea912b11a6236486f90bb135a4c6c1ef84e28043029c03c81910032004401082bb07a61b3426086010c510aee15d8b2300320e0459289f11232245435b4381803217ba010c079014e064400c8b1d117600841c086d9255204fa1c0d4c102c642cc010413f8702287a010cc0d181e287c38d86c2803324ac37485310982113c36690a30e1a0b8c2ea890d0032008409f891107a319aca9342f1a0e6009411c861e832b0cb48704191814e1b341788195014e01e41ff819107a20f4e512839518350f463008a270c020c3428484c1229e218c1e887bd17e243b42264191964627c402b8509061a1b34260914f10c61ef40c8886d1032437c41a84b502a60f4c9c98af725521bac373891b122e09ec58b43ff80f2065405383ff12a6363a1ffcb230d9a0ffc16589f1229e21b440c86d721990ffe26086e90e2627c402b830d229e219c44d886d10321c420cac0a70d9a06541788c0d00ae2c0c50f42f185c609be85b83fe832b01e458e40a7802201e423e8153067e136ca93892b0cd62ffc0ca826f10d206c44e580a684df0654284892111aa26ea053c3d90a46549c33586e90e661db469d8f27114a0bc477c80a709fe3a4c3038015246a09bc77944db97fe22fc58d447d88fa301418682e309b62cfc62f8c65065a1ae422687a90506040c5c289bd1775136e58d8bff078e301223eca1d180a0c3402b8563050e0d3c40788172066447c956914f167911de1388f0887ff1b34091934305c642ac86c8f590e1d09ee22783850a3a05ee80f952e818b1bac8a0901f24e101e60088079018a1a7c223875d02f6015c2998447098e1a7c28b816d134e19740d28443086219dc3669139048e19c20bdc5a11809031603c801102f6031405484db04f60b161868a2484f709ec26086cd09b60cbc512871b0b6618ec1418057140211f4505427b89b6287a0c8c4ed02c22c1a062c01100f205ec0c880c506160b14491827a858b0c34841914f10c243cc16286cd098211f495486d90c6d0b1632f914f10da20648a88b60818b05ec06280a9924602a2062c17b0d9a12d428484c1018a0cbc88e9539059a0a1c5b0805708fa2eaa062d14f10da206443090f3096a05ec0628345124e249445040c58d9a130417080c5058a178438986d922c20cac1a6d26501ca3fda162c41300ad031625192a881531b14062837f01510646008807902f60644185830d1392303413dc6cd02da113c299872d0152147ca0483ff200506460bd86cd02da1304227853312ca0cbc1628be90152144c606871b0482015c5d2831d08fa2d6ca4c82831eea40d477f8fa504f6064474f42c592c2259436684c1225a040c2e28057240a0b1460683810e36439c1a6848908ee472a30bc66311fe55a20bdc6170e5a05b418f8ca902f62ffc50e914f10da20645d18b77068a2d6230bc18312ae25646028bff12b653ac50e407980f2185c368c1a52081) (q (ReplayFast.packedGroup 6 0x477c8ac919102d624bc498815502d248dc28e819305420a6c14e80db2826436a162ccf1081505ce0bf954f02da05fc09b833f02de05cc396831f142632a40ce84e529fe05ac009802522f6047c04591df03d2013e18f92eb210a075c027417382e606744d4427985be30ea10ec0a7181d05fe505807902fe1b7410e8279057646244304279814e05fc10e807911b633d210ec2c500f205fc15d886121e61b744d780570866286a0bfc17f144e08741908079014e0cfc13c81b108f50c864f8827980f2006416282bb10ca21b4433885d1032226c471832108a60a5c0b687330676524cab08239195209e41658373206109e614388e309660c84229829702da1ccc19d94932ac208e4654835104f207349dc822f0b6a1c0482f868c84f30a1c19f82eb14023dcc2de82790df90dce0e68560858b029c50f421d814e0cfc0bf867d043a289c18e820b036244344fe417f82fe087603c80a7067e027e0c1809e82ff05fc10e89ff03e627e210ec05706421cb40b68ca9043a289a120c28307bd05fe1628a2702fe27e4105c5572556159c2f280d70dde08ec33a417f93e21ccc18e8019067e05b419d949301a6100c1758f9d06e63f1a053c07900320cfc053820b109a0f8c8b1820b014e006403c833f02fe21341f183e908a213a412044518a361cb419f884d06424bac228875484830fa4105872b09c501ce039824089c70cfc0bf80790416146c42683e909c613a433e8019063e13ec2218a170faa4f9a27dc33f00f2082c4268a2689c701e41f480a700320cfc105817f109a0f8c975913d08a31a9422844db8a1e144c5f3447d859e47aa228c44309f5082e221807907d2082c228832f050e473c58a445d85322842228c17f230a01e41f4952b08a254621f4c3e900ad11461f4807921d6015a211c5bb08a10fa6496817e841705fc28d91d5088e082c0bf8019014e102c4f895590849082e0d2817f07d205fc2188443014e111c03c843d17e21e24211820b148111062ce8c3a884b143c26d8078884727e42118a5c843b0cec15c41b58e722c420bfc17f036a0cc40788079014e006419f884d07c6087451241b5888210940bf8079036a4754221845d166e43ac5a3445d89da53fc0b7897908b9110621281b508fa05fa0dac42502fe01e436e8431087e2fec5f781b508822f8a23ec07900ae54ac512442580f205fc0538019061a111c293840a848312b42dd928304810876624807882ff01e40bf821d084905fe212816302fe11f419691e9030e1f248a18a2500f212b408694fc884b05fc60d8543164505fe271817f00f2087619f884c82ff138c23e830d00f212b40b186af2186042408883970a1e238446e832d043a1ae402b817f15860a1c099834f2866204406190df0ef210943cc80b0843b00640b180790d5e0c341968f2508060e5c287842f1436156c3e387bd21be05fc008821d141513ee50b92151431138e271847d072e13eca98843d0356111c03c86af162e015c21288cb1192213c42e950d2152040ca228af689f7150c4f844e388fa0e5c5138b2513024f640b785f889b7043416890d309124b0223ec0a70032111c205434b850e50ac197834a88a319443468895107643cc8a240a7a87a029a105c787149500de01b820a855b13ec15640778d9601da226c3290c3910ee2b9845088070cfc2a843ff8a3201e21efcffd00f10f568dc807886131ccc18443d38056100a1d7c3e108750e6639a8d5c872f3fc403c43958a1e0e5a1c3c06327f10e0e2bc8f5c8703008c55742bb913a01e200cc6f30031041633486650cd6004c2b740f1861a1c6c28a80790662493c46990df0e8e0aec29581630dba0c0423f87a507be236485d81890f7a05f401780990d8603c486a810485f70b646b642f38aaa16a215dc51522550ab6279890880231d0c00840a7814e4102151c32f0c49029e22380a684ff3a9c1328fa8814f06ac05342418b7612dc1d741b7a64244ba053c1a500f2015c21e80a700ae0694186824113e206dc50c424180ae2c0c03c82d1061a145458b8619050e433440887bd21be514c3a386a52aae1cf2053cb2323d220bc512407980f2029a104c2fb09fd06d63318ba7135d01e60da86d100f106d603c851723aa00640da8b2100320cb40b1833f00f2111c25e8ebb0a2e25c402b8a23050e4dd4a8087cd0596154427486d3299e13640e68a1124524abc09282990c4e4c7c2e99170836b01e422381b5003218ac03c843102c6006402b8a4717f106d603c8019168a2d244a0843d061a06d459d41e7824a0e1a0dbc32d036b0a1c28a8241069e138440887bd21be05f4888945283234a8c45a4155833a04dc0b58fff0986048c8d481b5054248da040c66704760f5203cc191014e01e40aa8081142604fc00c8b21182e195c5af413f8246130c16f813e832302040c880a700321d740a981b683ab097c7c941b7898605b409b816f033a05aca7f9159295a25c401241918032064460c41b5826e06740b581e68323553c04040a78032004460140818032288c0538081002200641f1851f0da64abc319815580322ea2053c0a700f2006460b801900220c3460c897312de2282053c0790032029c4a08154814f020449580a700f21424008801907c61ccc19d816d2aaa38dc0c881b50c5654e20dac4b5144506461418733067605b4a49801916be) (ReplayFast.packedGroup 6 0xb440a0833f05d62d8489382830f6a391c7b98be304ee175c74e80e103f903f603982bb10da2064000807905a20d4c87f832b00160504053833f04d2098c1438057026203f209fc06b010e01f40a6813b025222f2099c5b502d21b64a264131863a1ccc02781b11d1e4fcc77540fd80e60aec4368819000201e4168835321fe098c195800b0282006419f82eb063a1ccca5c8f7e80e7002c000807905a205040538019181a0c74186807301fa013c10540fd867e06c407e4073867e0bac7e4404f8e660cec0b6949301a5002e000807905a2002c186938f02660aec43090f3183633d44d78c888017000403c82d100160aec87f886d10320d4c135826904c60c74008cfdd03be3a9a005c0a7000201e41688c0f234e3032000c04f003205fc0988a130816002c03c8001057621b440c88612066015c51d832d02c6061c243855b10ca20a4431901500222e84213842d173e534c5ce4011809e00640bf81311426102c000800b00f2058c28482bb10c240cc02b8195061601cc16f832d030e1224432885d10c640543de84b3039a03c432081c1011a06b48f3823303c2006c2da8ff90df2096435280ad002209e2098c001001601e40b1850905762184819804f00ae065418583c7050e05fc03982df065a247c060855b10c640543de84b3003225f44bc8bfb1756023409f81cd035a479c7d7840b04660afc49c806703c20a642a685872816539caae4073809e002c00082bb10da206419680792302058c4309033030e121c2ad88651052218c80a817f0032015c5ab8a3b078e2d84509842708162d54a69842d16a5013e027800105762184819800b065a058c0c3855b125601cc064c433174101ce0bf808d05be212c24480010576219442e8079096607340d691e7122608cc0f085b50df21a940e6831d1a7a0a6496280c90add013e00082bb10da206400580792302218481981630ab610cc5ab400b8016013c1978079009e000415d886121e6259caaf404f8262013c3128b0500e60cac02b828702e60c7c0bf82df00020aec433889b039a05e41a0808d046641c42da8a0d1d3d05e603981cd00ae0a1c0bf82df00020aec433889b011a08cc83885b5141a3a720b9c05702fe0b7c00082bb10ce226c03c804f00322c8c80292a70c96128ca5a8b150126406c4358103058904c600082bb00f205fc03982df10c6405428484b3009e00640988a13063e102c48d8917164a015c58282d7050e0734320808d035a08cc2d58ff904b2094417a80eb1e0104c600082bb10da2064027805716460a1c186834e80e7000415d886d103221848798079009e01cc197955f0ca6391c57f4073809e2c9402b87330002013c03c86bb15ed002e098804f065e002c039875d160a0cfc19e831f039a3cac3198114826304c40054169a89617640828772826301cc0278b2503e62c12039c17f05be000415d8863202a01e4027801916462c1418e81cd027e244c350950f1635002e0058001057621b440c8079009e0cbc7238af68017013c592800b009e0cfc1868b2303e607a2008c1032841002e027800104822bda000c17f001605a4008807300f2029c00080a71749000618f833f0002023416f81cd0456212c11985ab01e225947fc811581d60962078c6c108b90046005816902fe03c4509816300f21b7405380110f9e3c82078c00b02d201ce0788130801701cc0bf800b02d20874053832d02660b7c509830b00320b5c08a840b011a05cc1a3896512c22e9426c81cd035a2fa411985ab1ff2094411d856f0ba611342c58bdd05ea47620b9c0a702d2002c10e807302fe0cb409982d706162e9404682df039a06b4425823323ce16ac00d8ff904a2096411d856f089a0bd40758f14822b002c10e80a7022a04ce1868131814e3032039c21d02d2002c186817f014e0cfc60681e9142607cc008c0a700f20cb40b18019171a102c2568b5b08fa015a005c00b02d208740bf8a1300220b7c0f680a7065a058c03c895f12c62ffc287817300ae0a1c35c87cd069e50cc0be8129090e122409881331026030c081811110ba20a448e877517ba1e2c0394173814e04560f98ba48023029c0b1807929b60cb45ad8bff050612b41a4847d01963c8402b400b82fe029c0058169181a058c053807900320a0c5d28b5b039a0b7c046813f04662ffc25686af2186040c18e90288017029c03c81690a56058c196895f12c6303428a89c52a6645741a780c3018e11e423f84890262203c40888130f7a405486f885d02fa191c017800b0eea1eb440e81150d5e52ec00886f908b61c742b98ce5075d05a6053804f1639055622c840a81fb407458e404f82fe05cc027832f00f20aec43090f324f601e436e89af2856055402b80fd09ca2e8207ec31f01f905562728bfa809f05cc027817e8117004c06b892b1299013e0b7816d026e029c03c819d02d61394a7f80130116536c027408b85be0234045884b0049013e9ec80c1014e0cbc03c833f009e07a45a681692106203c882404f89ca004c0b694ff033a04dc0b5816f065e0c740aa817914261cb4654802522f6047c8ef804e82f30c349ec80c100f2029c0b491b71721055618e80790dba0d2c0aa80fd00ad055603c93d901821394009819d014e0cbc0b4880f220a05545c883ff170505a641d90f302f2493c2728c5a82ab130c09b812302ae)))) (q (q (ReplayFast.packedGroup 6 0x2dc57c879883b70bdc7ea41c59c9a3ea47b08205005600441ec8fdb0cf21f643ce81c5016e39f20e2c01107b23ea47ed8f610afe393401582050cf21f6c3c28ecb1fba033406f8ea704be42647c941b7869a3e4a066c0bd002300440db803f019a164c7d481df0696076c0e28fdc83bf00440db80cd1f52091411541cb83b6071610c81de836f3d847d4801101d239f401881b707820c347ec41b79ec2004406680e91cfa00c44b48fd7015f0a6c0e540458056335c1e940119c9a3ea40228e7d036e00441d180af043903f6a1e92d8815f03347d486971e720c7a008ce4d1f52011473e8029019a06dc2c990451fae00447ec94ed0aee0c2c3cc80af069609e47ee40af848a02bc04d8f9280233ea406680110a6a1a5c79c84491f2609847ee90750836086c0f440459f5206dc05f8f93019a0934022926f01f906de7d48e4d1ec208140db83a3038a39f419487d9283d071672681b71f520e8c7b08205005607143ec8791069d06de06681b71cfa39347d48f61040a00ac1b981c4836f09d406f8ea7036e0d247ec41b79f5206dc12481d48527099475340cd819a06ce1498e4c81eb1a5407a40cd836639f47ed8fa9072e03341d182bb1fae0ee410ecfd904260d4c1a08ea6819b06cc73e8fdb019a08721cbce7d00523f6c7d48f61040a50541b9c7d90f3a41f4753835381ca3c9a1a7ca3104d50d3612d8f8486971a4c96543499ec239340298fa9040a3f5ca768d36836f161c34b86432596180c0db8fdc865300a41944341805241f4a638a3086531e743c880af0643001403a422b9f2608ac13282611f0a0a0c7ee431f860a3e4a186c29b07050c2e109887d0f1e50d403a8a311fba015475391331f090c1612d8f8504be16ac10d82c5a0a23a9a15dc03307c20ebc81e80b683973d842c2803303950a6e3ec879d20fa08aa149c0ed1e4d0a0e10c8c8a81eb169411390e8819b0d9401480110a6a15f41f080b70f321e543cf881f0f1e1e843c28bf7110a1fec7ec8e6f1fba218434a90330892101420d8ea700a6026412f80cd1f2609941348f851faa25b417a8fc91f86083c0dc89b10eea03d48f74279842609847c98603075215dca1a887b11021f4c3c8838329963d847538245210d09d62c892be84d73a9c06e8f2682f309b47ee4011953e111c0088fa90862038c753817903a9004622180111cfa06ce0758f2682f309941368f8524123f72008c1791f5200447268029015a3ea413580e5208209d40da824529b23d847eb820503661f643ce80af000a34dc1b88add050e0e0213acacb050e0a1455594a914fd09ae2188fa91b8a371c75380ef0a7e22941348fd484832b140658a6a802300447c941b5815a3f6c12c83e1043905e60da81788457038c753421da08a3f5a0f4c5211d4d077e1338f8483a3146ca3c41938ca6064a0e7c6530caa31720dbc2751f2506565358a6906e229ba0c9caef0caa2b62008c25b04be0984008416982d231120bfcab50d5e0e020bcc64502f23f6a0bec51125a905e6548932d1621054e0a98baa82e72b9ca748ac882d30a4c6144153978218645da414d9a2e12f428b84d2827f07e47a4413380022d42098c3330c0a2aa2097c62d2381043e0568660820f06bc70040fd84be3a9a07bc6530cc630d2064c00d039e2dd2053c001179501e60008bc6803300045ea400b942a0006000800b021e029a005c01900162c1200cc0a701921ccc19d816d2926054c005800100f20b440a0801901ee0c7cab0933b0e060f8c0bc936481ef05b419d87332aaa0aec436881910ca450c42e800b000201e425d82d1028200648418bab06a609041cb893d050e2d341f18057027e104409986ed0532041a064c2bb10c243cc005807900020b448e883d5050e2eb402b86dd135e0322053c0a7174a002e00580f702d203f402b828700f2000416882bb10da20641a8832b029a218c80a88650a1205040538019067e04c41f19365021a474c1ca8129025e11cc94e85bb02e606c457b81cd1a6e3b52098c3292786015c3938abf0c1e18e43138131123645cc3c087708263248c0984169801603dc07e8329000201e41688141014e00644b2896100ae053458e833b0bca114c11c829702620f8c08684250d4a55345f4882717ba10b45fa816902f304a40b9d57122bd05a632a80a700f2000408682d1104e2f740a68b1d050e25844b29167060a1ec43db836f1076226ca2a868d238603042da8b5b24ca4ee49d7413185ae1c9c194844f0da6147c55f80a12a9a18e43778130829b000492f8078826306dca5340fd8e4e0ca40008141003237cc8b486a5084a0f8a07bc00b01fa0aec43090f3000201e41688141014e006407b8057287a54ec14383e30f860f549b2832b02520d3207bc72d0652000415d8863202a2194284807905a2050400c8633157e0f8c9b2810d084a1ac48e98395025212240978473075200b407b832b065e0d3431240f7857621b440c800100f20b441ea8e4700ea1e4c406943501ee11145f240fd80160ca4000807905a20504053801926f2303c67a872d00ae18cc55f83e3021a1094352954d17d203f44699015238252f207ec9af1e4101ce0e683290881013e0e889128017002c0008079003201cc28482bb10c221b4819881901fa0c2c18692ad0e662c8c19d85e502da082c229823b29260a64027897912fa) (ReplayFast.packedGroup 6 0x6e11181c51c9a006c7ec8fa9006e06047ee86830426004400081b384c23e4c0f481b31ec107167d48ea702f23ea47538223006e17f42d68269043219ca00dc2230b56006c0e29051047b088c10d821f20e107167ee81c51d4d006e01b801b043e0d6c19b87f484473e147d48329044608ae349803684473e147d483291f0a09fc7d482632ac6086619b8fd483d309149e0401b9702006c2d590930b0e17a426581bd0bfa2b04a1891412a25077e30182450b2618820dbc53105ed06ce2bc81b2836b106430541558456360a06dc639118d00de01b80111fb6000406d81551f5206dc0f6821b04323f64726868503be09d473e828b0fda1fac3c7879703023a9c441802929963d341d181b483bf055401b81b71f52085c7ee81df06c609b40728ea683bf05540db81cd0022076e0008b9a838b09b47d4415581b600dc0db81c503b616b40aa909711de220a0aac1551ec1076e0e281b71f523f740ed825904da3a9c06e94a883b700dc06d8fa91fba09b40ef41c5836e07b47b08fdb01b600dc0e285ad02aa425c91a81810aae014402f8e4d015e050411e415583da3f6c7d4857f0022000433e87e102a9071600880011f522e6c12c8fdd04da09aa0dbcfa9006e35a47ee826d012d05560d98e4c81b73e4c01b8fa904c23f740ea81811d4d03366b48fdc814b02942d74037806e07b47ed8f8503d23ea40db80cd1cfa07147ec85730d0a099475380db02aa076a0e2cfa904ca3a9c06d822506b6099c7ee85a5066e1a5484b40db9f52096411140cd9f523e1406682651d4e0a0c7d48f8501b608ba066cfa91fb6033433e86811fba169406c827e819b3ea40f682651d4e03347b081c51c9a08a494c40cd844a03320dbc1b71f51076e6e38dc51c9a00a412583a329da410c822851d07de076a0dac3d9036907560ea8fa88507090c111d285065107a6008800103d200dca4a8b9a83d33ea47c2826504d507162bf8011000206ca0aac223253103d625888c481671c9c9d140af805635e437f40379f0a02bc01b8fd9016603d206dc26501b63a9a07acfa903f63f6c3428935002200045b789330ae6393407a8b4d04ce3f740aa8e7d04aa00a4304826504963a9ca7685992ac645cc864415583f607a207ace4d1fb615cc7d48685038900de7c280af1f523f6c0088001006e05541418e4d063e03d45b782dd25320a4a07ac68101ea3f7218fc2831c9a3ea400880af006e2d340748258850702bc0088fa9006e3f6c14182671fba0c141d183b91fae0d0473e831f104a0eba1a0c03703d307a45a642839f52004401b8b4d04a2099c7ee85a501b20a4a0aac155293e39320aac5ed07463ea4008803702aa0a0c194c2671fb9055602a8fdb1ec200ac6a786fe806f07bc0fc81f71ec239347e482b305620a747ef8ec71f861a740aa86f306520e8c1df80371fad05567638fdf0bda0efc1e18fd708e20552057cfa91fb619f405786f306823f642cf857303f609942e18ea710f21f740718fa903f6167c64f8e4c86833ea413386951fb90ca66e38dc503de07e40fb8f611c9a3f24171803f0e161c1404a806180ba0182057c0b30cfa02bc7ec8fa903f6393402a801100020a2c3f6877b2419071600880011ec206ce0158890815f3ea47ed8011000206cc0578e4d016707147d440af969a19f402a82671fba0a2c3f690370dfe3d8405980af1cfa07a612181e883673ea40fc81b2863f0154a57430d89d64aca185cb6f00022a12182c58d20a90b1635e810485571824961429baa2e2aca141c58d20a509e629986e4816f49440cd40b38b4a16342f540038166000c05b422b80b232ea10ecdc31b76116468141cb87460e32066c0dd06c502be1d18400812f35047534011802203347d4822b012e00442c980cd007e3ea41308f93048a072a008c09700220ff473e83f71fae00cc05780cc812f3ea404b80cd043a08ae7ee8283045508767ed8011019a08740748e7d1fb20f6421d888f0f3a00441ec80e31d4e026405942758486426210ecfa9019a025c113858d00220874115c1c51f0908761e085ab087e17a207ac3c101e9025e7ed8fa91ec200441ec821d1cfa096401882751f0a08ac7ec8685040e0e0c81c87d90be617dc3ce8fdd1f2602d404b864884eb00c47d480cd03de0a6c33c422b8442033210ec0e9019907160718292819b03340e28e4d1f5200441ec83f707fa3f5c73e802d016e1e6440f8bf71fb208747c282671fba08ac18f421d8d2e0fdc7eb81bb07b216ac10d8b1f21260e8c2108379002616041828fdf1f26180c88940cd838a39347d4801107b23f6c0668e7d005202dc3cc879f0f3a21f440f878f0f0a1fc413a821d1f2509d62fb83051fb21a143f2421d87b208747ee8dc51b8e08ac7ec86850ae6084c5fb941105163f5c2e183ef07ea09d47c281db84c6076a13ac1811d4e26c4168854f1f9108ae34a85a501b23a9c15585a50b1a482410d84210bd108767658267087615f42bd8f851fb23f5c7ef85ab043601341dc95030d9a4bd20efc8891d4d03367ed81c51c9a3ea400883d907f23f5c2be80cd03be3f64342821329da2fac5fb41df9f523f6c0ef8fdd18f6086c7c2909903d3096c7c941df87f23f5c2be83d91d96222c40f826717ee3e147ec85ab043631ec1218f9304be0b120e2ce4d1f5200441ec8f61005608140e283fd1cfa)) (q (ReplayFast.packedGroup 6 0x450c3de886121e612a422585090a4a20c47898033013a02c43cc8795103e0f341bc864d253e1a1c24483a90291002e00c954f001500660508019011602dc00580cf023210dc01e408b816e002c06780a1014e022c1ec803d8a3e00f4227819d011e046c18d408b80021d74045811f13160382053c0cf0eba02840058001014e267c4cc84e5131e10e46bb898a816f033c0b6875d001604dc0508001016e07042b281bf0ad6264c0ce84e523be45fc4c7867b056a198c13582e307422674a2d899e823f4bac0ed4119814200043ae8945014d033e00584e5001602842848001019e263c4c3853727b2218406088f0819f1d7405bc00b09ca002c0678013016e000428480a117a21b745e283b51791029e045800b014e03860b68137033a05ac8ac94ff02de0092053c0a1019e00045ea80a10002029c5e980a1001600045dc80e0814f028405340e1a37a0cac12540cf80160b8c267808b1eb502de04791df099a04dc0ce816b2032047c08c80b7019d034e0e081bb0581033e012836b09a9031629b85bf1a2902de2998d410a1a5262050c19f001501e62dd90e4801702dc226800b02da09ac3968ca900f20cec15c953f08ba5534ab0823b0472114c14b949305ae239429980011292015c5e380c507c61c0c05082ad0dde19bc89740c5800225241358ca9021a116c92c93b9178a174c2084079889a02dc062953d11ca50f41f1800b021a1404352954d00f2496400084451789031622680b70016453c433889b10c223941358001018a50f41a5845d07c613643a9810d00ae01e4307925921e62f445ea8bc50dba10b49118bc914fa23c2062c44d016e002c47286c72a9a1b1c054914f10ce226c43190150f7a21840008bd500ae2f2c5e38653021a0e5492c836f178a1a8c5a882850d160f8478984e1085a513c5e440b7818a23940679529089a09acab0823b0472114c14c873302da0ceca4980010612002c28480d312560bac47d8bd116a21ed45e285d703e207f40eb80e1016d033e226820b018b2394062800b00022f540008bd3229e2184879800104962f449468a8d115209f41cc8bc8818b0314005914f10ca450c43088e50002033c5e98bd5028e1c6ca2793d0819f453c430800117a62f545e5871b021a10fc5e3944f24b22f242158bc4818b002c22688e50002033c4a2808b229e219c44d886121e600040628bd317aa015c5e3871b0ca6486c3b085b50db20c7a067c00b11ca09ac29a914f10ce226c432914310c243cc25a800117a62f5402b8bcb0e36194c280810d0ec21a94244936502920b2c035870f002216d439f8686818b1304366844f02da14cc0679213070a14740f3817b233a03141cf82788733035c752427b85c20b220bdc6cd089e14741c280c5073205ea0a3c6cd129225145e3827b21120dfc16582e102062f140a3807116a1117635286d30a02102a22dc00116a24a745e8434b8a1200041a580568017239400544518e4e50ea226c00111ca2e6a224c2d316c1110619a813d2a22218487986dd126d0ce619c81a306bd10ee1e392b8884b0734284907b25aa1a9430782c90ebe4c92210c6a502060b2207bc67d01ed106625591c6882f09ac7ec440584d648ba0f4c2cd03d11006014907c81031cdc04041d584d620220d0c1a103a9088e011822287ff09ac55f42c784d60b1a164c26b05910b0613582c087af09ac88b431ba7060f5a062c49901890bbe30482ee857f09ac15f430f80920c3a172c31b05c90fe61358fa8878700042cd43978d4a1b4c1e14143a29e21948a1882910ba218c80a8861096a14942dd915b02860e5a1f4c39911821c4a021c26b03ae0b24021824e87bf194c437943f0b6a183c34343d5821a4a745b1413d9a82078c09e9264878f1a9436683c38a02008a1d2c1a305ba151a1cbc44b021a0e5442983a502910e365e6837780022a7a13dc4c1089e05b4299851d070a03141cc87130b9209ea1b9ca7900022cca176c33f05d9074e04381d286a72cbc0008a70869f4d24737434d80022a9a1a5cb5117aa27045e8434985c21b2c9a0434188b23c0a184c1c1037e0c22194c0710b7e455218fc6cd09821c3218ec65511d10c5e0b191ae85db26ac04242af956202145384293842207dc776428b897e0dda10dc00113e62cc41118b2b1a32086a141d30f211e1c3a13fc2cd00e212e43068b6484eb2b5c0008c3684d70c5c91d831d012d098e0008aa28497493c5e8423d80022a3a115c4af021a0522111cb2d000229ba10dcb27000229a210cc4b723350536264851702460bb40a641e9828221d45e841d589924b4a07bc0f7259906de70c8f05041a3b520d9c001152d05f606590a682f318640be40cd8002276204bc001151500de43a840e80230d4c01b8fa9003639340088001055e025c7ec821316de1a0c0664097806e3554157403786a63ea47538179055e025c7ec8fa91c9a3a9c0f68dc5006e075498e9209191e220c20b8e7d048a3d8413483831faa1f640db8791246a0feca65800d085a4c7ca7640979d4e3ea40bc8ea704fe3e1410d821f006e161c7d48dc503aa4c74904841704d23f5417a81b707f6502c3a682c0803706cc1118097003607a47d441b384563f7410c81ed003619f47d48e4d0022000401b823d03663f62115c2190302088a10cc01b1f523a9c0f4c22b02f1071609684b524c1) (q (ReplayFast.packedGroup 6 0x5ee976805682cf09ac0b3835e82cb12fc16e82d904d6179c2aa824702ca0a7c8c7416b828e0b2c16c82dd04d6142429a91f1029205742f6811f06be006c0bb80eb242e084c741415d800e006422782d9097e5264135835f02ba059e95394770dde10b433a902301d617f412a41658bce4244145415d838a058c8a5800b19ba015c13b8252829312d409692012415051e0b19347021f0cac19b810e825f04bc505414384d209f402b8135173d04be9a28ba0823f058c2848a01096a04b48a5920b24c2219c44d826904fa015c5af94b516a504460cb8bac821f452c084c197144d0386072894c818f486ca0186c881874d2429d40a1896212d44fa408b9a2a14e2036c6a50e7e28dc389404381a23062016c653018900660168019009209ac01180431cde219442e806d28da432416582db0db24eb45119263144901b601180431cde219442e88612066058c024826b095201b404582db0352031c1ac832b263604a4244917f01422d8c60d8be50d5e170437c40a1a06643cc0e1930b0cc60dd2045c06d008601240118e6f10c640540458a272316306a045ce6f10c243cca5b9269144901b601180431cde2184879903302c60124135806d05b606a41ac832b0186070c60b406d808630649348a22808709ac011806d0eba51b416d804280db0124135800b011601b416d81a906b20cac592800b24f62c8a036c08b0046002c03686af0a0227c2045c00b164100b60168019004612a40878e6f10c240cc04580c70142015a063c1a902c60382050c2db04d606a405080231cde218c80a8865105251c45b185bd050a0c745fe842d17ca109c0978bf0814309ac05040c3866e3062050d4711831022e02b8019005a030c08780c7004639bc431901510ca04240b88111231602844bb897b0115044619b873328ea05c451280230d5e39bc433889b10ca217443090330952000408884890df216d417d93288223498498d8269019609f409a94b5143620dc50c41099cde2194513897f1306047a063c019005a030c0f68023021e39bc43190150f7a218481981630896142429280011832288c0b8810d025a14047899267072a4d9460b873d00660b5441887ff07ba1e5c7a640c380ae050c011810f028e05c40118e6f10c64054061812d231611249b240c3866e008c73788671136219442e84a911ba23845008a250b7a1abc67886f90222042436c84890dbe1b6c3b892610c960a1406380c30c2a1a220a3c3d5144d050e08780231cde219c44d8865228620a443187bd10c240cc0b184a9089614242928c1914462d7c0b8810d025a140418b9267182e2c3c39e814906521cfc418820f042a2f843448409085a2fe2087c10f05b609ac00581a928e22c92087c0230087002c5928b2113e205c40868cf1164500b6021802c81c30b0ca3a81030656307408781888087010c01140b784d6215a016c0190046002c284802d035212a402b8b210dba194c05b8af728ea0cac9c340b78b7a0a1418e80c5163210b458a402d8032008c01682cb05b202dc005850926ca4dd402b89c115ed02de00589f0805b0064016806d001627c41cb80e100ad01b60058b22805b0064011802d00870d3c02b402d84d6002c01682db03520d74195927b164100b60058057164221244f84019803209ac865802300920b9c8a6832b0952142429c8861206643cc0168163238a289c0e18a24805b002c592800b164612a4284853910ca450c16e800b13e24584086843b078e1b64244814915ee480c0388b148033006416e90cb004612a42848e6f10c2218c80a8043005a01b405b80d1920e015a05bc4cf05ba306c4c280b680db015c73788671136218481990cb069e289c60d91c524ce21bca1f827d04d215b2016c019005a015c16e81a9099e057428480231cde09ac430903302c6432c483806d1cc20d640f1832b030e06245b1812901820a148bf8e8b018a2f92036c0231cde218448390cb175900b600c80570046432c1a78e6f10ce226c43187bd10c240cc51391c50a020c5c933873f14f90066011800b003200b426782dd1646245c48d80b6805b0b74865802c808707040dd82be805b06a413584a90016015c592871b0ca600b49af8764805b002c28488d9223e4f5429b8b1708722c5200cc019001627c48a788671136432c02b8b2307be2c9200cc0230952142429c8863202a002c86589f1072a0d943de810d0a021cf435586b3078e21948a1886121e60b740ea86f304d6000402b8b25122a246c3298b050eca4a7c19584890dc64d940a4802d0032137c0b3816527c62c640a1873f00da17ec11a827304ba0bfc0218297024e0344743406d90aa48ac3ff806d05a9050e28086ab0d6612a4284853910c640541ca8865228620a486f87bd00164b5421281790c2233741948f1a803312a4284853910c243cc43187bd021a140439e86530eca40541ca88671136112c292828d1e2620c439f83dd003229f432d40f581ea28fa08fc0a1011504662de8a8281c3008c086800b16422c1494e8af7019f074c03940b7864a0c3a053c1a91c01022e73788652286218c80a87bd10c240cc0b184a9021a140409692671e260e5494e808a814316ec28081430dea474a045c6a90292214404c94cb00661e2c3f9877505221df201ec26b1e4d006628086b31cde218c80a8395021a1c6c433889b10ca) (ReplayFast.packedGroup 6 0x5740d480130032432c22784c10d9a40bc28e838506fe1c7c003802d029307f45124007800e0fb400d81cd264a34f4974824f07e60822016c1a9011214240a48b2519ba015c0168b1482cb05740d781a90026042453889e5025a2b9c8658ae90e3615042138ad2821305740b281a9021229dc0c489ea8213141c0ae81650352059c553810914c907f660d9269164507c64838b7883132bd46628aec82cf274c4f689e713d6241c283926d10c2278429b842d13b90596865801282930224592871b029227c2016c285005905268a788612526015a097c9d90213482c073d34900ad01fe0b393968027535c0098109031204bc011846301ce01fa097d4d7002604240c484570032079c03fc07f18da2d0c6379375025d004e0f3801b03120d6c195810929ae004c9c78a251646058c8e28c6b26ba31c2009d4d702ca0524009812d025e303a0f7cb1d025a04ba0b2c16524f6287a084caa300362bec54f81890036535c1ad832b021202da03fca5314be01fc4fd41e780362bea0edc6eb1485074e39683fe839f0ec4a9183ac8387142c2109258838337fc6f084591a2506de0448b24834f2a8c93d833314c9062619b801b0645061e36690a10e1e1bac609417b8dd6132c97740e79642039c60b4167825a1f248a1822a82cb295c04489fe82bb006c1b14149963a49ec592410f8036487a084d27b154d00760ff8ee480370b6c00e817105b20b2c00d810927b645dc087815c8213006c16d8109003a012439681710e720b6418c82cb067e001c36982a105664ecc0ae851b035e10f4221843106be46fc2f68677091a229412780e901be02941888807206e3cdc77083d31c49006e16e801a821f06bc862401b8212007402482d90632001c15992eb0036146c0d7844308620d7c8df85ed091a229412780e90275006e00e82d902120a8436982b3056a1a94165816722ee4bac011804902e20c641af830305fe4bcc12480ed0036043c00c8057023e35a46a087170292107c0e741499d0a05dc768413b836e052470982131db5043e54f8ac71cde21840bd92bb26f9042616d801d0632042489d851f0a361d4c1ab833502e20b64165815d021e0a7412282e4821f008c2a98ceb1aaa078c11f93f707220592084c319003a043c3a9913b277a09148c7851f02e206bc0d481a30e5a1d5c16c82cb053e057401180ed023e35540f1800d0f8a1f8c084813a82f729d4575890715e505760ae8a7a82d70ac4526416786ae154c09fcceb29e9049675b81fb1d79047e092811f29e604fa0aec02300322bf4503874f179d04163298ae4803b057400e81a70209057616e801d08c6008c0b38319035e1f7c165815d02d6306c0bd8b2282d705ac0bd9395164105ee1998bce82d72c94096916d183105765528aa714ca118c011815d1545059e16e816705b627c20b3c16705b628920b3c01d063206bc3ef846300460b2c16d8a2714460576199848a8277395c72884591c21049608f8e3503de38f208fce4529e63d5a08ac3f7079d042610282131ed5007616e8115181a0b640848115003a057419a813d023e0c649e182cb16b6302c4b286dd2346008c0d1813b03ae02ec0928eb482bb067c50f401d822a0074607411f953e045616e810900162a94084800b1546045416c844102110456084800b003a2a9a084c01d05b6042408a82dd02b9045654f810985ba0b6c16c811f022a0b6c00e816718362c8c934810882cf045428482db003a022459289f1229e21848798b21138222a408c8056822b0b7400e82db022a02da0aecb1d181e04240968c0d025f058c38d8c0b26f247ca08fc12f15ed04662198b18822b29945539545154502de5788af514ee550c4f5401f99d632da00eca93066e4a9c249873302320c6486582d9297200741af81a9016e045400f80ed10e62e3c5808b99150e28240ae811e803f0ac4159829d231e11aa00ec1192196059c6054015803e0054007801d0285059e00c8aa282cb16c40a4c1b7040e081470f41478b7a052208cc14721961ccc19b82d9016e05943b78057023217b421688ec82cb2d6c00c8a7a82930a147db4147828e0c6419c414785b60b6419b82cb016e4a9c36c814714ca2c7402b93e915ed051e16c811500ae0464097cb5b14f6004c5b04115a1960cdc0b285ec821f0c641af4109943e27640098a24820b0c649d540e7832e3062044c01306c2044403fd4d70027004c03f808905ba039c08494770cd6288ca888861206604ba073c08905b201fc0098109016f09ac19b8733125652e49539477278602dc1af84a3093e1bbc3768105258a076412c80dd01ce1cc2044c07f04d651b4084407f8026142403f920b10c240cc09781110cd651da03fc01302c6452c195826b278624ac03f86d506be18bc0ec811480ff142490588612066065c219934517f901a670e8e230e7e3882009c163021e051c165850900d201ac0a48a0b05b20b7428482cb00d605240848013023e4a9c36c817b1445004e39980b704d601fc0448143085a004a0a1d3c326dd01a60a382d900d2282c1658163003214248a5920b038a47c40a488670206226c5a6814300e242745ce4069828e0b2c16c82dd04d64f0c00c850902d6042439980b702ce52e42f6811f10e60ac4159829d03ae0bfc8c782431336293423592d70922125425382f100d203049308a230912))))) (q (q (q (ReplayFast.packedGroup 6 0x222127cbcd00162a52126d03310c21f2c42093d508ea48fa086c2e90219092e7b882671f2d02561d180948493057ca1342479f1a3ef41388f7a848b335c716424387f60fc211fc48f093a055a11ec2b71e7908ee1898001062108e6556828715a908d634794030a790326158829d246d006606480188037006c00c404f809e006208ac115003106b60d680188287050c00c40b381660062040c081003101ce039801881e303c400c41f383e60062115ca550031036e06d80188417189c00c4209849a00620ebc1d700310816121801883ff091400c41fd847600620e6c1cd003107be311801883cf096400c41d98c5e00620eac1d9003106de1278018817302e400c40bb817600620d7c239003106a631e8018817b02f400c419983321c4a0d3c02b1a9e38b2044c6090291006e044801a828702240a1406d811201b20d1c0891209036e04480da833f02245224199811245020c4c08905dd05ee04494d482f302249284173811241ca0b8c089033105a6044872e82cf02248894165811246720afc08922e50576044901e82a702248104149811215ba012c089004904be18e8bc88233015c5e98619178d0446594800114d5001e0a98173000e00040b4410f874617a2086c4cf0e25042e6c4917d19f504269c58018820f000448740f5800223da073c3ed00310386128801881ab553400c40d18aaa4f32067c089037e4d6a05bc39d01aa3f42058c0890ea64ccc28d84c70e51029e1358fda814318cc00c409daa7a0062044c0490111025e135807e81134e94000894880ff095400c4049800e0062016c257003100a695c952706920b1200cc029174a2a2c0058b05151600045cd802d00324f6c5d590cb022100a654580011736118c545800100922e6c01682dd21360e8c963828300523cbc1b88b9e805b2ea40168ba515160224005889d10c243cc0008b9b0032282c582807f08a251845d6407f800201fc5cd4089805a2a2c0008b9b174a002c00c8b05142601fe0448baa805b09ac5458ba900fe00045cd82db005a115c024826b1fa6067c5d68b0502c62c4438d8529005a312c1ae8b9f06560f6a03fc0011736282c03f86d90dba43245d6407f962200b4000845700922e6c8d182cb06c501b617083e8809352445cd4043a3ba057c3b4402d8052025c2318b9a8053008c11e8b9a803706fc9b94015956e0ccc53340139dfa084c70d40078026001c02481e7181a010c016826b0036453419583a505ce005400981e7143e2d6c036871b163a058c096830100521b645ee90a100e201fc011406d84d6006ca36801303ce303a021c015002609ac0f3801b28da2a4c02181ef181d010e00981e729ae287a016c01b000e09ac1b185e101da361a00ac1e7153e004e549826b000e012400d8013229a0b9c1958015005a0064366870f0bbe010c8e28b22808727f48f480f4805b001c0248015154900a62228006802b006c003826b0026453419582e70092005400c808928da1b34850870f0db2177c59280a122c10056532800700264534135801b28da0cac553871b002a489c46c940f0215005613582e713b1004e135801b000e51b400a8049021e06a40a48012802b09ac00d800728da141c02480150052022401686dd088a2c541da8118805b001c0248089164100a60d38015800e01240db8aa680270c649da801b000e51b402480b6800f001c00d8107014e004c3638043019d004e00d8007020e38040d180a701ce034400a810901c24f6c975802309b650fc43781d50c72189c97d817b181e14a450f801316822bf459c806d1669004e073810d0896001c193801b020e0d6c19586f30e720cfc0b193971542217c03f87c70622004c80a8807101600a41ca88a30f3a160435a869b005a1e9404e80b0821305c40034107800e034400a8c0b002a001c0688327276a2c740848015000e05c4068937901ce015c6078a4f143d039e00a8007153e034600d81068087006c36980d30a3e0c9ca1f9409098218e41b48728802b001c19393b5025e00649ed8109002a05c40218a23229e21840688b20808714245a58a612416010c4304015825e006400386d32a9a147c00d8405023a1cb41ff860f01a6057436e8509064e4ed408480e713e2453c4308867123643cc44d805724462704329832b15ee1a1c00a93b912d505760038327276a05c4084812f00321cb41ff860f164a2274433889b10c240cc0ae8a2724ce29f402b412f825e001c0b393db154504be003816702ca0c9c9da81090da6553402b86dd025e135c28289df26ba29aa0b3c0070046140c0b28327276a0424097c12f14c905960038171154d039e073889c82bb47145134109800e006c05340078632006c9b3800681870a14268402da02a1ef47898abd0729004e0b192c9272d001e003815d035e30340ae801321960424003802c80db16fc5ae400780da2c8c0b28109002605740d481af000e2554036926901850596009806d2196306a061d0cb14c6296c06189fc80db004c0848019000e05740d78955011205940b38b1700ae1c6c8a788671136218c86f886121e6130400d861902f21d04329929f0db201b20b3c1090026432c0db4165821205740d4808913e10426084815d035e2a7a003c00702ba06bc6068013219605740038165005b06a40d78b1d143e04b4607871b22ae015a003c165017a) (ReplayFast.packedGroup 6 0x94e1358eea84a309ac77f424b84d63872123c26b1d1d09161358fc8814b09ac052423784d606dc1fe80e0802309ac008422184d6558210ec21d156a0b4c4ed421d800209c210dcbc517a22f242118bd4840328e411d41db877e501c7ac90890bd9074614b80ce839309ac24041c184d63d820ccc15f225d00b613585ad01be03640164195874611a20c8c26b1e3d018609c806102b50626135875282a7054c123417982f2492a0c0c5570302159a03fc07f1fda3fac3408fb8806300c4122407fa9c63eec33f86851f7d00ee01d807e82931afc367814882fb096c77b41538496098412d8f86828b09ac73e40dd800a34da068c5830b0a3f8a021c333008502fe1008ed2811309ac0e84059a1ae0124a948431098e111c21e80dd15be051405f86e904d601648ea84ed284e0aa406882e30e2a076c044815301c101663998059088e10f40be81110886086a0bec00123320cac21e81450d4a48640be8be7100628aa0bec1630002466419586e902fa4e5c09687cb08be210451e417d8b4628b202cd1990656037421e844700b2015c4ed89df13a627ac0be89e080b30374263843d088e1ba422189b5032a3d0427592df0312192c0e0812d1e5e01640cc91d715962ae40c88ac483334f840cc41c194da04445348a7314ee20cc1114195898e111c21e80dd15be0514374826b01d6079c03f85970d7a0acc38a8089284d06265338aab13b62ab409683c901964a920aac84108290516374942704d602fc4cb81c9098e111c1eb843d15be05140aa80e108860c120aac997088e18242d284310ce9051637482250ba2176c399919901c206240d1410b8c1217f407040bf888e131c13581bb037e02fc21a80dd15be038206ec6c707ad02fe0df81bb088e131c135875101ce03841fe8ade80b3000412081950196066201dc6090d31008e011844f08724b62011c4f709ea10e41358023057a0a940248059007602fc6c483e501ba0f840a28cb481bb30b40008acc817f0e8c21c826b00460ac415e82a500b200ec05f860f09ee139c08580dd0422083c0fb825104ee16ac11b89d119490376085803b039a012401182a5057a09ac21c84f709ea03745b382d7028b081418340dd82160e8c21c826b00460ac415e82a500b200ec05f8001068e36ec06e82bb05a903761a38d25040a037415c8d7a82170e8c21c826b00460ac415e82a5039a016401d80bf0092042c1028c8c82170e8c0858001068e36ec15d8cba821730b45b88211041e042c6eb83c1192d042e1f08cbf078231d205fc0491b4e36ac6d9873f13de35ec1028cb907c230b400082ba80b313d427b8023054a09ac15e84e704421d6201dc023054a09ac27b84f5060e07340248023056209ac0ff8dbf1b1a36bc1a3803b17ae35ba01dc497091a355467583c48047008c153826b09ee13d4110803b00460acc153826b08720e8c02481cd1b0601646bd80bf1b0233ec6c48d7f1b1a32d40bb802f07c20ebc53f8aab10420b343d6811280b309ac01182a713dd00ee01182a704d613dc27a83070076016401182b3017e32e408581ff1981042e0e68049078232fc3428211088a0c2a01dc05900460acc27b84f509e6126c273901b007602fc65c8155195a094c1078347028a01240e68a02807713d427b8023054e09ac18340238216008c05f8d9104d6370c0e680491a22126c01d8ca5191a0a7480d8db3041e05141a38a028077042c01180bf1af636440dd803b056d042e01181c1021601241358d8309ea113c27382090eb2363439f82c48383008c13581c101d634920e0c023038203ac14840bf887202fa0e0c02304d606ec27a84e7041208140e681d50eb2070401d8d7b04be33ba0e0c049089e125c24683c5057e03ac16080011a5e1cfc61f402384d610e40dd8497091a07041e282c3043a0b6465a802315821a5c79c8b7d19850b660aa805918a233ea10eccc700b23642011c44f09ce008c27a875919820874162cae1000230fa0e0c1c114420b0e08582c500b2331a110c1ff060d07060e08155009209ac27b84f5089e000416182c5039a07fc5b58307053a088465a817719f5088602c8cb9042207dc65f8221196105561358154858b042c02c82c4838309ac21c84f5089e139c3ac80490382000416182d9043a30fc16284f509ce09ac3ac844f000230fc02c810a843b113c16b873f043a2f9a16cccc11b7e05dc68541c1887209ac27a84e70eb2113c0e08be715c237d416bc2d507c2377c39f8dba85ab32ec39f8cc6858b32b422c8cbc8587344466381771b850a6e142829a85832dfc1c042bf8d2a172c2ee42b984be338215bc25f19d90ab60118a2f0002278a0a9c2a702a5034e2af85550982034a14ccff70e4a05e2148cd2b19e6116469a428d8d2e079a141c60b23ee0382126c2cd1035062e1e4832d019609340c59381090e490a0f4c5050a750666000833f050607a2069c0d3033100561518014811306fc044408183de020205bc07b016d064e0c980568517000454d40438196198c021428386e22b4213ec4eb107109e60008a9883d3307c0008aba806f00dc201840f03d228d213ac04904e909de6b78d730e7e3592128c4f509e609443bf8dbc84e701245ea4271859e0b344f4425d867a3eba12cc00114a1095e0b9830684ab1a6402b425398ea31dc27f42519bca378c27f40898b4a)) (q (ReplayFast.packedGroup 6 0x1ce04e805680db0614036809f06a501b600c9218809319f400840198032110c00c800104d6093c03b83528033012400c835300da000418b80730a3602cc1eb80890622475406d820b05fe1ee40bd830280e7012400c835300da0004135816705fe361403c8184809300641a981b3000209cc02481f104d5012600082730666058c21e843106220c0c0c680cb0912511a00cc00100da14b4139824f03661a7c218818500920c0c25b85bb064a20fc142839310ba20a409982190df2456c1d5806b0d4a0b2c1b781a1003248a4039406d8002052c036824f08620c0c094811902a904a6000806d0886093a08cc001036614b40ba82728117194c139406d80da0d4c000844304d601de045842d060501b6097835302c6052c28a8001036604d413591c509624ff417f88c510ca4fbc244885d105201b40c285bb145242d41d58b090d4a0dbc86d406d86a604bc09a826b036612c4036800101160c0c8e282ff00ee09b421381b30962052c28a867d0002046411a93070b6a04cc174808d05a901de0008353029604d4135819704e61ba409791c505fe133c0d993fd10ce226c25888c50252022c181867d018604cc1b68103183a02b403b81cd084e0cfa09ac1b3025e0d4c0b1814b000210c41818655116a4d340e288410912061446b911500b209ca097c35300020ccc139812f026a06cc0a58059030a00040e284310605071632a930302ab10f41884135888604be0008353066609cc195826b200a192c000808b0606052c21681b3096201b41348134818f10e40d9406d8a1214e443090330002052c0cb827301160c0c0e2891f05fe0cac802864b00020c5c09a8285026601b4063812e80db10b40d985bb030a133c03641358a1214e4433889b000204d4097c427062101e6000808b060601e42dd80b680f3000404580790605022e32a815480f322744308907000209cc4319015142619f4379840b096614242138311025e04cc03c82850c96022a097c2df039a070c05bc42d036501e66c28185142619f420584ad2712219442e85350a1e1c9c00081330b7a0a1403c812f06561dcca5c816f0db202dc97686f902860b2c352822a80f3143c256800127122184431886520664054414891f2636032c24384890606109c21683110366534c03c41558196055207bc0f700ad074e02082bb03a650f45b642b7813a061213ac3f70f89093621f831082d30f44139414b954a00041604029885206ca010c27500420c7418791c50656052c16581690051052e18784b5278a47141958865228604b40a5916702060c2c26086cd08d613ac8568029a4d20c22010c4b5278a21948a1812d004204cc1268340804312d49e2886110da206415b800112020cb41a880210052086a1aec141013d0d6e72c82651cd907560ea81e686b313340d943578c0607641244233a6e23892101c233040604ca1a9ca6500020bc2125ce0f1d5a0ea4758419384a2092c109819081ef064c00080f6869f0f140d9430186020004569416b856605aa1a5c24b1c2e387c7118e210bee1a14100434983ce163c19f4341888a06ca19fc1e7291a06da19ec4c503650ce6044860f07ae1a9441583510db22054907889b0c961a2a100c57b0e7e080430d4305860a000453643379076032ca70923f188e101a19ac2e10309059e0a091c5013e0cac903818480db1ba4336866f02ce01b210dcad900020c22024c04904350876024821c806f012401b411180920442198c04906a508e602482388233012408c401580920052194c04906e50abe02482ae813f012404f40f7809203da0bfc04902fd0c9e02489be864b01249fa4323809213ba154c04905510c7e0248990863b01244c741b1809206c218dc049128d0c660248942862f01244a24313809230ba188c049178d0c3e0248aac861701246184309809230e2183c04914590c160248b2a860701245e44301809230ca17fc04914290bee02489a285e3012458942eb80920baa177c04906790b9e43982e5845e04ca05fd001041a02fa011c44f0046410a131c2e30309023e04781b28127024c0d94131839a04ca021c04309c204c2060c0c10a91088633e8220830b098c172415582c614241d9818508f2121c9b185388263032c0218aa9026213743e5848502a90b960248bd08443120c110424f8092093a16ec0491529075e0eb81e685b7025c0db85930c7d0a6e024829a805b44cc016429b853604ca16cc35111fa270a0d9c1b305b102c636382e101610b660248bc485af178417082d5839a08ca169c28720210b1678583411d710b0e0248bcc858301245e9403b83de00ea13dc1cd04f504be0248bcd025e2f2a099c049026629ea147c13920ad09ae024838c84bb01241a6826b13560974024826b1356015c1a69025066249ec0008a891426216c540425d8662015c0c1808d002209741a388010d064c34a39425d80920972135c28f069905ee337817a807709ac01d42bf84d6151215dc26b1899042e135810a851b09ac146428384d60a0a13ec26b04f9095e1358256821309ac08440b184d602c2073c26b01cd0456135811480d309ac034414384d6050a059c26b01650ae6135949a845b09ac11641e784d6079a15bc26b10090aa61358cd4836f09ac0db429784d63c8a148c26b1dad038613580e084ef09ac787427184d6348a12fc26b1b89) (q (ReplayFast.packedGroup 6 0x19c2026c1cb008e0cfa01fc0eb03ce164419f400380064b6401f804d0a2e05ac0d5814c809b016c00180fd039a013409981850296023c135951110da20648c08352809b000c96c803f0246166402681cb02c604dc03782b3033a0562037c00325b200fc8d484ed00e200fc09b800325b2048c2cc804d0396058c0ab81592aa6020c06480cf00dd01c60ce803e80b7000c96c826f007f00fc02d81cd0266093c02e405b839a04cc02d82cd019901be14e827d02d5016e00180fd039a00fc099805d0a5a041c066814b026609ac8dd91b2807f000c0e6803f25b2145c0b58186807f000c2cc804d039603f401f805a80bb06c4017405b839a04cc0518f19039a016c00c81b080b704cc05181a500b63f2c122808f06863e8a02dc14b030a0cac19d826b24f6041a01fc1cd05d5008e02b805b0021000e02e80bd00060734191804d0b32008c0dd80c707ea0fbc21e803f036613fc0b6817300de06c4077406f809a166409281392352048c159815a80bb073409980e5005d00fe076803e8007000c063405b8266052c0c285bd2911000e21f8002806f0b3c047400380b607342cc804d036606ec0ae80030b4e065c84486cd0562427a001c1cd0266015c2df8037037605740e6813307b2394c7e2806f00e202f474180030f321eac0898ecf05620af40918fcd01a6028a01bc4eb053a0a9c15291a9242600dc0cb8fcc80b707342cc804d036604cc275843f00ae16fc02d829d054e0a948d4921303b600dc7e6405b839a13f42cc804d036604cc01187330376057421f80570b7e0c8c04a81af05f207ec03b805d00b6066c17980151f5904061e1808e812b02f41fb809680ef025401281650201002e00580768413002c6db42058016350a018c00b0061080600588a683f7002c14d41f9801608e2082c00b020907de00582ae808b002c022417f801605fa0efc00b0801075e00582408227002c08941bd80160c520c9c00b20f9045e00581168007002c001418980162a720bec00b15a105de0058ada82eb002c4f2413f80162b8a09dc00b15d104961ac84c30365024e04982d481f702ec0eb40f3839a0b7c81f815a81ab15541aa40b587ee072a03fc07f04a902ae06881c6811f002c16e405f841a04ca01fc133005f02d402f80ab005e03a404b403d811e05d4175402f805e00742c380ab02d2017c77a803f1dca00f40f6801d021e169423b402f807a00ba055c05f007e385c70c825b1c2900f601f8553003a00f4348805f047a3c3201ec67d00be00f477c8f3b01560acc0798f3e80bf017c71280b5807e3bcc0fc8f0c80bf017c01f855280bf017c055c03f11cd028e005821c80bf007415995090312052c01e8f3b0e7e3cfa01fc01d00be00742d581ed20a203bc01f82050ff9017e2d581ed1a1900fe0f6813e805f0a1402b401d81f6004e00980a3005e00740f681ff070e00fa00ec02f03da00746b48670803b00742a5802e803b00bc00e801303da064c02f8d4101dd017e10282b30696084c7988f3501e63bda017c013003a028c05582b300be00bc06a81fb016a3bba079c5f70401035679880b58e7e06240a540ab8566017c01781ed127e0ac409281ff015607ec0be40ab9dce3994771869d01e6026c14a87f90f3a50da051c29d0025017e77881fb1e6900be12981fb032100760098f05003a107477281f51daa0acc785825103da017c77a80a3127e399c158829d01363ae477d80f3005e05dc66c87f90f3a1e0c05a811707b2115c5b682c4814707b40fa8ed500be3bd41598f0b0aea094478385f70e7e0a7477d869d040208ec2de913680bf077c0518e6705663c2c1288f070e7e052c95780d50a3e4b6478183e117ce0ac416240158016005200ec251002607b46758d691a8204ec0778f09127e0acc78386711e1617cc100401383da00740098f051dfa08546758e18803b00741498f1703f63ba200ecf05003a3bf2009c1ed00be084400981fb19d63ba202fcf17041e07dc70f8ceb1dd900fe0de820901de017c686803f04ae05cc27c872d015600940b78095018e0d04a454269850e194c1978765068a1c84a95942b0d1a1a2c37185730c26171a03cd55f24a601e212fc43d244102c60588132849b0b5c02b42358682015a115c511256908660df8356833306fc0cc40bf80d602fa105c1bf053103462bc80d0838b0e8c1c441b387460e3a0d0c3a30715065e1d185ec831b0ee40d9417b877606ca048c091036505d62e781b282d30f040d94167876e06ca041c0830365058e25f81b282ab0e6c0d94135899606ca097c2790621033606682fe80030c1c00089e082530a2c1814119862600045674107869a09ca07ac319000223d2065c0f5062d02ce08382fa813f0c6c00088f8813b0c7c0008902803f07b400f40819b6a364c1a3825e80ef381c6a18e0e808703dc8c640218bc606ca00cc4430365002e00c844700ee00640b18021001600041358509008609cc0a78185113a218443183370499006600c805680f30adc0a540778002093c1a940618246130c22782df009e0734298808102be01848fe402180420064036c43300ad008600083028017006402b80210016111c1354021803201b4010805900ae10bc1a9800104e60c0c021c663008500860368019000206c403982ff04d6052c00c8001229e2184819805706a6065c9a281690041) (ReplayFast.packedGroup 6 0x52c03580d980da04a206ac00f025d01ae007806b0c2e49b4088406b801e0ca40c5811880af025c29a8141036254a411a8073029646cc436881910ca20a443090f3096a1bcc08380f5013e0cbc1a2954900ae04cc24286e30dc21964126806b039d034e3318106812f4864135402380460752013c1fd004e025a067c7171a1a0d3a064cfc107f21cfc7dd407982aa0d3a00bc67d002d015e03c8056818f19f408740c18cfa24a2030c06100ad02fe33e80f6817b19f49ff40b98cfa065a05ac14f00ad02be33e8348814719f419f40a18cfa0b6a04ac67d04b900ee01d8056805b19f401640878cfa07ea041c28d00ad01fe0f9805680fb19f451940718142015a037c10900ad001e33e8006809f013c02b40698cfa0412032c67d01b1018e0cf805680bb19f4826405b8cfa5572028c67d29bd0136a518056809719f4a4540478cfa51ea021c67d1a4d010633e9208804f07bc02b40258d2a015a011c1d900ad007e7058ea107523a8a00ec3a91c0d004e0c882510d060a5a007c01f087e109c0218013084e10fc00e8237037e14c400f800f017a079c39981af004603bc173802d0ad2506a011c07d010e05cc012845504850076099801f001e0072009c01f001e07340098132803f10fc02b80c70046007c2df8130803f008c21f801f001e3ee2011c43d018e10fc02b800f01da039400582370406109c173920901d6079c0d480710c1e015c013824b04da3fa2007c427087e008c30780570b6a10f406381a90296003c013803f2802219c44d86870caa07e201fc2870585009e0a5868f112a227c41d90f3223e5004161830116e6104c9208331018204ea011c00b017a0c34213843f018e079c04b82ab039a07ec0cb8017a5be005a00fc1cd03f5005e07b8fbe801f1694519400d865a0d4a005c00f001605ec0c6801f000600340999001017e1e9a007c00b001e003400580c703c603540f2400f801a06340bd81670006113c09984f12931003600580b7068206340bd8003045e0034070920900fd003600685950016031c001817b068202dc00f818d045e003c82c93d3002e502c2fe85ad0291005e005801f031a0d04a428056801f16540078047050606dc0f380ef06924824a0d8603283a1d2c3a6819902da03dc6fd84fe801b002c0bd8003031a08bc00f8341016e008c1638017001a011c07d81b701de44cc17e82f5279603dc79e40178006008c163800b02f6063411793d3003e0d0402b80b7007e03bc05c80270006008c163800b02f60634191822f02ce005c22a80ff277500fe06f806303a206da011c00b02f60634001822f0096008c06f8063036e079c067811d04e9008e005817b003e012c0118003031a0c8c11793d3016e0d040b380ef017200fc00b80f9277500fe0258057004f00940f09485021619d2011c49b08aa02d200fc00301d6002c1a080c7007e039405b818d02f6079c07381b705ce482406d80f71fda39547b78eb300de3a12005c003002203ac0f381150b220714005943d007d002e001801101d6079c04a800f036e04542c881c5089e115c0258027001a0394076805b051a10cc34982e70506086400f81b10a66078c04781ed0016020c0c782f708c24eea005c0230082002c7dc8343082d002e2bc923d0fae1f643d6879d001601140ef8009022e3a22020c145068639ea011cf570686070200fc0ed01d60a34101844f033a130c0a882ef002a375414693bb05cd0046001811500460044001801f004e011c020828d03ce16440e284571e1a39ac7608ee11e6e38941c180450fae00243d68116803f01740288185003e004402d80030396165416381a1089e488404a81bf03ce037c07482e705ea05c402684c3047e4be408d828f004901360e482f106ba0bfa011c05d00a20614008805b0006015c2dd804d012a03240e581a1244215c42ca82c9058e079c07482f5004607b47828edb1e523cd4798819106861cfc0de4023804611bc175404d80060454023800303ce016c494852f0082011c02e80030b22071402680ef089e1cb428f81b509fe1b4c116405d800601740344051800601440328069812a0382032c0510006017602381b680a3032402885950d9a0712028c01104f6000c00882c705ea016c099805100ba082c09e8041023d014617182c8803f003c0284011803e00440258051812a000c05c81e6803f012c1fa84670341004602580c9034211949108195012a4abc02d8003002210cc0f380df01d2080c00f829f0551007e001820305960b9c02581cb0aba05e407081e7015a0a0c2b885590aaa0684232844f032a4abc0a5836f114a4a240b2805100ce01942529499003e1b6417081850de212dc0fb82b9278a1494283950502c2218443190e50d4e20d486f85b700d20e9c051873f0e7609c413b8291048e20c43238853037202bc01581d706ce0f2c09540a39d220f9c0eb4011925214bc02b844f0296079c074820305ce5264170818501460042064c003022902d6246844f2632049a051c5bb291102562c880b481073d8c73f8ea91fc2393c037c0990089016e001806f0106015c08a81d3012a079c07084310176097c075805a812b01bc00181150b22072c0e2804b299d020e496806f80de486203bc259011d01c62df85bb066a04ca037c67d0006045402685910b16079c0708431007e03a402dc2e72412)))) (q (q (ReplayFast.packedGroup 6 0x2149258222803f0c8c1a780790942125c9dd401d81d20b9a00bc08f00b617f400e80db0296012c2c3856b0c0617fc00b80bd001e0614356805103da08a410f80b70d4e17c4014802b0036390c00f8f788057006c7a94029877a00a40e3801b0fed00a63e8802f0106027442c401f80aa069a00bc1a30052006c00b801f016d00a60458fbf1f32021c12d821f1f1100860c2817f27ba48a4161401d8096016c301801d0b0e031c099800f01460ac400180231cf60fe47c78ec31f66026c4c4903d286d007611281b6801f003c00e81330042161c11280a280430074099800f000e008400280a1036e17f410b81528043001c7f7401d83da021c0038fc0801f001c0078863003a03540108fc1026601cc0f482c28043052c06a8511003a003c43182e1030a4f74135401d803a035200fc2e1018d00760078897000e0074056860f24b6002c9148b09086204540be401d803a0cf4647804b000e007c014807c803f054ca3281eb001601e200ec00f1162001c16585b50df6061401080871f81003e056860f029608ac0038027001e0614170813300e63f02007c04b000e1bcc007803b003a161c05e401d804e006c7db400f800e002c01380db001e161c00d810b1eaa00e47d8400f804e036c64780070196006c0a98f551f6225b40689326800f0b2c352801f003a16d42c4814b030a1bec458883521be00ac11280af015a001c30780470096323c15a82a1017a058c13e846d06de035428883ea800f00740158225015e02b40f686a5059616d40a5801f030a1bec45c911f1162162405d8033017a003c3f789a508ae001c7b68fe704560df2019c01d0d4a0b2c2da814b003e061437d88b9223e00640038fbb2a2200fa015c01f003a162405c8057026616ac159803d023d0076019801f056600742c78047009601ac06580e901be002c173802b03d6019ca7380c102c601e200ec03301d60072019c2b3015d00ae00589a4800f052ca888006803f0acc170870706461c2400f802b02665264439402b856603a4057401f85660b843838d59003e04cc6f58d5903ea33ac6ba401f9bd6017c653401d9e763c340378f36800b323c002807f003e15e4103802b005a3a140058e8104ca39cc02085ad016e519400e402d813200c2015c02b01da038c749402b801616d4016824b191e001403f801f040e002c0168033016e0104707857907a600ac3ec8791024601d402a8e5a806716d47068eab1d5e397c06e8044805b001400f820700fe07fc2da802d01ca3cf200fc01f01da07fc770401f83fe007c0058e3507523da2016d13305c9007e002807f191e07fc2da800b016e007c01680411c5200cc70482651c4d00ce4ca8e9714621e343cb819306b500b603f8f671c623a547388033042628c4a638192803f07fc07282e7005a3b72002c1ff1eae323c002801f1c0603b4733401f800a323c0058e750752083469b80531cba03947334005824e04940058099003e001475080e51e05007e0ff85b503da08344398d411c15001604c80050b6a0494005812b0752007c0728e18825707fc05b8d371c160394099822f0082506c7218569017d049e2bc8208824b15e410280e301da3a32091c3210061046e038810681ff146c02c818501fe01dc25d800d023503de36c86e901ee041a090c1cd002703540e181888023004c008403f807e004200bc0170021022e0458010823b09a400840c7818e0042007c00f03950306008800f018102fe05f8010817b02f400840b98172004208dc339002102be008800f015d04660f880108147004400780a28143003c0508010822b0b4c0084095812a0042016c02d0021021e043801080fb01f40084007801e001c0084113a12a0042061c0c3002104466628010818b0314008410f84420042085c147002101a6034801080930124008406580ca0042084c90700210416411801081ff003c479405d8022003c02e40fd907e004207dc787002103e6875801080b7003c02d801081ef50ac00840518022003c02840f198460042077ca3b0021012e008800f0095039e90a801081c322640084047801e011c00840db8022003c5ef40d9916e0042069d4550021010e008800f0085032e008800f285902d64598010808301040084097a8460042041c64f002101fe341801080f716f4008407385120042038c653002101be342801080db1864008406b801e41e400840638d0e0042030c68b0021015e83b8010809f003c291404d8b7e004201dc5bb002100be32a8010804f003c18840258d1a0042011c2850021006e1438010802b1a3c008c08f002a0afc00d8733002203a40738023004a009c159829d00c60922012c0e7010600ec0f3815f0099004611a8011004a00547974011802a0042012c36f002a00bc11980251e7900be00a802f02660dbc1198015011e3c3415f821f04ce3bca00dc097001e04bc0368129079208d49fe839310c220ec069840c802b023c04b8057030a01ac0ce8061002a01cc93d814b00e21cb4177816f01f6050c03d807f05be07340d6804f03c203c400d806e80ff061409083c322a204ca039c10700c308d4035809701aa4ff4436881900ae06140ce800d1c8e04cc0658353031604a403f814b24fa01840c4406b812e14d403581b10a5a041a035c097046a035406c93fd1842218202bc057019a025c05a819d00e6) (ReplayFast.packedGroup 5 0xb606c80d48057034c06a4029a89a023a013d25901a900861b880d48037141406a4011859a023a004c2d1011d001e196808e8007001c21880d5011e1ce403680070036000c7dd804b00fa3efc01780bf001201640d58fa300ee0612004c08f0e72012c00d800700420c1403e8085030a016405f8f08800f0354004806d004e029c39c800700d6180c025804901d205a40db8227018d002606a806d004e029c39c800700d6180c065800901ca0292004c0d50e7201b401380a7000e032c008400781aa001c0368027014e163c2c380090e1d009e06a80070e7200a4374942700060354047806d0e72009c7e7834701aa01b47dd4029811e008439c800305de0a8c7e583471f5d009e99980ca8043023c0108027034a0dda013c08f0e72000c15f402181aa023c39c800300da02040108fbb014e0d1c7e7402181aa023c364886121e605b439c80030a6a001c299933300ba013c07b90a0803f07a406a401d829643140c2401781120f5c3cd860f0d4a192c0704015803601c419782d8801f1614016400784d6023c0c2800f03d2219c44d80090a2201b417680070036040407880150b6a024a007c1850012144403693dd10ce226c00783530c96159c04580bf003603c405b400f801e04cc03180611366044c2da801b04e6024417881810461003e011807b0029002639c8002800f006c19689c68007000c0a580070192001600d808e8007001c0028009001e005c1588002802f00240028017030a073405a81328007000c3d78188801f000c0e682b1026601cc3f14009800a000c007814b000e007458482b100121f8a00ec0050006164c00b80070562032c23887af0926058c0c280430076022c7f6400988ae007404340058016009c0f6800f002e0014010801f0296001c17081850d5e00a405587d70f5a00ac14f8fb91d9e00d408b800904c208247ca8c8f1d0500ae00b814b001e001401382e1030a001c0f6802901561f443f986a70042007c7dc8fc504c23e546478e830062002414a4029802e00147b54027800a005c0438fb88043160c2c08f64803b0b840bf4005803e003c0a5807f000a0614357807b0076002c7ab837b1f65001600b82e1001604cc02681350096033c002801d036d007e003814b0096003c00b801f191e028c2b88591191e183c0028063112a227c41d911f105a00ac00d8027005214443578e6f0042098c16182e105fe00642188133020a0c0a015ce771f6a3d4403282051d4500a60138b0924520b0ca0093c5016e11d48fc8302803f06dc005801f002e03ac0748232803f002c0db808f002e003c0a580eb01d2037c173801f092a04d40b181850d5e)) (q (ReplayFast.packedGroup 4 0x1c0f6802305d63e8a006c0490e4e006c195800d0ede043c20d85568037001c00e833b0362006a00ec0051f5d006e0028f0c800f0504000c0cd00020d4c0ce8137249647d406b80bf012e3cf2000c01b003a001c0ba80450001001e003800503060094099808d004e0804180802b005e00b442285b510321fa414081dd04620b2c0194027808a04a2012c049000e09ac022801f10c221b40848819043600d401b401b8092007405b800b019a00c401c81852812001c0128133003604ec0bb80690085006e002801b02360312012c04900720614a0484cf011a009408c813f004e040c0794025809200e40c29409000e00140c1813b02ee04240348021108e22547d58041004a0c9c35285b50219010e02680c3112a227c879882d0ece12140214039809600f409d4031809200c401bcd85030900c605b8005000e09ac024801b0a6e00e443182cb006e40540998a130241007600c801d086203340d58003007e00f410d401d8032012428d91d500b206141eb86a500621b4c15640038006007200ac015011d014607f808e801b0034047404f811e047406a404b812a023a024c0030295011e13f808e808b03540c5808e8087106406a40418a16035201fc0d501f6023a01ec0f9011d00e62dc808e806b391c047403381de023a018c0e701a9) (q (ReplayFast.packedGroup 3 0x1c0018001000a002401d86dd005222bc42e80fd29920c12004c00d009244fc0c24005809200340008007000600140c28059001602cc194821b281204b409f8021008e02c2002c007000a0042003c431001900160038001001a01240028050800700340248001003206940018431001200ec00b800f002300fc10d400f801a0694001803d00310036135800100920044099800f003e2184431886d10ce43cc80a88191136003417081cd013e03d4088804f06a602a4009400d801a041a008c001001a00441358107000212d400a400f80020614004801b026607340028f0d1eae002c07280eb1f663a940078e7a8037) (ReplayFast.packedGroup 0 0x400c800c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34443 : (runProg 6 (evenMask 217) (s34443,get4 s34443 0) p34443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h27 h64 h72 h78 h87 h88 h90 h91 h93 h104 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3583,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z999,(R (R Z4940 u27 27) u91 91),Z999,Z999⟩,⟨Z1988,(R (R Z5694 u27 27) u91 91),Z1988,Z1988⟩,⟨(R u113 Z2713 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z175,Z3799,Z175,Z175⟩,⟨(R u23 Z1173 23),(R Z5082 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2219 43),(R Z5968 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2844,(R (R Z7021 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z455,(R Z4162 u78 78),Z455,Z455⟩,⟨(R u93 Z1514 93),Z5205,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨Z2329,Z6194,Z2329,Z2329⟩,⟨(R Z3077 u64 64),(R (R Z7335 u16 16) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4510 u27 27) u91 91),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1771,Z5402,Z1771,Z1771⟩,⟨(R u49 Z2530 49),(R Z6454 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3325,Z7523,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,(R (R Z4998 u27 27) u91 91),Z1025,Z1025⟩,⟨(R u104 Z2076 104),Z5757,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2762,(R Z6775 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1337 90),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2239 107),Z6018,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2928 113),(R Z7111 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z500,Z4230,Z500,Z500⟩,⟨(R u93 Z1554 93),(R (R Z5255 u27 27) u91 91),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2363 109),(R Z6254 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 Z3117 45),(R Z7366 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z810,Z4584,Z810,Z810⟩,⟨Z1833,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1833,Z1833⟩,⟨(R u49 Z2586 49),Z6518,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3382,(R Z7647 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1126,Z5028,Z1126,Z1126⟩,⟨(R u104 Z2092 104),Z5778,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨Z2782,(R Z6824 u88 88),Z2782,Z2782⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R u90 Z1355 90),(R Z5161 u78 78),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u107 Z2271 107),Z6086,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2979 90),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z565,(R Z4359 u22 22),Z565,Z565⟩,⟨Z1626,Z5303,Z1626,Z1626⟩,⟨(R u104 Z2479 104),Z6296,(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨(R Z3179 u64 64),Z7398,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4686,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u104 Z1882 104),(R Z5499 u22 22),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2648,Z6590,Z2648,Z2648⟩,⟨Z3455,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1152 23),Z5055,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2192,Z5854,Z2192,Z2192⟩,⟨(R u23 Z2806 23),(R Z6905 u88 88),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u72 Z384 72),(R (R Z4075 u27 27) u91 91),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u90 Z1454 90),(R Z5181 u78 78),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2311 45),Z6134,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3011 43),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z618,(R (R Z4494 u27 27) u91 91),Z618,Z618⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R Z5361 u27 27) u91 91),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u113 Z2512 113),Z6358,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3232 u64 64),(R (R Z7460 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z972,(R Z4914 u78 78),Z972,Z972⟩,⟨Z1962,(R (R Z5677 u27 27) u91 91),Z1962,Z1962⟩,⟨Z2672,(R (R Z6650 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3517,(R (R Z7811 u64 64) u128 128),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3602,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1003,Z4949,Z1003,Z1003⟩,⟨Z2012,(R (R Z5698 u27 27) u91 91),Z2012,Z2012⟩,⟨(R u113 Z2720 113),Z6733,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3811,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1219,(R Z5086 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2224 43),Z5976,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2862 u64 64),(R (R Z7052 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z466,(R Z4172 u78 78),Z466,Z466⟩,⟨(R u93 Z1518 93),(R Z5216 u22 22),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2333 45),Z6214,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3094,(R (R Z7340 u16 16) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R Z748 u16 16),Z4556,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1778,Z5406,Z1778,Z1778⟩,⟨(R u113 Z2550 113),(R Z6466 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,(R (R Z7565 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1035,Z5012,Z1035,Z1035⟩,⟨(R u104 Z2080 104),Z5763,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2770,(R Z6781 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z239 65),Z3852,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1343 90),(R Z5148 u78 78),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2243 43),(R (R Z6028 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2949,(R (R Z7151 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z512,(R (R Z4268 u27 27) u91 91),Z512,Z512⟩,⟨(R u90 Z1563 90),Z5269,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6264 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3137 109),(R Z7372 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u72 Z820 72),Z4600,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1853,(R (R (R Z5451 u22 22) u27 27) u91 91),Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z6538,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3413,(R (R (R Z7659 u64 64) u88 88) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1131,Z5039,Z1131,Z1131⟩,⟨(R u104 Z2096 104),Z5790,(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨Z2786,Z6843,Z2786,Z2786⟩⟩,⟨⟨Z318,Z3876,Z318,Z318⟩,⟨(R u90 Z1359 90),(R Z5167 u78 78),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u107 Z2275 107),(R (R Z6100 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2986,Z7276,Z2986,Z2986⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4476 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1646 u16 16),Z5310,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2492 49),Z6318,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3184 u64 64),(R (R Z7410 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z906 u22 22),Z4704,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u45 Z1892 45),(R (R Z5665 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,Z6602,Z2659,Z2659⟩,⟨Z3463,(R (R Z7740 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨(R u23 Z1156 23),(R Z5064 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2201,Z5862,Z2201,Z2201⟩,⟨Z2818,(R Z6923 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4092,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1459,(R Z5186 u78 78),Z1459,Z1459⟩,⟨(R u109 Z2315 109),Z6158,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3031 107),(R Z7310 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4498 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5375,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z6372,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3237,(R (R Z7473 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R Z986 u91 91),(R Z4918 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1967 u40 40),(R (R Z5682 u27 27) u91 91),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2677,Z6682,Z2677,Z2677⟩,⟨Z3543,(R (R Z7831 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1007,(R Z4962 u22 22),Z1007,Z1007⟩,⟨(R Z2020 u40 40),(R (R Z5702 u27 27) u91 91),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2736,(R (R Z6763 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u72 Z186 72),Z3817,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R Z5098 u22 22) u78 78),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2228 107),Z5986,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2867,(R Z7064 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z477,(R Z4188 u78 78),Z477,Z477⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z5220 u22 22),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2337 45),Z6226,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3101 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z758,Z4563,Z758,Z758⟩,⟨Z1782,Z5410,Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R Z6486 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,Z7602,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1040 u88 88),Z5016,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 (R u72 Z2084 72) 104),Z5768,(R u104 (R u72 Z2084 72) 104),(R u104 (R u72 Z2084 72) 104)⟩,⟨Z2774,Z6790,Z2774,Z2774⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3859,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u90 Z1347 90),(R Z5152 u78 78),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2247 43),Z6046,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2960,(R (R Z7166 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u43 Z525 43),Z4296,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1582,Z5273,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6282 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7388 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z826 u78 78),Z4620,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1862 u40 40),(R Z5478 u22 22),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2617 113),Z6558,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3432,(R Z7671 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,⟨(R Z1143 u88 88),Z5047,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5830,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2795,(R (R Z6868 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z330 72),Z3881,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1432,(R Z5172 u78 78),Z1432,Z1432⟩,⟨Z2294,Z6112,Z2294,Z2294⟩,⟨(R u90 Z2990 90),(R (R Z7291 u64 64) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z597,(R (R Z4482 u27 27) u91 91),Z597,Z597⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5353 u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2500 49),Z6334,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3205 u128 128),(R Z7429 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z922,Z4732,Z922,Z922⟩,⟨(R u109 Z1924 109),(R (R Z5669 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2663,Z6622,Z2663,Z2663⟩,⟨Z3488,Z7769,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z161,Z3767,Z161,Z161⟩,⟨(R u23 Z1161 23),(R Z5068 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2205,Z5868,Z2205,Z2205⟩,⟨Z2834,Z6943,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z408 1),Z4120,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),(R Z5190 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R (R Z6168 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3047 u91 91),(R Z7318 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4502 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1742,Z5380,Z1742,Z1742⟩,⟨Z2522,Z6390,Z2522,Z2522⟩,⟨(R Z3262 u128 128),Z7499,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z991,(R (R Z4925 u27 27) u91 91),Z991,Z991⟩,⟨(R u104 Z1972 104),(R (R Z5686 u27 27) u91 91),(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2681,Z6694,Z2681,Z2681⟩,⟨Z3550,(R (R Z7850 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R (R Z4994 u27 27) u91 91),Z1018,Z1018⟩,⟨(R u104 Z2026 104),(R (R Z5706 u27 27) u91 91),(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2748,(R (R Z6767 u16 16) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z195 1),Z3828,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u107 Z2233 107),Z6010,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2888 u88 88) u128 128),Z7086,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4207 u27 27) u91 91),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u93 Z1547 93),(R (R Z5251 u27 27) u91 91),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2357 109),(R Z6240 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3105,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z775,Z4574,Z775,Z775⟩,⟨(R u107 Z1815 107),Z5415,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z6498,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,(R (R Z7631 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z5023,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u72 Z2088 72) 104),Z5773,(R u104 (R u72 Z2088 72) 104),(R u104 (R u72 Z2088 72) 104)⟩,⟨Z2778,Z6796,Z2778,Z2778⟩⟩,⟨⟨(R u72 Z276 72),Z3863,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u90 Z1351 90),(R Z5157 u78 78),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u43 Z2251 43),Z6062,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2971 u26 26),(R (R Z7176 u16 16) u88 88),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4322 u22 22) u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1608,Z5287,Z1608,Z1608⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6289 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3158,(R Z7392 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4648,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z1875 104),(R Z5490 u22 22),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2638,Z6570,Z2638,Z2638⟩,⟨Z3439,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u88 88),Z5051,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2175,Z5842,Z2175,Z2175⟩,⟨(R u23 Z2802 23),Z6886,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R Z352 u87 87),Z3885,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1450 90),(R Z5177 u78 78),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2307 45),(R Z6124 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2999,(R Z7300 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z614,(R (R Z4490 u27 27) u91 91),Z614,Z614⟩,⟨(R Z1672 u88 88),(R (R Z5357 u27 27) u91 91),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2508 113),(R (R Z6346 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3209,(R (R Z7443 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u90 Z927 90),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1943,(R (R Z5673 u27 27) u91 91),Z1943,Z1943⟩,⟨Z2667,Z6638,Z2667,Z2667⟩,⟨Z3495,(R (R Z7790 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3793,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u23 Z1166 23),(R Z5072 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2214 43),Z5958,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2838 u87 87),(R Z6980 u88 88),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1507 93),Z5198,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2325 109),Z6178,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3073 u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4506 u27 27) u91 91),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1754,Z5386,Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z6440,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3321,(R Z7509 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z995,Z4933,Z995,Z995⟩,⟨(R u104 Z1982 104),(R (R Z5690 u27 27) u91 91),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u49 Z2692 49),Z6702,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3598,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1000,Z4942,Z1000,Z1000⟩,⟨Z1994,(R (R Z5695 u27 27) u91 91),Z1994,Z1994⟩,⟨(R u113 Z2714 113),(R Z6719 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z176,Z3800,Z176,Z176⟩,⟨(R u23 Z1206 23),(R Z5083 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2221 43),Z5970,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2847,(R (R Z7030 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z459,(R Z4163 u78 78),Z459,Z459⟩,⟨(R u93 Z1515 93),Z5207,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2330 45),Z6198,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3078 u64 64),(R (R Z7336 u16 16) u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4511 u27 27) u91 91),Z724,Z724⟩,⟨Z1772,Z5403,Z1772,Z1772⟩,⟨(R u49 Z2531 49),(R Z6458 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3326,Z7526,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,(R (R Z4999 u27 27) u91 91),Z1029,Z1029⟩,⟨(R u104 Z2077 104),Z5760,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2764,(R Z6777 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),Z3845,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1338 90),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2240 107),Z6020,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,(R Z7113 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u90 Z501 90),Z4252,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1556 90),(R (R Z5256 u27 27) u91 91),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R Z2381 u78 78),(R Z6257 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u45 Z3119 45),(R Z7367 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u72 Z811 72),Z4586,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1837,(R (R (R Z5448 u22 22) u27 27) u91 91),Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6526,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3403,(R (R (R Z7651 u64 64) u88 88) u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,Z5031,Z1127,Z1127⟩,⟨(R u104 (R u72 Z2093 72) 104),Z5779,(R u104 (R u72 Z2093 72) 104),(R u104 (R u72 Z2093 72) 104)⟩,⟨Z2783,(R Z6826 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u23 Z314 23),Z3873,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u90 Z1356 90),(R Z5164 u78 78),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u107 Z2272 107),Z6090,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u90 Z2982 90),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z573,(R (R Z4473 u27 27) u91 91),Z573,Z573⟩,⟨Z1627,Z5304,Z1627,Z1627⟩,⟨(R Z2484 u128 128),(R Z6304 u88 88),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3180 u64 64),(R Z7399 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z883,Z4688,Z883,Z883⟩,⟨Z1883,(R Z5503 u22 22),Z1883,Z1883⟩,⟨Z2650,Z6594,Z2650,Z2650⟩,⟨Z3458,(R (R Z7704 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1153 23),Z5056,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2195,Z5856,Z2195,Z2195⟩,⟨(R u23 Z2807 23),(R Z6917 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z4076 u27 27) u91 91),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u90 Z1455 90),(R Z5182 u78 78),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2312 45),Z6138,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3016 43),(R Z7307 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4495 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1677 u88 88) u128 128),(R (R Z5362 u27 27) u91 91),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2513 113),Z6362,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3234 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z4915 u78 78),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R Z1964 u40 40),(R (R Z5678 u27 27) u91 91),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2674,Z6674,Z2674,Z2674⟩,⟨Z3521,Z7825,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3603,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R (R (R Z4954 u22 22) u27 27) u91 91),Z1004,Z1004⟩,⟨Z2015,(R (R Z5699 u27 27) u91 91),Z2015,Z2015⟩,⟨(R u113 Z2726 113),(R Z6736 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z181,Z3813,Z181,Z181⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u43 Z2225 43),Z5980,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7054 u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z470,(R Z4183 u78 78),Z470,Z470⟩,⟨Z1519,(R Z5217 u22 22),Z1519,Z1519⟩,⟨(R u45 Z2334 45),Z6218,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3098,(R (R Z7341 u16 16) u88 88),Z3098,Z3098⟩⟩,⟨⟨(R Z749 u16 16),Z4558,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1779,Z5407,Z1779,Z1779⟩,⟨(R u113 Z2551 113),(R Z6476 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,(R Z7569 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1036 u88 88),Z5013,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z2081 104),Z5764,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2771,Z6783,Z2771,Z2771⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨(R u90 Z1344 90),(R Z5149 u78 78),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u43 Z2244 43),Z6032,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2952,Z7155,Z2952,Z2952⟩⟩,⟨⟨(R u43 Z516 43),Z4280,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1572,Z5270,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6266 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3139 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u72 Z821 72),Z4604,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R Z1858 u40 40),(R (R (R Z5452 u22 22) u27 27) u91 91),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2605 113),Z6542,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3415,(R Z7660 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,Z5041,Z1139,Z1139⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5792,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2787,(R (R Z6847 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u23 Z320 23),Z3878,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1413,(R Z5168 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2276 107),Z6102,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2987 90),(R (R Z7277 u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4478 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1647 u64 64),Z5311,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2495 49),Z6322,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3189,(R Z7411 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4708,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u45 Z1899 45),(R (R Z5666 u27 27) u91 91),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2660,Z6614,Z2660,Z2660⟩,⟨Z3464,(R (R Z7747 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u23 Z1157 23),(R Z5065 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2202,Z5864,Z2202,Z2202⟩,⟨Z2821,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4108,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨(R Z1464 u91 91),(R Z5187 u78 78),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u109 Z2316 109),Z6160,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3033 107),(R Z7311 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4499 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5376,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),Z6382,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3258 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z4919 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1968,(R (R Z5683 u27 27) u91 91),Z1968,Z1968⟩,⟨Z2678,(R (R Z6686 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3546,(R (R Z7845 u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,(R Z4963 u22 22),Z1008,Z1008⟩,⟨(R Z2021 u40 40),(R (R Z5703 u27 27) u91 91),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2737,(R Z6764 u16 16),Z2737,Z2737⟩⟩,⟨⟨Z187,Z3823,Z187,Z187⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z5099 u22 22) u78 78),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2229 107),Z5990,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u104 Z2869 104),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z480 u26 26),Z4190,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R (R Z1544 u22 22) u26 26) u29 29),(R (R Z5248 u27 27) u91 91),(R (R (R Z1544 u22 22) u26 26) u29 29),(R (R (R Z1544 u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2338 45),(R (R Z6230 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3102,(R Z7353 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z772,Z4566,Z772,Z772⟩,⟨(R u43 Z1789 43),Z5411,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,(R (R Z7604 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1041 u88 88),Z5017,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u72 Z2085 72) 104),Z5769,(R u104 (R u72 Z2085 72) 104),(R u104 (R u72 Z2085 72) 104)⟩,⟨Z2775,Z6791,Z2775,Z2775⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3860,(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨(R u90 Z1348 90),(R Z5153 u78 78),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2248 43),Z6048,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2963,(R (R Z7171 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u43 Z530 43),Z4298,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u23 Z1592 23),Z5276,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6284 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7389 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4628,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1863 u40 40),(R Z5482 u22 22),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2626,Z6562,Z2626,Z2626⟩,⟨Z3433,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),Z5048,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5838,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u23 Z2796 23),(R (R Z6877 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u72 Z331 72),Z3882,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1433,(R Z5173 u78 78),Z1433,Z1433⟩,⟨(R u45 Z2299 45),Z6114,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2991 90),(R Z7293 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z608,(R (R Z4484 u27 27) u91 91),Z608,Z608⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5354 u27 27) u91 91),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6338,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3206 u128 128),(R Z7431 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u90 Z923 90),(R Z4904 u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u109 Z1925 109),(R (R Z5670 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2664,(R (R Z6626 u64 64) u128 128),Z2664,Z2664⟩,⟨Z3489,Z7774,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3771,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u23 Z1162 23),(R Z5069 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2206,Z5869,Z2206,Z2206⟩,⟨(R Z2835 u87 87),(R (R Z6958 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4127 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1497 93),(R Z5191 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),(R Z6170 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3052,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z677,(R (R Z4503 u27 27) u91 91),Z677,Z677⟩,⟨Z1746,Z5381,Z1746,Z1746⟩,⟨(R u49 Z2523 49),Z6394,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3263,(R Z7502 u88 88),Z3263,Z3263⟩⟩,⟨⟨Z992,Z4927,Z992,Z992⟩,⟨Z1975,(R (R Z5687 u27 27) u91 91),Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z6696,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3553,(R (R Z7852 u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,(R (R Z4995 u27 27) u91 91),Z1019,Z1019⟩,⟨(R u104 Z2032 104),(R (R Z5707 u27 27) u91 91),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨(R Z2756 u22 22),(R Z6769 u16 16),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1334 90),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u107 Z2234 107),Z6012,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2898 49),Z7098,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z489,(R (R Z4208 u27 27) u91 91),Z489,Z489⟩,⟨(R u93 Z1549 93),(R (R Z5252 u27 27) u91 91),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2358 109),(R Z6244 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3108 45),(R Z7362 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z776,Z4576,Z776,Z776⟩,⟨(R u107 Z1819 107),(R (R (R Z5444 u22 22) u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2575,Z6502,Z2575,Z2575⟩,⟨Z3376,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z5024,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z2089 104),Z5774,(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2779,Z6801,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z285 72),Z3864,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u90 Z1352 90),(R Z5158 u78 78),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2252 43),Z6066,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2973,(R Z7181 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4323 u22 22) u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1614 93),Z5289,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3163,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3163,Z3163⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4650,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 Z1876 104),(R Z5495 u22 22),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2645,Z6574,Z2645,Z2645⟩,⟨Z3451,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1149 23),Z5052,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2176,Z5845,Z2176,Z2176⟩,⟨(R u23 Z2803 23),Z6887,(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R u72 Z380 72),Z3886,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u90 Z1451 90),(R Z5178 u78 78),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2308 45),Z6126,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3002 43),(R Z7302 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z615,(R (R Z4491 u27 27) u91 91),Z615,Z615⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R Z5358 u27 27) u91 91),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2509 113),(R (R Z6348 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3210 u128 128),Z7445,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z932,(R Z4911 u78 78),Z932,Z932⟩,⟨Z1949,(R (R Z5674 u27 27) u91 91),Z1949,Z1949⟩,⟨Z2669,Z6640,Z2669,Z2669⟩,⟨Z3496,(R (R Z7793 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3794,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u23 Z1167 23),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2216 43),Z5960,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2839 u87 87),(R (R (R Z6981 u64 64) u88 88) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1509 93),Z5202,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2326 109),(R Z6186 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3074 u64 64),(R (R Z7332 u16 16) u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4507 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1755,Z5389,Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3322,(R Z7510 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z996,Z4934,Z996,Z996⟩,⟨(R u104 Z1983 104),(R (R Z5691 u27 27) u91 91),(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2705,(R (R Z6706 u64 64) u128 128),Z2705,Z2705⟩,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3599,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1001,Z4946,Z1001,Z1001⟩,⟨Z1996,(R (R Z5696 u27 27) u91 91),Z1996,Z1996⟩,⟨(R u113 Z2718 113),Z6724,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3801,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u23 Z1208 23),(R Z5084 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2222 43),Z5972,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2853,(R (R Z7035 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z460,(R Z4166 u78 78),Z460,Z460⟩,⟨(R u93 Z1516 93),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2331 45),Z6202,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3087,(R (R Z7338 u16 16) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4512 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1774,Z5404,Z1774,Z1774⟩,⟨(R u49 Z2532 49),(R Z6460 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3328,(R (R Z7538 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1030,(R (R Z5000 u27 27) u91 91),Z1030,Z1030⟩,⟨(R u104 Z2078 104),Z5761,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2768,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1341 90),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2241 107),Z6022,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4265 u27 27) u91 91),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1558 90),(R (R Z5257 u27 27) u91 91),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6258 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3127 u29 29),(R Z7368 u16 16),(R Z3127 u29 29),(R Z3127 u29 29)⟩⟩,⟨⟨(R u72 Z812 72),Z4588,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1841,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1841,Z1841⟩,⟨(R u113 Z2602 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3405,(R Z7652 u88 88),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,Z5032,Z1128,Z1128⟩,⟨(R u104 (R u72 Z2094 72) 104),Z5781,(R u104 (R u72 Z2094 72) 104),(R u104 (R u72 Z2094 72) 104)⟩,⟨Z2784,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z315,Z3874,Z315,Z315⟩,⟨(R u90 Z1357 90),(R Z5165 u78 78),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2273 107),Z6092,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2984,Z7257,Z2984,Z2984⟩⟩,⟨⟨Z579,(R (R Z4474 u27 27) u91 91),Z579,Z579⟩,⟨Z1630,Z5307,Z1630,Z1630⟩,⟨(R u49 Z2490 49),Z6310,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3181 u64 64),Z7401,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4692,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1887,(R (R Z5663 u27 27) u91 91),Z1887,Z1887⟩,⟨Z2651,(R (R Z6598 u64 64) u128 128),Z2651,Z2651⟩,⟨Z3460,(R (R Z7726 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1154 23),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2196,Z5858,Z2196,Z2196⟩,⟨Z2815,(R Z6918 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z4084,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨Z1456,(R Z5183 u78 78),Z1456,Z1456⟩,⟨(R u109 Z2313 109),Z6140,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3021 u27 27),(R (R Z7308 u16 16) u88 88),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4496 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5373,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),Z6366,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3235 u64 64),Z7469,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z4916 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R Z1965 u40 40),(R (R Z5679 u27 27) u91 91),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2675,Z6676,Z2675,Z2675⟩,⟨Z3522,Z7827,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z4958 u22 22),Z1005,Z1005⟩,⟨(R Z2017 u40 40),(R (R Z5700 u27 27) u91 91),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2731,Z6745,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z184 72),Z3814,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1254,(R (R Z5094 u22 22) u78 78),Z1254,Z1254⟩,⟨(R u107 Z2226 107),(R Z5982 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7056 u16 16) u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z472,(R Z4184 u78 78),Z472,Z472⟩,⟨Z1535,(R Z5218 u22 22),Z1535,Z1535⟩,⟨(R u45 Z2335 45),Z6220,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3099 u128 128),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z750,Z4560,Z750,Z750⟩,⟨Z1780,Z5408,Z1780,Z1780⟩,⟨(R u113 Z2552 113),(R Z6478 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,(R Z7576 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3658,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1037 u88 88),Z5014,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u72 Z2082 72) 104),Z5766,(R u104 (R u72 Z2082 72) 104),(R u104 (R u72 Z2082 72) 104)⟩,⟨Z2772,Z6786,Z2772,Z2772⟩⟩,⟨⟨Z247,Z3855,Z247,Z247⟩,⟨(R u90 Z1345 90),(R Z5150 u78 78),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u43 Z2245 43),Z6034,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2957,(R (R Z7157 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u43 Z519 43),Z4290,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u23 Z1580 23),Z5271,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6276 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7381 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z822,Z4608,Z822,Z822⟩,⟨(R Z1859 u40 40),(R (R (R Z5453 u22 22) u27 27) u91 91),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2614 113),Z6550,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3417,(R Z7662 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,Z5042,Z1140,Z1140⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5802,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2789,(R (R Z6855 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R Z322 u8 8),Z3879,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1430,(R Z5170 u78 78),Z1430,Z1430⟩,⟨(R u107 Z2277 107),(R Z6108 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2988 90),Z7285,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4480 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R (R Z5315 u22 22) u27 27) u91 91),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z6330,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3201,(R Z7424 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u90 Z920 90),Z4716,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1913,(R (R Z5667 u27 27) u91 91),Z1913,Z1913⟩,⟨Z2661,Z6618,Z2661,Z2661⟩,⟨Z3465,(R (R Z7762 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z149,Z3764,Z149,Z149⟩,⟨(R u23 Z1158 23),(R Z5066 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2203,Z5866,Z2203,Z2203⟩,⟨Z2827,Z6932,Z2827,Z2827⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z4114,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u93 Z1493 93),(R Z5188 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6162,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3037 107),(R Z7315 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4500 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5377,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z6384,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3260 u128 128),(R (R Z7485 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z989,(R Z4920 u78 78),Z989,Z989⟩,⟨(R Z1969 u40 40),(R (R Z5684 u27 27) u91 91),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2679,(R (R Z6688 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3547,(R (R Z7847 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,(R (R Z4992 u27 27) u91 91),Z1009,Z1009⟩,⟨Z2022,(R (R Z5704 u27 27) u91 91),Z2022,Z2022⟩,⟨Z2745,(R Z6765 u16 16),Z2745,Z2745⟩⟩,⟨⟨Z191,Z3826,Z191,Z191⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R (R Z5128 u27 27) u78 78) u91 91),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2230 107),Z5994,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u104 Z2872 104),Z7079,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4205 u27 27) u91 91),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1545 u22 22) u26 26),(R (R Z5249 u27 27) u91 91),(R (R Z1545 u22 22) u26 26),(R (R Z1545 u22 22) u26 26)⟩,⟨(R u45 Z2339 45),(R (R Z6232 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3103 u128 128),(R Z7354 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z773,Z4568,Z773,Z773⟩,⟨(R u43 Z1801 43),Z5412,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2556 113),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3372,(R (R Z7626 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,Z5018,Z1042,Z1042⟩,⟨(R u104 Z2086 104),Z5770,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2776,(R (R Z6792 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R Z272 u22 22),Z3861,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1349 90),(R Z5154 u78 78),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2249 43),(R Z6054 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2968 u26 26),(R Z7173 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z542 107),Z4300,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1601 93),Z5280,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2435,(R Z6286 u16 16),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7390 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4632,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1866,(R Z5483 u22 22),Z1866,Z1866⟩,⟨Z2628,(R (R Z6566 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3434,(R Z7679 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1145 u88 88),Z5049,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5839,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u23 Z2797 23),(R (R Z6882 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u72 Z333 72),Z3883,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R Z1435 u26 26) u27 27),(R Z5174 u78 78),(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u45 Z2300 45),Z6116,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2992 90),(R (R Z7295 u16 16) u88 88),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z612,(R (R Z4488 u27 27) u91 91),Z612,Z612⟩,⟨Z1654,(R (R Z5355 u27 27) u91 91),Z1654,Z1654⟩,⟨(R u113 Z2506 113),Z6340,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3207 u128 128),(R Z7432 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u90 Z924 90),(R Z4905 u78 78),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u109 Z1930 109),(R (R Z5671 u27 27) u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2665,(R (R Z6628 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3491,(R (R Z7775 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3773,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u23 Z1164 23),(R Z5070 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2212 43),Z5954,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2836 u87 87),(R Z6975 u88 88),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u93 Z1503 93),(R Z5192 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2323 109),(R Z6172 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3056,(R (R Z7320 u16 16) u88 88),Z3056,Z3056⟩⟩,⟨⟨Z679,(R (R Z4504 u27 27) u91 91),Z679,Z679⟩,⟨Z1748,Z5382,Z1748,Z1748⟩,⟨(R u49 Z2524 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R Z7503 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z993,Z4928,Z993,Z993⟩,⟨(R u104 Z1980 104),(R (R Z5688 u27 27) u91 91),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R u49 Z2687 49),(R (R Z6698 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z4996 u27 27) u91 91),Z1023,Z1023⟩,⟨Z2038,Z5753,Z2038,Z2038⟩,⟨(R Z2757 u22 22),(R Z6770 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1335 90),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2237 107),Z6014,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2902 49),(R Z7108 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u90 Z495 90),Z4220,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u93 (R u90 Z1550 90) 93),(R (R Z5253 u27 27) u91 91),(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u109 Z2360 109),(R (R Z6248 u16 16) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3111 45),(R Z7363 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u72 Z808 72),Z4578,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u107 Z1828 107),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),Z6506,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3378,(R Z7643 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),Z5025,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 (R u72 Z2090 72) 104),Z5775,(R u104 (R u72 Z2090 72) 104),(R u104 (R u72 Z2090 72) 104)⟩,⟨Z2780,(R (R Z6805 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z289 72),Z3866,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u90 Z1353 90),(R Z5159 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2269 107),Z6074,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2976 90),(R Z7183 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4324 u22 22) u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5298,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3165,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3165,Z3165⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1877,(R Z5496 u22 22),Z1877,Z1877⟩,⟨Z2646,Z6582,Z2646,Z2646⟩,⟨Z3452,(R Z7685 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1150 23),Z5053,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2177,Z5846,Z2177,Z2177⟩,⟨Z2804,(R Z6889 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u72 Z381 72),(R (R Z4073 u27 27) u91 91),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u90 Z1452 90),(R Z5179 u78 78),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2309 45),Z6128,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3005 43),(R Z7304 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z616,(R (R Z4492 u27 27) u91 91),Z616,Z616⟩,⟨(R Z1674 u128 128),(R (R Z5359 u27 27) u91 91),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2510 113),Z6352,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3211,Z7448,Z3211,Z3211⟩⟩,⟨⟨Z936,(R Z4912 u78 78),Z936,Z936⟩,⟨Z1950,(R (R Z5675 u27 27) u91 91),Z1950,Z1950⟩,⟨Z2670,Z6642,Z2670,Z2670⟩,⟨Z3498,(R (R Z7795 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3795,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u23 Z1168 23),(R Z5079 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2217 43),Z5962,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2840,(R (R Z7008 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),(R Z4152 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1510 93),Z5203,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2327 109),(R Z6188 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3075 u64 64),(R (R Z7333 u16 16) u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4508 u27 27) u91 91),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1756,Z5391,Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3323,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z997,Z4935,Z997,Z997⟩,⟨(R u104 Z1985 104),(R (R Z5692 u27 27) u91 91),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨(R u113 Z2708 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3601,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1002,Z4947,Z1002,Z1002⟩,⟨Z2008,(R (R Z5697 u27 27) u91 91),Z2008,Z2008⟩,⟨(R u113 Z2719 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3810,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u23 Z1210 23),(R Z5085 u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u43 Z2223 43),Z5974,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7041 u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z463,(R Z4168 u78 78),Z463,Z463⟩,⟨(R u93 Z1517 93),(R Z5212 u22 22),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2332 45),Z6206,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3093,(R (R Z7339 u16 16) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R Z747 u16 16),Z4554,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1775,Z5405,Z1775,Z1775⟩,⟨(R u113 Z2549 113),(R Z6464 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3337,Z7564,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3653,Z35,Z35⟩,⟨Z1031,(R (R Z5001 u27 27) u91 91),Z1031,Z1031⟩,⟨(R u104 (R u72 Z2079 72) 104),Z5762,(R u104 (R u72 Z2079 72) 104),(R u104 (R u72 Z2079 72) 104)⟩,⟨Z2769,Z6779,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1342 90),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2242,(R (R Z6026 u64 64) u128 128),Z2242,Z2242⟩,⟨Z2947,(R (R Z7144 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4267 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1560,Z5268,Z1560,Z1560⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6260 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3134 109),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z813,Z4592,Z813,Z813⟩,⟨Z1847,(R (R (R Z5450 u22 22) u27 27) u91 91),Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6534,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3412,(R Z7657 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1130,Z5038,Z1130,Z1130⟩,⟨(R u104 (R u72 Z2095 72) 104),Z5785,(R u104 (R u72 Z2095 72) 104),(R u104 (R u72 Z2095 72) 104)⟩,⟨Z2785,Z6840,Z2785,Z2785⟩⟩,⟨⟨(R u23 Z317 23),Z3875,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u90 Z1358 90),(R Z5166 u78 78),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2274 107),Z6094,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2985 90),(R (R Z7264 u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4475 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1636,Z5308,Z1636,Z1636⟩,⟨(R u49 Z2491 49),Z6314,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3182 u64 64),Z7406,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4696,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1890,(R (R Z5664 u27 27) u91 91),Z1890,Z1890⟩,⟨Z2652,(R (R Z6600 u64 64) u128 128),Z2652,Z2652⟩,⟨Z3462,Z7733,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1155 23),(R Z5063 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2199,Z5859,Z2199,Z2199⟩,⟨Z2816,(R (R Z6920 u16 16) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u72 Z390 72),Z4088,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1458,(R Z5185 u78 78),Z1458,Z1458⟩,⟨(R u109 Z2314 109),Z6142,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3028 107),(R Z7309 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4497 u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5374,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),Z6370,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3236 u64 64),Z7471,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),(R Z4917 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1966 u40 40),(R (R Z5681 u27 27) u91 91),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2676,Z6678,Z2676,Z2676⟩,⟨Z3536,(R (R Z7829 u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,(R Z4960 u22 22),Z1006,Z1006⟩,⟨(R Z2018 u40 40),(R (R Z5701 u27 27) u91 91),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2734,(R (R Z6747 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z185 72),Z3816,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R Z5096 u22 22) u78 78),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2227 107),(R Z5984 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7059 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z474,(R Z4186 u78 78),Z474,Z474⟩,⟨(R (R (R Z1540 u22 22) u26 26) u29 29),(R Z5219 u22 22),(R (R (R Z1540 u22 22) u26 26) u29 29),(R (R (R Z1540 u22 22) u26 26) u29 29)⟩,⟨(R u45 Z2336 45),Z6222,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3100 u128 128),(R Z7344 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z756,Z4562,Z756,Z756⟩,⟨Z1781,Z5409,Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R Z6484 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3353,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3660,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1038 u88 88),Z5015,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z2083 104),Z5767,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2773,Z6788,Z2773,Z2773⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3858,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u90 Z1346 90),(R Z5151 u78 78),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u43 Z2246 43),(R Z6040 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2958,Z7164,Z2958,Z2958⟩⟩,⟨⟨(R u43 Z521 43),Z4294,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u23 Z1581 23),Z5272,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3143 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u72 Z823 72),Z4616,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1861,(R Z5477 u22 22),Z1861,Z1861⟩,⟨(R u113 Z2616 113),Z6554,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3418,(R (R (R Z7666 u64 64) u88 88) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z87,Z3713,Z87,Z87⟩,⟨(R Z1142 u88 88),Z5044,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5826,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u23 Z2794 23),(R (R Z6862 u64 64) u128 128),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R u72 Z328 72),Z3880,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1431,(R Z5171 u78 78),Z1431,Z1431⟩,⟨(R u107 Z2278 107),Z6110,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2989,(R (R Z7286 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4481 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5324 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),Z6332,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3202,(R Z7426 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z921,Z4720,Z921,Z921⟩,⟨(R u109 Z1918 109),(R (R Z5668 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2662,Z6620,Z2662,Z2662⟩,⟨Z3467,(R (R Z7765 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z157,Z3765,Z157,Z157⟩,⟨(R u23 Z1160 23),(R Z5067 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2204,Z5867,Z2204,Z2204⟩,⟨Z2830,Z6939,Z2830,Z2830⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4116,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u93 Z1494 93),(R Z5189 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3042 107),(R Z7316 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4501 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1731,Z5378,Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z6386,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3261 u128 128),(R (R Z7487 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z990,(R Z4922 u22 22),Z990,Z990⟩,⟨(R u104 Z1970 104),(R (R Z5685 u27 27) u91 91),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2680,Z6690,Z2680,Z2680⟩,⟨Z3548,(R (R Z7848 u64 64) u128 128),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,(R (R Z4993 u27 27) u91 91),Z1017,Z1017⟩,⟨(R u104 Z2025 104),(R (R Z5705 u27 27) u91 91),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2746,(R Z6766 u16 16),Z2746,Z2746⟩⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2232 107),Z6002,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u104 Z2878 104),(R (R Z7081 u64 64) u128 128),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4206 u27 27) u91 91),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u93 (R u90 Z1546 90) 93),(R (R Z5250 u27 27) u91 91),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u109 Z2356 109),(R Z6236 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3104 u128 128),(R Z7357 u16 16),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z774,Z4572,Z774,Z774⟩,⟨(R u43 Z1802 43),Z5413,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2557 113),Z6494,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,Z7630,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1067 u22 22) u29 29),Z5020,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R u104 Z2087 104),Z5772,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2777,(R Z6794 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3862,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨(R u90 Z1350 90),(R Z5156 u78 78),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u43 Z2250 43),(R Z6056 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2970 u26 26),(R Z7174 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z545 107),Z4307,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1602 93),Z5283,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6288 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4644,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 Z1874 104),(R Z5485 u22 22),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2636,(R (R Z6568 u64 64) u128 128),Z2636,Z2636⟩,⟨Z3436,(R Z7680 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,Z5050,Z1146,Z1146⟩,⟨Z2155,Z5841,Z2155,Z2155⟩,⟨Z2801,(R (R Z6883 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u72 Z335 72),Z3884,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R Z1437 u26 26) u27 27),(R Z5176 u78 78),(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u45 Z2301 45),Z6120,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2993,(R Z7298 u16 16),Z2993,Z2993⟩⟩,⟨⟨Z613,(R (R Z4489 u27 27) u91 91),Z613,Z613⟩,⟨Z1657,(R (R Z5356 u27 27) u91 91),Z1657,Z1657⟩,⟨(R u113 Z2507 113),Z6342,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3208 u128 128),(R (R (R Z7433 u64 64) u88 88) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4906 u22 22) u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1939,(R (R Z5672 u27 27) u91 91),Z1939,Z1939⟩,⟨Z2666,Z6634,Z2666,Z2666⟩,⟨Z3493,(R (R Z7781 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3774,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u23 Z1165 23),(R Z5071 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2213 43),Z5956,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2837 u87 87),(R Z6977 u88 88),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z429,(R (R (R Z4142 u27 27) u78 78) u91 91),Z429,Z429⟩,⟨(R u93 Z1506 93),(R (R Z5196 u27 27) u91 91),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2324 109),Z6174,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3067,(R Z7327 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z688,(R (R Z4505 u27 27) u91 91),Z688,Z688⟩,⟨Z1749,Z5383,Z1749,Z1749⟩,⟨(R u49 Z2525 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3318,(R Z7507 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z994,Z4932,Z994,Z994⟩,⟨(R u104 Z1981 104),(R (R Z5689 u27 27) u91 91),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u49 Z2688 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1024,(R (R Z4997 u27 27) u91 91),Z1024,Z1024⟩,⟨Z2048,Z5754,Z2048,Z2048⟩,⟨(R Z2759 u22 22),(R Z6774 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u1 Z205 1),Z3831,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u90 Z1336 90),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2238 107),Z6016,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2908 49),(R Z7109 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u90 Z499 90),Z4224,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u93 (R u90 Z1552 90) 93),(R (R Z5254 u27 27) u91 91),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u109 Z2361 109),(R Z6252 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3113 45),(R Z7365 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z809,Z4582,Z809,Z809⟩,⟨(R u107 Z1830 107),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),Z6514,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3380,(R Z7644 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3683,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u87 87),Z5027,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u104 (R u72 Z2091 72) 104),Z5777,(R u104 (R u72 Z2091 72) 104),(R u104 (R u72 Z2091 72) 104)⟩,⟨Z2781,(R Z6819 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R Z298 u78 78),Z3867,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u90 Z1354 90),(R Z5160 u78 78),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u107 Z2270 107),Z6082,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2978,(R Z7186 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R Z559 u91 91),(R Z4352 u22 22),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1625,Z5299,Z1625,Z1625⟩,⟨(R u104 Z2476 104),Z6294,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3176,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4680,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1879,(R Z5498 u22 22),Z1879,Z1879⟩,⟨Z2647,Z6586,Z2647,Z2647⟩,⟨Z3454,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1151 23),Z5054,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2178,Z5853,Z2178,Z2178⟩,⟨(R u23 Z2805 23),Z6898,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z4074 u27 27) u91 91),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u90 Z1453 90),(R Z5180 u78 78),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2310 45),Z6130,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3007 43),(R Z7305 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z617,(R (R Z4493 u27 27) u91 91),Z617,Z617⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z5360 u27 27) u91 91),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6356 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3222,(R (R Z7452 u64 64) u128 128),Z3222,Z3222⟩⟩,⟨⟨(R Z960 u27 27),(R Z4913 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1953,(R (R Z5676 u27 27) u91 91),Z1953,Z1953⟩,⟨Z2671,Z6646,Z2671,Z2671⟩,⟨Z3501,(R (R Z7796 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3797,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u23 Z1170 23),(R Z5080 u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u43 Z2218 43),(R Z5966 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2841,(R (R Z7015 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),(R Z4156 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1513 93),Z5204,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2328 109),Z6190,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3076,(R (R Z7334 u16 16) u88 88),Z3076,Z3076⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4509 u27 27) u91 91),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1768,Z5393,Z1768,Z1768⟩,⟨(R u49 Z2529 49),(R Z6450 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3324,Z7522,Z3324,Z3324⟩⟩,⟨⟨Z998,Z4936,Z998,Z998⟩,⟨Z1986,(R (R Z5693 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u113 Z2712 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3582⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34443 ok34443)
