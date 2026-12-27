import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s33182 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 134153170223166) (lf 90117)) (node (lf 128104447385737) (lf 14227767324) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285601153036) (lf 113261912113206) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726091) (lf 93467883945996) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 3252619) (lf 10403029131) (lf 10403029131)) (node (lf 7449485327) (lf 8855211861385427648542) (lf 7449485327) (lf 7449485327)) (node (lf 9003002018649834406084) (lf 138555109113976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662138928) (lf 6936723450620822208532) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46731190509587) (lf 100066497314868) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322663) (lf 9372026940224896368670) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728715) (lf 9298239993616737894484) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164312) (lf 12617777212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8191210140627843072142) (lf 1080987068958376032) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 869299194305052832) (lf 7600977387255553949740) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047258149) (lf 6936714436824497684488) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 6567833617236861780010) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 927851479636181020) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322920488879339946054) (lf 9298077847537477845046) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 110016382146554406048989228) (lf 104463000387596) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797121271134789642) (lf 3359103) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 62125695672361) (lf 7084369466302363254814) (lf 62125695672361) (lf 62125695672361)) (node (lf 1827033) (lf 8855365002464456196160) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 7010609506107596963860) (lf 16443662515) (lf 16443662515))) (node (node (lf 253975) (lf 12214255651) (lf 253975) (lf 253975)) (node (lf 35738221912093) (lf 112161460944936) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241755165) (lf 116009483894820) (lf 6241755165) (lf 6241755165)) (node (lf 17114833147) (lf 6936741473815424745508) (lf 17114833147) (lf 17114833147))) (node (node (lf 29140078370853) (lf 1080950779503951900) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 1135007169977434164) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 8781442887394336833544) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 8707718980185845383210) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723149) (lf 1135020364117164060) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174932169) (lf 139650862661696) (lf 16174932169) (lf 16174932169)) (node (lf 8855504637150434525356) (lf 90169483231246) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113810124955787) (lf 1597468) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289920812058490978322) (lf 139648580960286) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 729173) (lf 9298077857433082495048) (lf 729173) (lf 729173)) (node (lf 139104933028083) (lf 855774099891798052) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 14227767363) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 8855355982071061905448) (lf 4362592287) (lf 4362592287)) (node (lf 1826975) (lf 1004399485335765034) (lf 1826975) (lf 1826975)) (node (lf 139105067180221) (lf 9002812838871671652388) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 100616656707719) (lf 11543085084) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 1008911876090232884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 6272559594774731063308) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 103365904662576) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 756691602306826270) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 131955220676686) (lf 696403) (lf 696403)) (node (lf 140203907735759) (lf 747685509006147604) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1450125) (lf 878307491057238046) (lf 1450125) (lf 1450125)) (node (lf 11363716799950764670996) (lf 8855355976573503766558) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1007709) (lf 9150666036628746534988) (lf 1007709) (lf 1007709)) (node (lf 8523800691) (lf 1098971778305130538) (lf 8523800691) (lf 8523800691))) (node (node (lf 85837127663780156267462668) (lf 1008913531800387648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 1116987273641361452) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 720652915320127496) (lf 1876163) (lf 1876163)) (node (lf 140204578824383) (lf 6936741474914936373286) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727649128457) (lf 138546787024924) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 1080980466318344244) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 10738565132) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 129754318340146) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 129757942218856) (lf 1138821)) (node (lf 15637749897) (lf 16912449564) (lf 15637749897) (lf 15637749897)) (node (lf 112713566560397) (lf 136351656640566) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 7231916387398939181068) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 4228210703) (lf 10603626526) (lf 4228210703) (lf 4228210703)) (node (lf 9003002017000365523092) (lf 7600959383852160712768) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 6936741465019331723284) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5704491029) (lf 548916) (lf 5704491029) (lf 5704491029)) (node (lf 16711606441) (lf 94569274638376) (lf 16711606441) (lf 16711606441)) (node (lf 1663131) (lf 9372063005305799114848) (lf 1663131) (lf 1663131)) (node (lf 1693419988264484952) (lf 1071984265401319528) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 123708011454623) (lf 1144046259834699888) (lf 123708011454623) (lf 123708011454623)) (node (lf 1614019) (lf 9150512896649229615148) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 6494001586253917896712) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 8560081977201117233194) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898317) (lf 1135017065582231580) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644899552838074382) (lf 9371900852629469298742) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091627) (lf 127552744914956) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13758472331) (lf 3473791) (lf 13758472331) (lf 13758472331)) (node (lf 106114751766697) (lf 7822239229252087496734) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728711) (lf 9371900858127027437632) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 103364025614356) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 918841538581725238) (lf 10671546515) (lf 10671546515)) (node (lf 68723570810925) (lf 131952670539816) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980386013) (lf 122607493185586) (lf 16980386013) (lf 16980386013)) (node (lf 17114816747) (lf 8707628904894762926116) (lf 17114816747) (lf 17114816747))) (node (node (lf 88255274414894044026257412) (lf 92362466721820) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 13690830900) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 8560136001704948105224) (lf 7449927719) (lf 7449927719)) (node (lf 3490073) (lf 127554758180906) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 1117009263874179100) (lf 103915460059301) (lf 103915460059301)) (node (lf 1974479) (lf 131954818023496) (lf 1974479) (lf 1974479)) (node (lf 1957999) (lf 93468018163726) (lf 1957999) (lf 1957999))) (node (node (lf 11879440525) (lf 116559171977244) (lf 11879440525) (lf 11879440525)) (node (lf 133052920774802) (lf 7822284265248361283614) (lf 133052920774802) (lf 133052920774802)) (node (lf 8120901705) (lf 8855392028460266979400) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028053) (lf 11007164452) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2080595987) (lf 16107044899) (lf 2080595987) (lf 2080595987)) (node (lf 8523341879) (lf 9150593959243499175976) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 14966669354) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054703836) (lf 8707709969688055742500) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8486322021408760414342) (lf 1080958476085461020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101532535098123534404) (lf 918844280247222324) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66527500738633) (lf 81373255860236) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227941) (lf 8781505959779352690736) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751537157) (lf 3342701) (lf 2751537157) (lf 2751537157)) (node (lf 8707709976289488486540) (lf 7527028273677414498334) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 123159530176596) (lf 1728707) (lf 1728707)) (node (lf 1144046262788374758) (lf 846764700808478740) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1450145) (lf 1080950779504255006) (lf 1450145) (lf 1450145)) (node (lf 11437512780695877238806) (lf 7822347315643144585246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 679963) (lf 9372062994310682837068) (lf 679963) (lf 679963)) (node (lf 7986798647) (lf 882802294725836848) (lf 7986798647) (lf 7986798647))) (node (node (lf 10551960982613777399830) (lf 1144021520621748288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702576) (lf 105564659515436) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892547) (lf 6124985639985762959368) (lf 1892547) (lf 1892547)) (node (lf 1148555359906676926) (lf 96768163708966) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 128104447402149) (lf 900819985864507420) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302214667) (lf 1080987063388209204) (lf 5302214667) (lf 5302214667)) (node (lf 136904835670185) (lf 7010501415318493364236) (lf 136904835670185) (lf 136904835670185)) (node (lf 3350935) (lf 104466221613116) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3539273) (lf 134156257230956) (lf 1138823)) (node (lf 128654404575394) (lf 927847081589604380) (lf 128654404575394) (lf 128654404575394)) (node (lf 15906611405) (lf 7527136373262611120182) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930667) (lf 96766418878476) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449600015) (lf 927828389891833886) (lf 7449600015) (lf 7449600015)) (node (lf 680007) (lf 9371846814931498893376) (lf 680007) (lf 680007)) (node (lf 16175177961) (lf 7010555462912068419604) (lf 16175177961) (lf 16175177961))) (node (node (lf 10000416900) (lf 116561319460916) (lf 10000416900) (lf 10000416900)) (node (lf 16644571318) (lf 1008898681950601256) (lf 16644571318) (lf 16644571318)) (node (lf 6510321749) (lf 9372081028500401651824) (lf 6510321749) (lf 6510321749)) (node (lf 16712114409) (lf 15973220462) (lf 16712114409) (lf 16712114409))) (node (node (lf 319523) (lf 819741997224149020) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 9150666019036560490540) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 6494019600652427411464) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 8707664936990316838954) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 1008918473160097820) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532717199) (lf 109964048269376) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823917) (lf 130851279847436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891447050372) (lf 107212987154460) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686381) (lf 105563719991326) (lf 16174686381) (lf 16174686381)) (node (lf 2023623) (lf 9371954901322555981888) (lf 2023623) (lf 2023623)) (node (lf 68727597867093) (lf 129752305074196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 12886237248) (lf 12282159239) (lf 12282159239)) (node (lf 12886450348) (lf 7600923341861002149928) (lf 12886450348) (lf 12886450348)) (node (lf 1135030266232471756) (lf 1728672) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 14020088513050675347548) (lf 6936768495413189017636) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412490009117514285188) (lf 918826688060915740) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 16107044916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 104462731952136) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 134151828045866) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 1117015860944044060) (lf 130303739125901) (lf 130303739125901)) (node (lf 16175079629) (lf 116561923440716) (lf 16175079629) (lf 16175079629)) (node (lf 8523751535) (lf 7231970431693979353102) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879587983) (lf 136352529055772) (lf 11879587983) (lf 11879587983)) (node (lf 64325524299827) (lf 9298023791147809767454) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564368585) (lf 9372026963314640552008) (lf 14564368585) (lf 14564368585)) (node (lf 1135043461982863588) (lf 11141382182) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86871821664394) (lf 16644595832) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200686117047) (lf 9372026945722454507560) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013431976714764448) (lf 14966718512) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 9335178535360133824700) (lf 104464611000356) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 22542605918217) (lf 105557411659804) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098123517960) (lf 1117004865827602484) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66527500509225) (lf 792721504743063564) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227943) (lf 127555160834096) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11342520455) (lf 3457393) (lf 11342520455) (lf 11342520455)) (node (lf 4228259883) (lf 9150341752166807830558) (lf 4228259883) (lf 4228259883)) (node (lf 64327135043605) (lf 139652204838996) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144045712696983758) (lf 6272631656766815633428) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10134659219) (lf 11275624488) (lf 10134659219) (lf 10134659219)) (node (lf 12282388631) (lf 9150539910550412492830) (lf 12282388631) (lf 12282388631)) (node (lf 104576584825608356753915930) (lf 9298113889528636407886) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712130743) (lf 11812470832) (lf 16712130743) (lf 16712130743))) (node (node (lf 105014166282395) (lf 1080976073842098252) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691421873) (lf 116559775957036) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925283) (lf 765699906710355976) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 103365233573926) (lf 3227907) (lf 3227907))) (node (node (lf 11342766217) (lf 1008906378532012060) (lf 11342766217) (lf 11342766217)) (node (lf 13893197963) (lf 1117024657037197364) (lf 13893197963) (lf 13893197963)) (node (lf 9150634525732254580904) (lf 91268860657676) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473729) (lf 8781695117560772362300) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 1116998268757737500) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 8265042165009354391606) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 8560136003903971360780) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 1116979577059967006) (lf 7583703085) (lf 7583703085)) (node (lf 581655) (lf 9298077853035035983936) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 96766955749396) (lf 7852679219) (lf 7852679219))) (node (node (lf 116558232961156) (lf 138546787024931) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 7379517376979811090472) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 14966423564) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 8560036937906308562980) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 918821190502694940) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 927841584031383604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 6936768480020026228744) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 8707709972986590625834) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416781) (lf 1144026463994478620) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101190349) (lf 123158187999296) (lf 15101190349) (lf 15101190349)) (node (lf 130307497500845) (lf 792721504877281294) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480971) (lf 107214597963804) (lf 10671480971) (lf 10671480971)) (node (lf 1080969475564863656) (lf 123155906297886) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777753) (lf 9372062987713613070400) (lf 1777753) (lf 1777753)) (node (lf 68727329300533) (lf 765702107344224292) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 153937533648916) (lf 13691805772) (lf 153937533648916) (lf 153937533648916)) (node (lf 1564735) (lf 7527172394363048755240) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 1004406082002976804) (lf 778271) (lf 778271)) (node (lf 114852565098911132447113276) (lf 9002803831672416895012) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3691323431) (lf 1116985074618007580) (lf 3691323431) (lf 3691323431)) (node (lf 13893181639) (lf 900825483422728244) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 134149546344456) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 8560136023695180660784) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 130304812916909) (lf 1135039055815114780) (lf 130304812916909) (lf 130304812916909)) (node (lf 1843401) (lf 138552156323916) (lf 1843401) (lf 1843401)) (node (lf 8523735143) (lf 104463134605326) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879424137) (lf 86865915314206) (lf 11879424137) (lf 11879424137)) (node (lf 33538661720085) (lf 8265042151815214858270) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711885001) (lf 9298086866831360507980) (lf 16711885001) (lf 16711885001)) (node (lf 1135043461982748884) (lf 855777398426681386) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10478020865789331144716) (lf 17047249022) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 139650863194294) (lf 927836086473228332) (lf 139650863194294) (lf 139650863194294)) (node (lf 106994141370981130044981282) (lf 1044951124644003900) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902398014) (lf 129753378816036) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112241161) (lf 116553870114844) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 1117005965339246644) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404841) (lf 1044923083876270092) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162419) (lf 134152230699056) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1006739467) (lf 3178869) (lf 1006739467) (lf 1006739467)) (node (lf 3288653839) (lf 7379472335485979164702) (lf 3288653839) (lf 3288653839)) (node (lf 134704738771093) (lf 139653010145376) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913457) (lf 8707601874500905631764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 13087637548) (lf 12013756563) (lf 12013756563)) (node (lf 12282290327) (lf 9298167906335885885470) (lf 12282290327) (lf 12282290327)) (node (lf 1810587) (lf 9372081009808703979598) (lf 1810587) (lf 1810587)) (node (lf 17114783927) (lf 1044938478381236284) (lf 17114783927) (lf 17114783927))) (node (node (lf 105014032031895) (lf 1117009268907638868) (lf 105014032031895) (lf 105014032031895)) (node (lf 12953559217) (lf 138550008840236) (lf 12953559217) (lf 12953559217)) (node (lf 1876069) (lf 10738532360) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 127554489745446) (lf 3293443) (lf 3293443))) (node (node (lf 97318121808009) (lf 12885426204) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551661581) (lf 1144052852273938484) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 7010528436916257636364) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 130854501072956) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 127556503011396) (lf 90119)) (node (lf 11879653513) (lf 15033171996) (lf 11879653513) (lf 11879653513)) (node (lf 12249124504285601103884) (lf 116560447045686) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726059) (lf 6567833600744187363340) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3375481) (lf 11476770955) (lf 11476770955)) (node (lf 4228210727) (lf 9150359766565317345310) (lf 4228210727) (lf 4228210727)) (node (lf 8117540287063797563540) (lf 139654620758136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792527921200) (lf 8560036929110215540756) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 46732801122323) (lf 107214597963828) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653868811560468630) (lf 9298275992726942973982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 9372062998708729348180) (lf 2056403) (lf 2056403)) (node (lf 1693419988264583272) (lf 12751994942) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8191210140077751713934) (lf 1117015865977405536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1597507) (lf 8855355984270085161004) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 8560027915313891016712) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 6936768498711723900970) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3539279) (lf 872488965) (lf 872488965)) (node (lf 33538124898341) (lf 954873077803057180) (lf 33538124898341) (lf 33538124898341)) (node (lf 12322848423038629232654) (lf 9371864823832450269238) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 110016824881924623630434348) (lf 8707745985290935238668) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 81000834017453136196747268) (lf 3383707) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62126769446957) (lf 7379517371482252951582) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777863) (lf 9371873836529263165504) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 8560136008302017871892) (lf 16577880243) (lf 16577880243))) (node (node (lf 188423) (lf 12215148598) (lf 188423) (lf 188423)) (node (lf 68723839311917) (lf 113260972589096) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389369885) (lf 122606553661476) (lf 8389369885) (lf 8389369885)) (node (lf 16980599027) (lf 7010528450110397169700) (lf 16980599027) (lf 16980599027))) (node (node (lf 88253503491431971867082756) (lf 1116979577059786780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 1144014369366392884) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 96766150443016) (lf 7449944167) (lf 7449944167)) (node (lf 3408153) (lf 104465013653546) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 1144027563506122780) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695945) (lf 112163608428616) (lf 1695945) (lf 1695945)) (node (lf 9298240007368015970476) (lf 6936723447322287325198) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 927828394254614662) (lf 107215269134364) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 100067571941522) (lf 7379562407478526738462) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510288969) (lf 8855365006862502707272) (lf 6510288969) (lf 6510288969)) (node (lf 136905641320661) (lf 882795697656070180) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080612379) (lf 14228676692) (lf 2080612379) (lf 2080612379)) (node (lf 8523358271) (lf 9298077839840896450600) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 1004406082405629994) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 97867541135396) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 819747502366670982) (lf 918828887084204060) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1646665) (lf 1080969471201902644) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 6493920523659648335884) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522847) (lf 7231979457584931782704) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 92369580261406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 942163) (lf 136353267253326) (lf 942163) (lf 942163)) (node (lf 140203773485263) (lf 765699907515662356) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11879587977) (lf 1008895937332641822) (lf 11879587977) (lf 11879587977)) (node (lf 1499191) (lf 9150503881753393463326) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 9298239989218691383372) (lf 761883) (lf 761883)) (node (lf 7986896951) (lf 11409817642) (lf 7986896951) (lf 7986896951))) (node (node (lf 10478164998020038557708) (lf 1080971125838446656) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1441187619047702576) (lf 1144008871808237612) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 6936606350433440595976) (lf 1876131) (lf 1876131)) (node (lf 140204310388927) (lf 93469628776486) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 97318121824421) (lf 139646432870428) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 1117009263874179124) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 6272631652368769122316) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424567) (lf 130853829984306) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 130857453863016) (lf 1204357)) (node (lf 8560081976655523119240) (lf 17046683676) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886871693) (lf 138550679928886) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 8560081960708442816524) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 3473785) (lf 13624270987) (lf 13624270987)) (node (lf 7449600043) (lf 864777994169122846) (lf 7449600043) (lf 7449600043)) (node (lf 729159) (lf 8265042170506912530496) (lf 729159) (lf 729159)) (node (lf 16175194345) (lf 8707628896098669903892) (lf 16175194345) (lf 16175194345))) (node (node (lf 5704687637) (lf 1597492) (lf 5704687637) (lf 5704687637)) (node (lf 16711688361) (lf 11274715176) (lf 16711688361) (lf 16711688361)) (node (lf 2056347) (lf 9372081019704308629600) (lf 2056347) (lf 2056347)) (node (lf 1693419988130267224) (lf 15570567272) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 15101075617) (lf 1135043458626453624) (lf 15101075617) (lf 15101075617)) (node (lf 1630403) (lf 9150539918246993887276) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 6567788562548890320904) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 8707655929791062081578) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723179) (lf 1144024264971190300) (lf 59927477723179) (lf 59927477723179)) (node (lf 16040714443) (lf 9150593966940080570422) (lf 16040714443) (lf 16040714443)) (node (lf 139104127639725) (lf 8781713105571002810380) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11610988677) (lf 3506559) (lf 11610988677) (lf 11610988677)) (node (lf 11879686313) (lf 8264961087021922041886) (lf 11879686313) (lf 11879686313)) (node (lf 2023635) (lf 8855446067257749012544) (lf 2023635) (lf 2023635)) (node (lf 68727597867123) (lf 104463537258516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 136350717116456) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832804045) (lf 122608298491966) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 9002776810074652622884) (lf 2072701) (lf 2072701))) (node (node (lf 95119098552453) (lf 11274616860) (lf 95119098552453) (lf 95119098552453)) (node (lf 7822338331541218279556) (lf 13825065012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 8707709954294892953608) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 9003074050948594499626) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1135023662652096540) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101173961) (lf 136352864600136) (lf 15101173961) (lf 15101173961)) (node (lf 62129856929871) (lf 6936768483318561112078) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1171597) (lf 116561319460892) (lf 1171597) (lf 1171597)) (node (lf 1089971177395601554) (lf 8265006123018195828766) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 729161) (lf 9371900862525073948744) (lf 729161) (lf 729161)) (node (lf 136905641205973) (lf 765703206855852070) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2080595979) (lf 16107462768) (lf 2080595979) (lf 2080595979)) (node (lf 69823216672799) (lf 9298167911833444024360) (lf 69823216672799) (lf 69823216672799)) (node (lf 193520556818524) (lf 1004406082808283184) (lf 193520556818524) (lf 193520556818524)) (node (lf 1139548161054703804) (lf 9002857874867945439268) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1035927981061849222) (lf 1144008871808172060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101460469257547055112) (lf 954873077803057204) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66528037642313) (lf 738678309214519308) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 104465416306736) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899020805) (lf 3285391) (lf 4899020805) (lf 4899020805)) (node (lf 8707709974640019669132) (lf 7600815249972386922526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1990867) (lf 131955623329876) (lf 1990867) (lf 1990867)) (node (lf 1080995317913796814) (lf 855771900063236116) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 792721504878035080) (lf 1134996726899245086) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 11437512784544503480342) (lf 8855364983772758523934) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007691) (lf 9372081008709192351820) (lf 1007691) (lf 1007691)) (node (lf 16712130803) (lf 1044931881311469616) (lf 16712130803) (lf 16712130803))) (node (node (lf 10551960982613777399822) (lf 1008916280780783688) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028272) (lf 109962706092076) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 81372987424776) (lf 1892515) (lf 1892515)) (node (lf 1148553160883421374) (lf 7010564480006927826982) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 11879653543) (lf 918834384642424860) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 1117015860944044084) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 8560027917512914272268) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375425) (lf 8707746011679214305340) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 134156391448686) (lf 1204359)) (node (lf 1053936882281627786) (lf 954868679756480540) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906480269) (lf 7600923349557583544374) (lf 15906480269) (lf 15906480269)) (node (lf 68726792478797) (lf 8707664920497642422284) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 954849988058710046) (lf 1450033) (lf 1450033)) (node (lf 974931) (lf 7822338327135587500096) (lf 974931) (lf 974931)) (node (lf 16175177905) (lf 7231916391796985692180) (lf 16175177905) (lf 16175177905))) (node (node (lf 116558232961156) (lf 123158389325876) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644489384) (lf 1116985074618105896) (lf 16644489384) (lf 16644489384)) (node (lf 6510321741) (lf 9372081032898448162936) (lf 6510321741) (lf 6510321741)) (node (lf 16712114393) (lf 16375873652) (lf 16712114393) (lf 16712114393))) (node (node (lf 352291) (lf 10603446300) (lf 352291) (lf 352291)) (node (lf 46734143692805) (lf 9372062976718496792620) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241477) (lf 7010528434717234380808) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 97867943788586) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 1080976068271767580) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532684431) (lf 112163071557696) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091597) (lf 134149814779916) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171471) (lf 107213658325020) (lf 1171471) (lf 1171471)) (node (lf 12953460905) (lf 112160789856286) (lf 12953460905) (lf 12953460905)) (node (lf 1630359) (lf 9150666030031676768320) (lf 1630359) (lf 1630359)) (node (lf 68727597867061) (lf 130851816718356) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 819742003734659206) (lf 12885450816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16913006781) (lf 8265006128515753967656) (lf 16913006781) (lf 16913006781)) (node (lf 794719) (lf 1826976) (lf 794719) (lf 794719)) (node (lf 14020088513050675347516) (lf 7010555471708161441828) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1026913085091496068) (lf 927833887449874460) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630279) (lf 16643981364) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 107761266884616) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 8707664940288851722288) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511141) (lf 1135030259721961500) (lf 103915728511141) (lf 103915728511141)) (node (lf 1843405) (lf 123158993305676) (lf 1843405) (lf 1843405)) (node (lf 7584211023) (lf 8560136005003482988558) (lf 7584211023) (lf 7584211023))) (node (node (lf 1319055) (lf 138551552344092) (lf 1319055) (lf 1319055)) (node (lf 29140480991253) (lf 9371810767442782191646) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885013) (lf 9298276015816687157320) (lf 16711885013) (lf 16711885013)) (node (lf 1135043461982863572) (lf 792727003643379754) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 33537051025429) (lf 16912769148) (lf 33537051025429) (lf 33537051025429)) (node (lf 140200686117023) (lf 819749693805723692) (lf 140200686117023) (lf 140200686117023)) (node (lf 843877) (lf 14161428530) (lf 843877) (lf 843877)) (node (lf 1139544861982818492) (lf 8707908128071660404772) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 57727112241189) (lf 109955995041820) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 1144026463994478644) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820840) (lf 846764700271607820) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162411) (lf 9003074054247129382960) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11342520453) (lf 3482023) (lf 11342520453) (lf 11342520453)) (node (lf 3288686607) (lf 774706000816341022) (lf 3288686607) (lf 3288686607)) (node (lf 102762974726248130400632900) (lf 131956428636256) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 6493992585651732906004) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 13087604776) (lf 10403094675) (lf 10403094675)) (node (lf 12819292327) (lf 9298113863140357341214) (lf 12819292327) (lf 12819292327)) (node (lf 1827037) (lf 9371954909019137376334) (lf 1827037) (lf 1827037)) (node (lf 17114783987) (lf 846774597218435122) (lf 17114783987) (lf 17114783987))) (node (node (lf 88521357582479) (lf 1135019269370642508) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575601) (lf 123156845821996) (lf 12953575601) (lf 12953575601)) (node (lf 1990851) (lf 792721504474628104) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 9002866883166711824422) (lf 3252619) (lf 3252619))) (node (node (lf 15637749927) (lf 1116992771199516700) (lf 15637749927) (lf 15637749927)) (node (lf 8634004080183119200394) (lf 1135039055815114804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579047833768) (lf 6494019602851450667020) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506497) (lf 127555966140476) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597579) (lf 3408207) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 1135012667535654940) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629901) (lf 9371846809433940754486) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792429645) (lf 8707709956493916209164) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9887652997285959254020) (lf 3441021) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362477609) (lf 1134993975837884446) (lf 4362477609) (lf 4362477609)) (node (lf 974871) (lf 9371864829330008408128) (lf 974871) (lf 974871)) (node (lf 111830139851395719213236274) (lf 6936777493816350752788) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14228299908) (lf 138551552344116) (lf 14228299908) (lf 14228299908)) (node (lf 35738221977645) (lf 8264961092519480180776) (lf 35738221977645) (lf 35738221977645)) (node (lf 8389369941) (lf 1071979316391034894) (lf 8389369941) (lf 8389369941)) (node (lf 8523849851) (lf 91270471270436) (lf 8523849851) (lf 8523849851))) (node (node (lf 1400995) (lf 927828389891653660) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 954863182198259764) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 7010555456314998652936) (lf 15906676901) (lf 15906676901)) (node (lf 3227925) (lf 8781496949281563050026) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 33538124849165) (lf 954876376337989660) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174932173) (lf 131954281152576) (lf 16174932173) (lf 16174932173)) (node (lf 139104127393965) (lf 1062937482520002574) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480967) (lf 286748) (lf 10671480967) (lf 10671480967)) (node (lf 30240126951443) (lf 131951999451166) (lf 30240126951443) (lf 30240126951443)) (node (lf 6510288981) (lf 9372081002112122585152) (lf 6510288981) (lf 6510288981)) (node (lf 68727329169461) (lf 792723705108496420) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1261056275651919880) (lf 13826023502) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362592311) (lf 7600959370658021179432) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 950363985986175012) (lf 1843423) (lf 1843423)) (node (lf 14020088509751603462204) (lf 96768029491236) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 3691307015) (lf 1134999473395925020) (lf 3691307015) (lf 3691307015)) (node (lf 15503794375) (lf 918839882200645684) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 720654015100207116) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 8707709976285125509168) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 1144046255204073500) (lf 130304007577741) (lf 130304007577741)) (node (lf 1974473) (lf 139651667968076) (lf 1974473) (lf 1974473)) (node (lf 8523735119) (lf 127552879132686) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155209) (lf 878301993499017246) (lf 1155209) (lf 1155209)) (node (lf 64325524299813) (lf 8855337962174994251806) (lf 64325524299813) (lf 64325524299813)) (node (lf 1117015867454554312) (lf 9371900864724097204300) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2023543) (lf 882798996190953514) (lf 2023543) (lf 2023543))) (node (node (lf 10478164980977407000588) (lf 900827140743299136) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1144019871287656606) (lf 954857684640104492) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892581) (lf 14161510460) (lf 1892581) (lf 1892581)) (node (lf 14093884496544365527102) (lf 130852890460196) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 26940786647049) (lf 123151745187868) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 1135020364117164084) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 1062937482385784844) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277107) (lf 9002857882564526833714) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2885787659) (lf 3195253) (lf 2885787659) (lf 2885787659)) (node (lf 7449485351) (lf 7527046288075924013086) (lf 7449485351) (lf 7449485351)) (node (lf 121510330671253) (lf 136355548954736) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722695729) (lf 9002749779680795328532) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577388711) (lf 9371954882630858309662) (lf 16577388711) (lf 16577388711)) (node (lf 1827019) (lf 8855446078252865290324) (lf 1827019) (lf 1827019)) (node (lf 16577781943) (lf 1062952876890751036) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191075032088930599054) (lf 1135023667417153620) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953559201) (lf 139649520484396) (lf 12953559201) (lf 12953559201)) (node (lf 7315726437) (lf 6125057697579801018376) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 129753513033766) (lf 3318163) (lf 3318163))) (node (node (lf 128104984289445) (lf 13422362652) (lf 128104984289445) (lf 128104984289445)) (node (lf 12249124504285601153092) (lf 105565330604086) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449960523) (lf 7231889365801174908940) (lf 7449960523) (lf 7449960523)) (node (lf 3195205) (lf 134153036005436) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 129755526299716) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 16107044892) (lf 15637815465) (lf 15637815465)) (node (lf 15906480331) (lf 123157516910646) (lf 15906480331) (lf 15906480331)) (node (lf 16846282987) (lf 6936768482219049484300) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624254603) (lf 3408249) (lf 13624254603) (lf 13624254603)) (node (lf 2886000655) (lf 9371720695450234617886) (lf 2886000655) (lf 2886000655)) (node (lf 9003002018649834406036) (lf 139654889193596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 91269397528596) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946329093) (lf 426019) (lf 1946329093) (lf 1946329093)) (node (lf 12953510057) (lf 9372062969021915398174) (lf 12953510057) (lf 12953510057)) (node (lf 1728667) (lf 9298240000213807661152) (lf 1728667) (lf 1728667)) (node (lf 1693419988264583256) (lf 1071964474192019524) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12953329823) (lf 1135030264486920288) (lf 12953329823) (lf 12953329823)) (node (lf 565315) (lf 9371864818334892130348) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 90169080578056) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 7010555475006696325162) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1080973869248479260) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879339945998) (lf 8265069186607118663734) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110016824868412175078228012) (lf 107761535320076) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9887797121271134789636) (lf 3408255) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 62126769446953) (lf 7527091324072197799966) (lf 62126769446953) (lf 62126769446953)) (node (lf 2023641) (lf 8265096213702441074752) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 8707709960891962720276) (lf 16846315699) (lf 16846315699))) (node (node (lf 450583) (lf 12214362166) (lf 450583) (lf 450583)) (node (lf 68723839311901) (lf 116559507521576) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305045) (lf 122606956314666) (lf 15101305045) (lf 15101305045)) (node (lf 16980599019) (lf 7231889378995314442276) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274378863047984037892) (lf 1134993975837704220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 12885426228) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 8560090965708674318344) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 8707746001783609655338) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 1008922871206674460) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079631) (lf 116561655005256) (lf 16175079631) (lf 16175079631)) (node (lf 9298226494919463764140) (lf 91268994875406) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722761) (lf 109964249595932) (lf 9597722761) (lf 9597722761)) (node (lf 133053122240674) (lf 7527136360068471586846) (lf 133053122240674) (lf 133053122240674)) (node (lf 8120967257) (lf 9371873840927309676616) (lf 8120967257) (lf 8120967257)) (node (lf 139104664576213) (lf 1062939682751217700) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946378259) (lf 15033720928) (lf 1946378259) (lf 1946378259)) (node (lf 69823350956063) (lf 8855364989270316662824) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 1071979318270083114) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664395965) (lf 7231970443788607258660) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1035927981128999074) (lf 927836086473162780) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259986953) (lf 1135012667535654964) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 6936642381429482881036) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178789) (lf 8560145030894435418160) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2751537159) (lf 3244397) (lf 2751537159) (lf 2751537159)) (node (lf 8707709976289488486564) (lf 7084306415907579953182) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 679955) (lf 138552290541646) (lf 679955) (lf 679955)) (node (lf 140203773452495) (lf 792721505279934484) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1319049) (lf 1008913529518686238) (lf 1319049) (lf 1319049)) (node (lf 34638307680295) (lf 9298077834343338311710) (lf 34638307680295) (lf 34638307680295)) (node (lf 680011) (lf 9372026965513663807564) (lf 680011) (lf 680011)) (node (lf 8523800679) (lf 846773497706807344) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302559) (lf 1116999922857476160) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 100067101294636) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351)) (node (lf 1148555360443678942) (lf 6936768496512700645414) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11342766245) (lf 12214255644) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 1135023662652096564) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 6493992581253686394892) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506487) (lf 134152364916786) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 134155988795496) (lf 1335429)) (node (lf 10994736873683535806474) (lf 900825483422728220) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15906480325) (lf 139650191573046) (lf 15906480325) (lf 15906480325)) (node (lf 15772246187) (lf 8707655913298387664908) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3506553) (lf 11476885643) (lf 11476885643)) (node (lf 7449436175) (lf 900806791724957726) (lf 7449436175) (lf 7449436175)) (node (lf 974937) (lf 8855337980866691924032) (lf 974937) (lf 974937)) (node (lf 132507192074417) (lf 93468420816916) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46732801187861) (lf 107215269134388) (lf 46732801187861) (lf 46732801187861)) (node (lf 12886393000) (lf 918826688061014056) (lf 12886393000) (lf 12886393000)) (node (lf 9224371956932425629850) (lf 9298276037806919712880) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775554793) (lf 1071986464424575084) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 123158188531870) (lf 774706000279355420) (lf 123158188531870) (lf 123158188531870)) (node (lf 1663171) (lf 8855446056262632734764) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 7010510420318724866056) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 9002803834970951778346) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 927853678659469340) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714439) (lf 9371954895824997842998) (lf 16040714439) (lf 16040714439)) (node (lf 130307900154029) (lf 9003074034455920082956) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13758472325) (lf 3539327) (lf 13758472325) (lf 13758472325)) (node (lf 132503030833321) (lf 9297978755151535980574) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728663) (lf 9150593972437638709312) (lf 1728663) (lf 1728663)) (node (lf 68727329415253) (lf 107762072190996) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671546503) (lf 1144021519950659638) (lf 10671546503) (lf 10671546503)) (node (lf 68723570745373) (lf 138549740404776) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353237) (lf 134155385176180) (lf 16980353237) (lf 16980353237)) (node (lf 68727732084797) (lf 93469494558756) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 774711505958748292) (lf 864783491727163420) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412634141899923931268) (lf 14227767348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 103363220307976) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 129753781469226) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 1144030862041055260) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174915785) (lf 138551887888456) (lf 16174915785) (lf 16174915785)) (node (lf 62129856897103) (lf 96766553096206) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879440521) (lf 123158389325852) (lf 11879440521) (lf 11879440521)) (node (lf 33538661834789) (lf 8855301933377975222302) (lf 33538661834789) (lf 33538661834789)) (node (lf 991321) (lf 9150666034429723279432) (lf 991321) (lf 991321)) (node (lf 139104664461525) (lf 792724804620124198) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671579283) (lf 16107724912) (lf 10671579283) (lf 10671579283)) (node (lf 8523341855) (lf 9371954888128416448552) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818520) (lf 950363986791481392) (lf 193520556818520) (lf 193520556818520)) (node (lf 1139548161054572732) (lf 103365099356196) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1384489) (lf 100059182432284) (lf 1384489) (lf 1384489)) (node (lf 99135754527523827993837576) (lf 1144024264971190324) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642281) (lf 747685508469276684) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 8707746005082144538672) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899282953) (lf 3375473) (lf 4899282953) (lf 4899282953)) (node (lf 8707709976289488437388) (lf 8264898036627138740254) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 136353669906516) (lf 1728659) (lf 1728659)) (node (lf 1144046262788374734) (lf 1044923084413141012) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1204243) (lf 1135014319085289502) (lf 1204243) (lf 1204243)) (node (lf 12819292339) (lf 8265096195010743402526) (lf 12819292339) (lf 12819292339)) (node (lf 614427) (lf 8265096221399022469198) (lf 614427) (lf 614427)) (node (lf 17114800375) (lf 1062946279820984368) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960982613777367054) (lf 1144024269602144328) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223011888) (lf 112161729380396) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990891) (lf 738678308946083848) (lf 1990891) (lf 1990891)) (node (lf 9408965512754617893054) (lf 8560090982201348735014) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 97318121824393) (lf 927841584031383580) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772262603) (lf 1135030259721961524) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063144) (lf 8707601870102859120652) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408193) (lf 107764756545596) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 1053936882281627786) (lf 1008911876090232860) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629957) (lf 8265006136212335362102) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 97865930522636) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42333143932939) (lf 3375485) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288703017) (lf 1008893184392462366) (lf 3288703017) (lf 3288703017)) (node (lf 778311) (lf 8265060184905422045248) (lf 778311) (lf 778311)) (node (lf 16175145137) (lf 8560081965106489327636) (lf 16175145137) (lf 16175145137))) (node (node (lf 14228299922) (lf 136350381572148) (lf 14228299922) (lf 14228299922)) (node (lf 136352328237224) (lf 1144006672784982056) (lf 136352328237224) (lf 136352328237224)) (node (lf 8389402717) (lf 950362884595482632) (lf 8389402717) (lf 8389402717)) (node (lf 16712016089) (lf 6494001601647080685604) (lf 16712016089) (lf 16712016089))) (node (node (lf 417827) (lf 864777994168942620) (lf 417827) (lf 417827)) (node (lf 46734412128261) (lf 12214255668) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 8781415865796572561416) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 7231970447087142141994) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350157) (lf 1117004865827602460) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092016033906830) (lf 113262583201856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 81373390077966) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080497671) (lf 10939170844) (lf 2080497671) (lf 2080497671)) (node (lf 16174686377) (lf 113260301500446) (lf 16174686377) (lf 16174686377)) (node (lf 2023575) (lf 9298239982621621616704) (lf 2023575) (lf 2023575)) (node (lf 66528305913909) (lf 134150351650836) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 153933104447496) (lf 13087801408) (lf 153933104447496) (lf 153933104447496)) (node (lf 138551351550124) (lf 8855301938875533361192) (lf 138551351550124) (lf 138551351550124)) (node (lf 778319) (lf 1004396186398179364) (lf 778319) (lf 778319)) (node (lf 14020088513050675216444) (lf 8560081973902582349860) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1026915284114751620) (lf 954855485616750620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302198343) (lf 16912449588) (lf 5302198343) (lf 5302198343)) (node (lf 16577847527) (lf 127552476479496) (lf 16577847527) (lf 16577847527)) (node (lf 3490077) (lf 97868346441776) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 4765048839) (lf 4765048839)) (node (lf 97318390243469) (lf 1144037459110920220) (lf 97318390243469) (lf 97318390243469)) (node (lf 1974477) (lf 131955086458956) (lf 1974477) (lf 1974477)) (node (lf 69826438324303) (lf 8781496933888400261134) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1450127) (lf 139651063988252) (lf 1450127) (lf 1450127)) (node (lf 64324987412517) (lf 7600959365160463040542) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272265) (lf 8855365009061525962828) (lf 15101272265) (lf 15101272265)) (node (lf 1117027414004498644) (lf 801734202898137130) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 33537051025421) (lf 16913031292) (lf 33537051025421) (lf 33537051025421)) (node (lf 140200551833759) (lf 11543150636) (lf 140200551833759) (lf 140200551833759)) (node (lf 876645) (lf 14966734898) (lf 876645) (lf 876645)) (node (lf 2089087) (lf 127554355527716) (lf 2089087) (lf 2089087))) (node (node (lf 26940786663433) (lf 112155286732828) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 954876376337989684) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 855771899526365196) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211569) (lf 129754184122416) (lf 3211569) (lf 3211569)))) (node (node (node (lf 900812293645844612) (lf 3506545) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449485355) (lf 6715389548831227346974) (lf 7449485355) (lf 7449485355)) (node (lf 102762089264516544363790356) (lf 136354475212896) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 6567779561946705330196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 94568939159596) (lf 12013707411) (lf 12013707411)) (node (lf 12819292311) (lf 9371900839435329765406) (lf 12819292311) (lf 12819292311)) (node (lf 1810635) (lf 9150666037728258162766) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 11946688562) (lf 16577880247) (lf 16577880247))) (node (node (lf 105014166282391) (lf 1008922875703066708) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575585) (lf 131952938975276) (lf 12953575585) (lf 12953575585)) (node (lf 1990819) (lf 846764700003172360) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 104464745218086) (lf 3260675) (lf 3260675))) (node (node (lf 128104447402121) (lf 1135007169977434140) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 1144046255204073524) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 6567806579146423091212) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522881) (lf 9003074060844199149628) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335443) (lf 3440975) (lf 1335443) (lf 1335443)) (node (lf 33538393350187) (lf 1144019866924613660) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854107422429315212) (lf 8265060179407863906358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 9002857861673805905932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887797112474035109892) (lf 3506557) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7583703081) (lf 1144001175226843166) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038938879508502) (lf 7822347334334842257472) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 9002812830075578630164) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 139646432870435) (lf 1237015) (lf 1237015)) (node (lf 35738221977629) (lf 105564391079976) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241820701) (lf 14161182740) (lf 6241820701) (lf 6241820701)) (node (lf 8523833459) (lf 6494019616045590200356) (lf 8523833459) (lf 8523833459))) (node (node (lf 1466531) (lf 954849988058529820) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 1008906378532012084) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 8560081958509419560968) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 9002857878166480322602) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723173) (lf 1080977167783411740) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695949) (lf 136352327729216) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167116) (lf 10738581518) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13892706439) (lf 1335324) (lf 13892706439) (lf 13892706439)) (node (lf 11289650596080848748562) (lf 136350046027806) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 5973385289) (lf 8855355999663247949896) (lf 5973385289) (lf 5973385289)) (node (lf 112434676557187077582389300) (lf 801730904363253796) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 153937533648904) (lf 14227767331) (lf 153937533648904) (lf 153937533648904)) (node (lf 35738356211743) (lf 8265042157312772997160) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827023) (lf 14161313828) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 6936777502612443775012) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6912663591) (lf 1144006672784883740) (lf 6912663591) (lf 6912663591)) (node (lf 13490512007) (lf 927847081589604404) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 78074720927756) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 8781496952580097933360) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3228009) (lf 11208417415) (lf 11208417415)) (node (lf 103915460010125) (lf 1144050653250650140) (lf 103915460010125) (lf 103915460010125)) (node (lf 1974497) (lf 116562057658446) (lf 1974497) (lf 1974497)) (node (lf 140203907735787) (lf 129751902421006) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879587981) (lf 13087522846) (lf 11879587981) (lf 11879587981)) (node (lf 64325524299797) (lf 9150485867354883948574) (lf 64325524299797) (lf 64325524299797)) (node (lf 761939) (lf 9298167931624653324364) (lf 761939) (lf 761939)) (node (lf 8523817079) (lf 1044928582776586282) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164998020038606868) (lf 918841539252813888) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139650863194270) (lf 1008900880973856812) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925349) (lf 14966816828) (lf 1925349) (lf 1925349)) (node (lf 14093884494345342271550) (lf 134151425392676) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 57727649128485) (lf 131948911951900) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638143177) (lf 1144027563506122804) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915945) (lf 1071944681640542220) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326259) (lf 103366038880306) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2885804043) (lf 3277173) (lf 2885804043) (lf 2885804043)) (node (lf 4228259855) (lf 7600833264370896437278) (lf 4228259855) (lf 4228259855)) (node (lf 134705007206549) (lf 138554572243056) (lf 134705007206549) (lf 134705007206549)) (node (lf 1657386792662171752) (lf 90169885884436) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 9150666011339979096094) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056415) (lf 9150593983432754987092) (lf 2056415) (lf 2056415)) (node (lf 2039929) (lf 1071960076145508412) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 1080987063388209187) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 8855337969871575646252) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852597349) (lf 6272631650169745866760) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 130853024677926) (lf 3326211) (lf 3326211))) (node (node (lf 11342749833) (lf 13690830876) (lf 11342749833) (lf 11342749833)) (node (lf 12249052438445024641036) (lf 109963377180726) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040960235) (lf 8707628891700623392780) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 127556100358206) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 1106053) (lf 3293511) (lf 130855037943876) (lf 1106053)) (node (lf 128104984289417) (lf 16643981340) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871749) (lf 131953610063926) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 7010555458514021908492) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403045515) (lf 3424633) (lf 10403045515) (lf 10403045515)) (node (lf 7449436199) (lf 819741997224329246) (lf 7449436199) (lf 7449436199)) (node (lf 9002984002601856041108) (lf 7527172407557188288576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194349) (lf 6494019607249497178132) (lf 16175194349) (lf 16175194349))) (node (node (lf 3557007381) (lf 1335348) (lf 3557007381) (lf 3557007381)) (node (lf 16711688375) (lf 9372080983420424912926) (lf 16711688375) (lf 16711688375)) (node (lf 2056395) (lf 9372026976508780085344) (lf 2056395) (lf 2056395)) (node (lf 13872496543863466164312) (lf 13154648132) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100813471) (lf 1135039060579942512) (lf 15100813471) (lf 15100813471)) (node (lf 581699) (lf 8855364991469339918380) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 6272640657369000624136) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 7231916403891613597738) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 1117002666804314140) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920488879339913230) (lf 8265096208204882935862) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110016824881924623227781164) (lf 8707908114877520871436) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11610988683) (lf 3441023) (lf 11610988683) (lf 11610988683)) (node (lf 11216124835161333661736) (lf 7600878300367170224158) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777815) (lf 8855392024062220468288) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 9002857866071852417044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 13087719478) (lf 3691241495) (lf 3691241495)) (node (lf 33538661785629) (lf 123156577386536) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305037) (lf 122607358967856) (lf 15101305037) (lf 15101305037)) (node (lf 17114816755) (lf 8560054952304818077732) (lf 17114816755) (lf 17114816755))) (node (node (lf 88255274414891845003001860) (lf 1144001175226662940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 13422362676) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 97865662087176) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 107763548586026) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 1080980466318344220) (lf 130304007577771) (lf 130304007577771)) (node (lf 1843407) (lf 123158724870216) (lf 1843407) (lf 1843407)) (node (lf 9298240007367613317292) (lf 6936741461720796839950) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10805698701) (lf 112163272884252) (lf 10805698701) (lf 10805698701)) (node (lf 1089971177395601554) (lf 7600923336363444011038) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 794713) (lf 8265096218100487585864) (lf 794713) (lf 794713)) (node (lf 139104933028069) (lf 1098968479770247204) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946378251) (lf 15033983072) (lf 1946378251) (lf 1946378251)) (node (lf 4228309023) (lf 8855446054063609479208) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 14161362986) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104127525053) (lf 8560136017098110894116) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1035920284480454790) (lf 954857684640038940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 1144019866924613684) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 8707529812508821061644) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 8707718983484380266544) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899020807) (lf 3309933) (lf 4899020807) (lf 4899020807)) (node (lf 8707655931444491223180) (lf 7379454321087469649950) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1745107) (lf 139651802185806) (lf 1745107) (lf 1745107)) (node (lf 9372026984762366017742) (lf 801728704534691860) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1450121) (lf 1080950779503992862) (lf 1450121) (lf 1450121)) (node (lf 11437512784544503578646) (lf 9371864810638310735902) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007699) (lf 9298276018015710412876) (lf 1007699) (lf 1007699)) (node (lf 8523800631) (lf 855780696961564720) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960965571011592206) (lf 1135014321366990912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028284) (lf 7527091331768779194412) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 720654014831771656) (lf 1990887) (lf 1990887)) (node (lf 1148555360443547838) (lf 8560081975002093977638) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 92919941079177) (lf 864791188308672540) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181295691) (lf 1144030862041055284) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803241) (lf 6936714439023520940044) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522871) (lf 8781505966376422457404) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 130857722298476) (lf 1597573)) (node (lf 94569476931722) (lf 918839882200645660) (lf 94569476931722) (lf 94569476931722)) (node (lf 13758931085) (lf 7379562420672666271798) (lf 13758931085) (lf 13758931085)) (node (lf 1941613) (lf 9002803818478277361676) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3539321) (lf 13624500363) (lf 13624500363)) (node (lf 7449403407) (lf 918821190502875166) (lf 7449403407) (lf 7449403407)) (node (lf 729111) (lf 9298059838636526469184) (lf 729111) (lf 729111)) (node (lf 16175194289) (lf 6936768486617095995412) (lf 16175194289) (lf 16175194289))) (node (node (lf 83418980840616371454885892) (lf 116559171977268) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136352328237224) (lf 954855485616848936) (lf 136352328237224) (lf 136352328237224)) (node (lf 1810525) (lf 9372063014101892137072) (lf 1810525) (lf 1810525)) (node (lf 16712130793) (lf 15839002732) (lf 16712130793) (lf 16712130793))) (node (node (lf 303139) (lf 86864908501020) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 9371954890327439704108) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 8560036922513145774088) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 96768432144426) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350181) (lf 954875276826345500) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714383) (lf 9372080996614564446262) (lf 16040714383) (lf 16040714383)) (node (lf 139104396091621) (lf 129751768203276) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758734477) (lf 1597475) (lf 13758734477) (lf 13758734477)) (node (lf 12953460909) (lf 9371765731446508404766) (lf 12953460909) (lf 12953460909)) (node (lf 1826967) (lf 9298167925027583557696) (lf 1826967) (lf 1826967)) (node (lf 68727329415221) (lf 127553281785876) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12282224791) (lf 12885426211) (lf 12282224791) (lf 12282224791)) (node (lf 139101174472877) (lf 139649252048936) (lf 139101174472877) (lf 139101174472877)) (node (lf 16980353229) (lf 1310803) (lf 16980353229) (lf 16980353229)) (node (lf 68727329366077) (lf 6567833613938326896676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1026915284316102818) (lf 900812289282998300) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412670170696942895236) (lf 15033172020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 8781505937789120135176) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 130853293113386) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884139) (lf 1080987063388209180) (lf 130304812884139) (lf 130304812884139)) (node (lf 1679561) (lf 139651399532616) (lf 1679561) (lf 1679561)) (node (lf 69826572574799) (lf 97866064740366) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1171593) (lf 131954482479132) (lf 1171593) (lf 1171593)) (node (lf 33538661834773) (lf 9150449838557864919070) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101272277) (lf 9298239987019668127816) (lf 15101272277) (lf 15101272277)) (node (lf 9298276040563618513108) (lf 846768000148668454) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671579275) (lf 16644333688) (lf 10671579275) (lf 10671579275)) (node (lf 106115691372703) (lf 9298239969427482083368) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304993) (lf 14161412144) (lf 15101304993) (lf 15101304993)) (node (lf 1139548160517701820) (lf 8707718976887310499876) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 26940786663461) (lf 426012) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535098123534344) (lf 1008918473160097844) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129453998121) (lf 765699906978791436) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 107763951239216) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152082650513412) (lf 3441009) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288686631) (lf 8855193846986918133790) (lf 3288686631) (lf 3288686631)) (node (lf 1744981) (lf 138552693194836) (lf 1744981) (lf 1744981)) (node (lf 1144046262788341966) (lf 10738630676) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3422724115) (lf 1144021518340046878) (lf 3422724115) (lf 3422724115)) (node (lf 12282388647) (lf 8855392005370522796062) (lf 12282388647) (lf 12282388647)) (node (lf 1007643) (lf 8855392031758801862734) (lf 1007643) (lf 1007643)) (node (lf 16712130791) (lf 1071953479075741744) (lf 16712130791) (lf 16712130791))) (node (node (lf 86441664369572064459407374) (lf 1008918479804039244) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575613) (lf 113261241024556) (lf 12953575613) (lf 12953575613)) (node (lf 1925315) (lf 747685508200841224) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 8781496947082539794470) (lf 3162371) (lf 3162371))) (node (node (lf 128104984289447) (lf 954863182198259740) (lf 128104984289447) (lf 128104984289447)) (node (lf 13758980235) (lf 1144037459110920244) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 90169349013516) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440961) (lf 8707908141265799938108) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 128654337392778) (lf 1080969471201902620) (lf 128654337392778) (lf 128654337392778)) (node (lf 121509793800333) (lf 9150449851752004452406) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 7231970430594467725324) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42333143932933) (lf 3391869) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362477613) (lf 1080950779504132126) (lf 4362477613) (lf 4362477613)) (node (lf 974919) (lf 8855355995265201438784) (lf 974919) (lf 974919)) (node (lf 1085498367919587504) (lf 8707655917696434176020) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 116558232961156) (lf 136352529055796) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644571304) (lf 100066832859176) (lf 16644571304) (lf 16644571304)) (node (lf 6510321693) (lf 14161117196) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521933528) (lf 7010510435711887654948) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1351843) (lf 900806791724777500) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 864791188308672564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 93467615510536) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 8560136020396645777450) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 59927477755949) (lf 1135019264605519900) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893214409) (lf 116561118134336) (lf 13893214409) (lf 13893214409)) (node (lf 139104127590573) (lf 765699907113009166) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301854223) (lf 13086654492) (lf 5301854223) (lf 5301854223)) (node (lf 16174817457) (lf 116558836432926) (lf 16174817457) (lf 16174817457)) (node (lf 9076798002143725928598) (lf 9372026958916594040896) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727329300565) (lf 747687708834709540) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1261056275651919880) (lf 13423370312) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16912982188) (lf 9371810772940340330536) (lf 16912982188) (lf 16912982188)) (node (lf 1040479) (lf 1004399484933111844) (lf 1040479) (lf 1040479)) (node (lf 14020088513050138345532) (lf 8707655926492527198244) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368103) (lf 1080956277062172700) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 17046683700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 129751499767816) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 7231970450385677025328) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 1117024657037197340) (lf 130304007577765) (lf 130304007577765)) (node (lf 16175079625) (lf 136353133035596) (lf 16175079625) (lf 16175079625)) (node (lf 8523735147) (lf 103363622961166) (lf 8523735147) (lf 8523735147))) (node (node (lf 10805682313) (lf 86864908541982) (lf 10805682313) (lf 10805682313)) (node (lf 64324987412501) (lf 7822320294045380313118) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711950553) (lf 9150512914241415659596) (lf 16711950553) (lf 16711950553)) (node (lf 1135041812513980628) (lf 846770199171924010) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 33537050976269) (lf 17046986878) (lf 33537050976269) (lf 33537050976269)) (node (lf 105565935550622) (lf 918828887084269612) (lf 105565935550622) (lf 105565935550622)) (node (lf 876647) (lf 950367286131720252) (lf 876647) (lf 876647)) (node (lf 14093884496544902529118) (lf 9003074047650059616292) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727649128487) (lf 113254932578332) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638012101) (lf 1080977167783411764) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803303) (lf 882793497290637324) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 130853695766576) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1138699) (lf 3391859) (lf 1138699) (lf 1138699)) (node (lf 4228259879) (lf 94568603549726) (lf 4228259879) (lf 4228259879)) (node (lf 102762974726248130400632852) (lf 138553498501216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 6936714443421567451156) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013723795) (lf 11544059948) (lf 12013723795) (lf 12013723795)) (node (lf 16577454263) (lf 8855446048566051340318) (lf 16577454263) (lf 16577454263)) (node (lf 2056413) (lf 9298239990318203011150) (lf 2056413) (lf 2056413)) (node (lf 17114783975) (lf 882808891795603516) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282383) (lf 1008922877850550356) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691323553) (lf 136350985551916) (lf 106115691323553) (lf 106115691323553)) (node (lf 8929278100447367282850) (lf 1071944681372106760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 107763280150566) (lf 3285391) (lf 3285391))) (node (node (lf 11879653541) (lf 1144014369366392860) (lf 11879653541) (lf 11879653541)) (node (lf 59928551710789) (lf 1144050653250650164) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 6936741460621285212172) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 129754989428796) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 918844280247222300) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556295) (lf 9150503894947532996662) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016824881924623630630956) (lf 103363488743436) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887797121270128132100) (lf 3539325) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583834161) (lf 100066161770526) (lf 7583834161) (lf 7583834161)) (node (lf 1777875) (lf 8265069192104676802624) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 97866467393556) (lf 16846332147) (lf 16846332147))) (node (node (lf 188435) (lf 139646432993332) (lf 188435) (lf 188435)) (node (lf 68723839311925) (lf 109962437656616) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369933) (lf 14966489108) (lf 8389369933) (lf 8389369933)) (node (lf 8523833451) (lf 6567806592340562624548) (lf 8523833451) (lf 8523833451))) (node (node (lf 1351717) (lf 1008893184392282140) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 1116992771199516724) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 8707655911099364409352) (lf 16443547813) (lf 16443547813)) (node (lf 3293461) (lf 103365502009386) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 1117005965339246620) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101190345) (lf 138551351017536) (lf 15101190345) (lf 15101190345)) (node (lf 9298240007368016167084) (lf 6272631653468280750094) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892837519) (lf 548892) (lf 13892837519) (lf 13892837519)) (node (lf 92487031301390908245950482) (lf 138549069316126) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120901717) (lf 9150503904843137646664) (lf 8120901717) (lf 8120901717)) (node (lf 112434676543674628493180980) (lf 846766900637040676) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 153937533632520) (lf 14228414548) (lf 153937533632520) (lf 153937533632520)) (node (lf 69823350956087) (lf 9371846801737359360040) (lf 69823350956087) (lf 69823350956087)) (node (lf 2089183) (lf 14966620196) (lf 2089183) (lf 2089183)) (node (lf 139105067245757) (lf 8707664933691781955620) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88859811120682653817520134) (lf 94561490010140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165191) (lf 954868679756480564) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 720657313635139596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473695) (lf 9002857881465015205936) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 1144052852273938460) (lf 130304812884133) (lf 130304812884133)) (node (lf 1080987069697327304) (lf 123159127523406) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 140203907735783) (lf 738678309751390228) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1319053) (lf 864780749256523806) (lf 1319053) (lf 1319053)) (node (lf 64324987297813) (lf 9371846796239801221150) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 9371954907919625748556) (lf 761931) (lf 761931)) (node (lf 8121147447) (lf 1062942981286101034) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164998020038606860) (lf 954870336271843392) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 139650796011678) (lf 1080958476085526572) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990885) (lf 14966833214) (lf 1990885) (lf 1990885)) (node (lf 115457101795695841518534718) (lf 6494019617145101828134) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727112224777) (lf 136347495333916) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012041) (lf 1008922871206674484) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803301) (lf 1098966279404814348) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522869) (lf 104465550524466) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597722763) (lf 3342709) (lf 9597722763) (lf 9597722763)) (node (lf 7449600049) (lf 7822194193255813709854) (lf 7449600049) (lf 7449600049)) (node (lf 134704470204565) (lf 139654083887216) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662171696) (lf 6494001592850987663380) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1946329107) (lf 1135014320024813612) (lf 1946329107) (lf 1946329107)) (node (lf 105015642742935) (lf 9298239963929923944478) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826971) (lf 9371954912317672259668) (lf 1826971) (lf 1826971)) (node (lf 66528440393833) (lf 1098981673909780540) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8191210140627843104910) (lf 1080987063388209219) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953460897) (lf 9150485875051465343020) (lf 12953460897) (lf 12953460897)) (node (lf 7047258181) (lf 6493992579054663139336) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 134151559610406) (lf 3350935) (lf 3350935))) (node (node (lf 15637749925) (lf 13825064988) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 112162400469046) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16846266603) (lf 9002776796880513089548) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 130854635290686) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p33182 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcfc88b9122a1af435c45051538a6e145c8a9516985aa3b228b3c53f06a605f42858766a26f44dc3dc5165885e19aa8b1c7290e4e15da8b0c03f0222005c058515f88d61c9c353512b8a66151a3e0c7c122560da28aec46709090e761ce84808a9714cc420854aa2b70a7c1b6515988ce12028abc84b1091455607a82c2a2a7131c8978548a2a304e48a7c15d229b1ebc3d150cf828604848678168a07740ec09c514b84de3b8a8a4c7210669451e294874ca1d7177c875508b8b5a163c8455145891e15228a1c29f1f81450614f836aa2771bb429f86c10d8e1c8489d513f821243c623090f0a27b0c7c780513b8eca44e632e865f0aed43de29b90f6a26f228c42051358a820d3c899c12f02f943de2a4884111461ee445090f6a1f3148c87c511b8a76446a87ec4c108c243f23f3c7f70fcd44c6813912f86ce44b6424912b90961fca413c4610982048408581390f421e8c45188990f72209c0b484e308ed44862889120a2532104893c8a31141449629786330e9d448e29b86e7067e1d62890c10b21fd447e4209026a23b14dc373834b0eb143e61a290f8a237134c2928550a2331d6488bc8a1114644563f58366a22719443ad50f38a7643ca888c29f06d1443e8208734a21b226444b510b913620a423b51099086409a883c82d1096227439a510587a2440e413880b9132202a414c8891051440628e90ff88c212ec23b904b204d43f623b813921f7209c44c87a2a1f314dc38d90d3112e22643dd88a521ef05a424d8758a1eb209c44c87baa1e7135c87150f188ee20a444487b102b943be2d68764a1db1cd42a49041a082225a875c6ed0a7e175c2bb87290cba1d92874c4670d9641342bb50e78d821b1c2bb50e590961f023d7c8990f5d438e2948550a1c31c1486fc8491096223286ec33d2052436e1b390d98f72435e45187eaa1ab14fc3768766a1a71c6c39a50d1828640a4867c15d219b1ee445187aca197053c0be41a5806a0692864c52b073a120a854c4cd027916f60418dae8b7716f42dd84b6a1131824334504f8df21d9a187c1990b7a422217dc199061e0bec25b85bd21510c3e0cc81c5061e1bbc82750c78ada15c407c82c8a18b15c42b28057038d430e01f80b0a183223485fc84b0f5142f62ce847f0db142ee2c785ec842b180c041825104291f563ea87c6a1731d0c2cb8644a16f023428650b589b212da839c5b90c1241cc0e550b38c060842858c59d0da142be2d981ef20f542b62d68668a157149424250a980be071a853c089042542961c283f90735200641f8800a1471f3c3e250a18162106e205841b0a19427e07a909d807e044284dc2450106083a84cc5af0aed425e1228214877b0ef4010509580f6028a849c38508e20e62165c19d0aca15b40e58013059542460ce8011002e072c2b382caa11f01e404d508d89a212da845c6850bdd422602f81c8a09f16f425b487f808e413a3bfc77f10fd2176440885ca10f17f431f479191261e42842c3510cd11dbe3b78004a107166c31f50198c1614321d8c38908320ec23ecc3850b1211c41cd479b832e406220ac79b11021e4a203c415080e14323d5c8910fb11e0e09e87538f061eaa3a5c74b09ee1d4a840c389076141fe02f84b690fb16b42f747ff870a0e6c35f87ff10d621f283ec197008209740d6507b80b2071a3eac8930fa941960e181c50022159410b4869832e4192323c1970c8d1f4e3bf88688f9f22443e7420d80f60fe43e9820c90b3065c02485a103651f462c18385005e0fe41cd86bb0c491dce3b987d0886715643bf885880b70e2c02d84330b6e0f02300c5ff0c02143283ac1e3032e41ec0d8855b0aba41d283dc0070012071c2b282128fb7180c10947778eee1f6a83cc389009216841d6479f871201242d083ae8ef71dec3cf50778c06190283ac1c720e70044109507190ce1e5641f8794a0df1e4c3fec8810ff941b60cb80490b4206c2835c8650f9322043e450698c1a023c10a50678d420b22832c59f0d420b2400581b490a71dcc42985589b5f182410947d38c421f4c44888628c8f0b0c162800b0abe06d2321c6430aba191a6d0c8a30f7136562cc87489b2712743de8889106536366c68d931b360a2c6d04d9384ea09c46d74d8d9b22365413f8d929b0f36346c38d9104ee364a6c6d0651b1a09c46c45065850609bc6cd50638112180c10b50618dba1c2482fc36b15bb221c44487ee8beb17d45338add0b9a2b6a82ec873101d17d62fa8a710b9629ba2fac5cf0ba22bf22f9c5f50ab617ca82dc53b08ce133c25b4d8383ae073c6c143d98a76135c2a843d387b20f4c25b50598c1219aa82bc60b042541568268666a0a740cc0c19051829e0082827c38908fe16741d8504d8c0e1814286504b9086412644c8826a08f053c04850458a2e056c2a390438f5e410644c8842a07f0f941fe4ee99d8607dc77448219b9607dc6e847818f02208281ec6a5059119be30482168cdb19bc2b2866ca0771ee445187a0a0731d6481bc7c1109622aa81ac08d042940ce094814d030540c62c885eaa05f280c1908b72a05314e40a19028a05b18ac31b8576a05713343825029867a4092813c533097614442a45025824e05a2811c533098e1532810c513203f14cc2a2c4c70a89407604080850a19406e2b8855d203301140da501781ea0b1a80ac18f0349) (ReplayFast.packedGroup 6 0x1c2c1c786a90901469e8d38706a49702e405d8020a35b133429191aca487133403685d12485492630a8eeca48b148c195920ea483050c8cb4485898a12128efc6df0e0946de44b8734a183453c09a488b88ce13342e890c10e121264445888d10e6212c40787a9079a04d41c780fd0905467e1a69038a183133403685d1027a430438450618dba1c6c291832b0d6612168db8734862b467c8ef831509ae2dca18ac31520c21c848ef90d50672467c5b48b0916ea0a945b9848524820d8c3f788890f4a49128efd061062a2da48ef8b08a40314e40908168a3bf1c845bb8b750b9a0a94266887124820db2438c53f0fde1fc44448873110e21c438486810db619243b2519fa0c21c8418a8b691612477c86a83390a662dd4152919ea307065c8c151df8a661c8429f8b7716ea13148c982a50b9a21248eb884b0672223443a87090db61a04324876ca0c30c545b48b0920c248045b48b09062a477a923c0fd0269477e8ef906116ea2dcc152924106da1fbc44487a5090a491609a806d16d711645b55241863a2d5291fc0fd22b941865bb8b7516f60a942e690608f731c943918576862b2c243dc83152403134c26c84d724022dca91cc889101948062998b6b16e201b4084918111f345d409a47b98f720c5439090d511ee23e4900923785da0c323dccb6916121ee422b8b7323bf14cc8ef8b7aa3d718bc8f551bb8f4a22243f783668f730c5458492450a662dac0369181108a22243d28135090b03f4084848516e11ede3fb87b6862b2da4584831508ae2dcc91f8b770e421ee4827924096ff0c643a6431596122da418a91bb248a1c843dc923916fd46ee5bb8b7b237629da18ad2370e42413c18a5237961248dc922c45d16e5490e90d813ca3d718a42bb47b98a661c848c9884111461ee429f8a7720522d9437c91eb0ecd490629991931092212c3f98b6505360cec1b5523f88ae2ddc5b985332326212442587f323c22dea91ec70911062286451853711421d6291dc53b21c548e6261853f0a662ddc8c985d110822124451884b0f722234384922f0db6126c5b28767209e0ce453b814302d148de5b584c30a662ddc5bd91930ba21b7491ad0df0e1148ce319874aa22714dc88950f7a1ee123c918c48d207148be36f8708a45b06e4766504f8a820d54827522b815a008223ac46108e948a62659150873f12041ce839f0c81489e18e810723f60db2912c1070a3a488e35a90fca443147490fc10921f946ae29c91aaa43b14e41b587eb0fde228c44487b9110e05a490dc49b0e1148663d787eca42f17f48d052158b9a3f42909c31902b921be444886ea423134c24250f18a3a43c2907c10d21e148361c883c8a3b704340ae51bb868a1b7429c8121099a476c8dd4779800a20fc3bc520b8a2e050c8bfc53922fd36be0cd8daea413048409c51eb867247aa812c539069640928cbc539232d481e82e87a6a0c313341a19060905b212c41652058be63c2a40cc7a10fb7228c40c413f83361f6a09ac13f091e04d2901c34923b1361e0368d86a4031bb489d91ff8e2e457c87551fd89de13840ae51fb827247e68b987ee890b119c24251f7891e123417551f588c212fc08686b50a3a11da1cec4670739432623390c8a3e70ed41e751f18fea0db28f7c33b06c547b62999193225a46f28f5c29b23ad47a64398870a3cf14bc31987489ee714343a491850c660fca7b5c6ef0bae1c5a78bcf6b1ee60b5478b51e5824a45e28f1c52f0e91475e29991d6a3c30a6c1a1836a890b1b2424251df85360d0c8cf5199898246628cfd19f23014776297874ea3b7228c3f588830f420dac38481e1027947660dc82eaa3af467c8c951d585360daa8e9c10902b94746090834121b714e486d51cf8dba1c6c1a19118a36f1c1444bd1b7112d473688687eca397148c0839187229a04e281cc537207146e626691b8a3931334291846102121ac423b91c7a34e1c1288cc5372231471638d91c2a35b118408491aca3870cac35990ec87d70fac28651c18d8a15da8dfc70505ba04e2870c4c5204e1ad487051bd863a0d9a894c5330a2a1c6c89451bb8f7222840b484ef0eb146e609c90c10e0946de44c8884a36b147408491b3824243f281cd03902d146c637c919b8a7e466a8d7c461235b1ac423b51ab82d243641b551a9a1ae0da2899c4f909e644ca8d3d049110943b629984c50a2a43b23f0c8a30fc146964428704a347449c4414831914620c424e51a18de61bdc2bb519fa25a0daa88ec4ef22391fd63fb87f4a33b22a440fc873103d466e39087668a93050c29c8548a333042409c516f8a720d2c8b745498a2e152442088a30f72465e1a39024a32b1acc3825193898a145c2a451298eb244a42a451918992463e2e58708a31b14dc1a69112a31716cc2f751898bbe46142bb5187820e0cac0ae51858c521c943a451838b2a06ba865c541069e44d4865814d004145be38d916f2049151e2618546890b14b424251818a2e15128a2c7eb0fe6228c42587b9109245140b450ab88ce42aa8bfc545024221340b487c38fee1f0a8bec50b0e9945ee16d8f428fc722243f151798a2e131c2a29177827245d6422917391121e928b8c6bb21f91bae37786eb0aed45be81b911ca1b7436c0b4516d8e360c9488b51538686454a8b5c7eb0fe6228c42587b9109205a42718548a22f)) (q (ReplayFast.packedGroup 6 0x1aec23b52c989961aa4244838f25920f2a97cc50708394bde37c83550ed94b369669198a5eb17a42f183aca5e71c6c971c6dd25c54bc60098110a5df1d9c3b283390c9205b421292ed903e1efa975c7b90a194ba638d8756a5cf04e4972c49b0e094b8e3278756a5c343ec09a52dd8fb6449c96e52dfa3ea1ad48e352dd88424b6e2758756a5b313bc3ac52d79b42449c88ed11d20490f3e24e905d079d41862669060a5ab1c6c969c6dd0ead4b461a48758a59f005c08852cd8ea622b2965c0891b5d4b2624c813ca58f1b743ac523f8d5248fa218d04d08620fca962cf6b0f721d32961c12502794b0636e9128906f0ed421145d38ba620dc42d52bf807a0eaa95ec07f016142ce09890b2a57743940b652b9869a482a95bc5110d624ad6813904b08e54ace3a0850ca563145c8958143108236840b352afa33a1082956c39108ea0fec40b882aa557109c8ce875aa55311d4824884322551ea628c83910f5211d2953c4210cfa1e063c08874a54b04a401052a38dba4a8638d8758a53f47f439a529d8c2a19fa94dc59d07594a661da84268db3194c21346d38db2157c369529789821ac428d91a588ee43f4824849b23491f5680a87d5054d4a561f28422a52744ac8258476a52304a407d5103a2060f2a947c5b903954a36826866aa51714840849199072245aa944c77910714a1e90090e511564a16328875ca5071be43b352818b260eb293fc6750841486e8b98835099a486c8cc4137a1f604da93ec083016149c69388700a33f1b7438d919ea4f7185433e52798d5249a2936c83524da49bc1c786a909111e663b78798a4ef012493ac5a1036949ce86f854ca4e3125c1e4526f8b961c2a936d239106a172c1e484970e11483e3908764a407493c3b2519387ca10828c4c7af10e5461e02383aca1ff43fc04f51798ca20d243ae516ba1f611d2202c4050a1945163278420a27f164c1d450ff8ee21e4a87cc5250aa143a61d19158a19f1aa4865c0fd090d42ce0958020a14b185484bc3fb08421f6c40950738bae4622832c6c321d10e7e233839e841b161410644858a2a1212829c51d241d411609790ca9b0714cc8bc48a38a6645aa44cc539219d224e28e913e912314cc8a247ff8b121ffa444c54120a5221e299904491031b9c901487b8a2243fa413c539104d21de19290f890e7148c8c341a58b1a0692435c533232521860cc90b290af066c8324855833642ca428c19b212d213e2c290a49097066c83947f783aa360a0b5c53902d51536299854c857f065415f42c1832a0b0215ec19505790e5e1c2839687330e141cc439b870a0e6a0d4c18f0351108e29a842288ef118423b447388c211ca3acc5370eb105be29c816e82cf14e40b3416d8a7205b23adc5370eb51d5e29b87568ebf14dc3af44298a6a10a2213c535084d108629a8420884b14d421241a7831e069a0d1c18f03451f7e3fb87de900b212c40247b590961ed23b8c8810ee11e264408788906f224c41b483f912621ea3fdc8930ff51f1e44987c6902f21cc40b48099112202241ac889110d1a6e44c869a902b226441a47e991322052278c8a309e11df63f4877c907b1fa443048038fd2200a403c83f100d1e2e41f878a8f3b21ac3ce483b912220ea1dbc891076d1dbe448876e8d3721dc34d455990aa156241dc84f0ab120e642b8558906f21442ac44f1907613c241ac83d09e1127641a849c906720e424e480990661272402c83709390ede40283b6900f201c1db477d90120eda002c77d00091dd63ba80048ee31dc400241bf832206fa2a3c5330a8d49ae09381698a7205a2178c6a101ee0bc4163439d89a214ac1ce475d8a6e1d72934c6df205543be29f90eea2ab06748aa50e38a7e438a3ecc0330fb1429e0cd90a6a0f7066483d45bd833616f2831c19b20c5419e0ce9066a4cf16e482c50578336415a81ec19d207919be0cd866e836b065c0da41b3832e06ca1d4c38907510ebe1c483ae8d4f11ac3535035833640d207dc46d01f506be0cb81ae8363065c0d841ad832e06b20e4c1990391072e0cc81ca841f066c10745518a7615420e3c199038d07160cc81c4838706640e1448988ce1222241c4670905121e233848687e70e341f943ab87120eaa1d6c38907590f061c583c0842f066c10b421183360842109c19b042510d629e84348edb14fc3b647658a7e1d923b4c53f0ed10b260ce82c8858f067416342c3833a0b0a162c19d0589405e0ce9016830315040c0417b8a8205ea0bec54102f905fe2a0817e8ecf14fc3b3476b8a7e1daa932c72121a9498e1a891b0a2bf1bcc8af421583360852857c199215d41a60cd9068a0eb090c83a50338a8240ca0c1c541030549861dd84b6a4bf049492ec4c70a8b14cc09e91750a89496e26c92598bca1c5a92bd1a30e09495628a87a4a4a7145438d86dd0909494609282eaa1df1bdc877524f8d9a1b1489c524d8e42413a911c10b24450f362e883cca48b18a48d052438a7a0ee425b51e5869244a2407c6bb101d460629991e4a2171aec922486f828645ba406c86f1019203e23085230656203a445c82d1139202e1da903f0796202c40a48498b2a17ba407c735021a442a3d4d10307911e962998545109221144258889111a1e9492144818a6646021e6c46700da1334445849b092e04f43d387a910e6212c407888d079a) (q (ReplayFast.packedGroup 6 0xb6475e4b9d973a28028dfd12b108a20d48b991be93e72e7418589f314914a4e373912893e733f45ce830b255a27ca8bbc14d025205f24f9c30b060a27cc28884bb22ed4a462889292a1fb0b44173503b829a4a4244bc705112e1cea67ecb9d093a280a5ced43719fa501c24e8305099a2e740a1903a973b309c5ce8121020e43f2a1cc017042550dea03943582424e3267ed40706164ab49c4830b280e12741828c2b19fa0d1ca0554078616501c956849d286a04946c18c74a86b0c1418594071811506e297863b0e9d501ea0d8375280d50ce2ea943180de1e2c42f542f86f65012a16c843090150ae092938ca8371274a0d942b18d145de0929176a8570c14a0d9407020e06148c08aa8a8530f9421254278f5e058aa12c265284709b4a0fc083042d506ea0d81150616133435a851d021a471c75a86db23361b4aa0dc30528360454a0f91f5209222144178753021a1ad4a10c4cd25cd507e5548107283b0614737541b893a0454266812527361e8c82491f5024a041c6c18eab069233fa9dbc4cd020e1ad428e93b6a5bf12fc96f54198c6a1d3a81dc107068e40ea9f6c10b27d9505e2838768a82b04940908a86893b062c24e50fd8a3a43f29b3d19b0e421bcc3a693670e9d4ab6083810b14914a9609692a4893b0c2c24e9415140d45161f283b5228949fe1f2927f255950561858115093a5004a028be2a8170424260814320754fe639093f8893b502c5008115093a042c7375413824a04844c85411a5fe1544a07c4a5281b129c8b3534ba6961c22a05d40709394bfe27c84f706a64bfca04c3530ecd501e08a9405820e39ba9ccc60f2731127622e849ca7ff12943b3449d975a0454185849d0da64ffc4f086b11e2512765d684bf060a14a49d39403139a27744e986df024a172c24e43cf8a6a0ed41e7449d88c2114c22389d513ae0e4429a83b50792417424e5403975a500608a93fea34f12fc8d38476a7ff042473753fd8b963c2a90fc51d024a487a9fdc14324014fe63a6836f2335472636e91c8a7ef0e447835171821645c29fac56d0c814fce1f9850ca6fb02dc9be816ea7e3193c98153ef9cd20b3472f53ed8a3643f29f5c6d31e2540ee093903b24d5441e8838476a7d31ca43b653e78f921e4a9f2c4a70aa14f8e31a826ca7bb4f749f293e31f0608ec6f953e5843608c41178df6a7c7088c1128e04a7bb4f747988de504523c729eed3dd1bc608d479053e1843608cc1178f98a7bf088c1138fbaa7bb087c10e8de6a7b73efc70782291f194f6602293d78b3e06d29eac34d153d4f4e1a38349158146ce28891b2973b309c35a8b9ca7a318d413253cf824240ec90053cd89c244aa2d8c5b10b5e12da9e5c51108ed4f2626084cd098e33f29c5c59127154eae111822f1f1d45ee9d593c922f63f729e4c2d105aa3d329d5cf5d27563fea9e3c59b04c206d29e2c121024a2e8c1a98a86a787150429f835ea78314448e353bf824a04e29ded17522554ea636e93a8a7771ad428c91c6a7730e4423a488b9116434a92bc71b24ae1d629dbc6dd238d4ed699d8704a7671b7436f8c2ca763133441a91730e12126c09c5363899a4d8a9d7c009042545c628d9170a6d3020c9b44d559a7e35741668d54a75b138c2709038a7570b347f242a9855209b23f3c7e711594ea625f86b10a36471a8dcc12523714e9e26a8550a74b129c0be53a3878e3c1a9d0c10f012a1de29cfc4c526794d8e28a86b326c644aa884d10916e14e761a5920aa737041c09c510996d2062c88453998c921a5a9cbd1732331412e82591f4a21327045b4939716e5046e3d79108822b046c0058114a72f06149c08a76a72b1ac43825171824a45c29c9c6dd27230d34943538f897a4ab29c6c1071b054e2e2c7874aa71304846c1529782124a5a9c3c71b101d4e161838b68a70704248c0538182424dfe0848d82a107180c841537da5da109a9bdc10b02714de60418212a6ef4b5c4205375871a14329b9c0b702cd4dc61ba9264a3cb1b9c8f2536f8b5a458a88ec7e50fc64394453911ca6db01040da536b8dba1c129b4c55d04254d9e2cb86d4a6cb17f42bb5363a1be49a29b0c7290cd5270e30a89c2a6bf200c3e646658cca198c2bb535d8b320eb2383c6df0e0d4d463b287670c920ce49a88426a04b050c812535b867206029acc14302d14d5e1e084b6a6ab04347545353a34e11ca9a8c8230f8605aa9a7c6d3269b1aec086832b1d4d4d2e402888ca69320244535319a632059a9a3c6b31ff54d162b386d0a68716741d453418f86223a99fd333267b410c895533b911a4ce68ab912a8d3f1a7c36853378c6618bc1d6533590864a7e3d7910d253d4cce0a1815ca663455c80f52458c5e4912997c04307554cb6021859d075d4cae1da9192a653144425d839125514c9e02c81caa26f44dc89553258e424c8e3768764a64305040c152a18dce4a8298fc5e30aed1b661da86d8a63b1684840531b903e211a98cc49908454c5e324876ca62b17f4320480b8722202a87cc4cf21f14c4e1c786a922b14c4629383d8a61f12c421a530d824a4662985c35502f94c2640f88a90eb94c1e2d6866aa20b0e4428c910508e9471e8e38476a2ef45dc895530580860eb2981c537024a1b9c40288ab0ead4676210919d0ead4c063a9889ea5ff12d40be52fd8d5211ca97dc51b0216) (ReplayFast.packedGroup 6 0x49945bb837924ca498c3908769233612d43518f3f181225444a78181120240fc14c829518f62cac38e88b5093940fe77382e51d993cfe93192652336129491d8c75157a0c641898c09012a049c50385170286041c26391509e5f07e40d64f1f9e3e3cbc7d9821b1e7d3cbe11082271e5d3c7e7c88f8104663c7a5cfc517020e430246cc4a5122a27348d0801511b12a36252944322b216644e646a3a4c61a8c77a49cd803a007c8d0491f8b9a469a48cc59b035d2456006800f234124062dc932682c74f9c80a415982b2138c0b148d9822200841c4848291af131489548b58a5a18bc36687488f33109426f912a8e3b1c743b4876b0dee458a38ec65d0cbe46848b194088d3f0d4c92545a58a2644aa1dbc85f0ba90ba62178696812b1e6404a81851511025604a87550566513c5d784c7093a0c2c18282e9023a126c0929415278a05f40c08b9f120624044e684f90a1602fc05d924b090220fc0398845106a1c1438486a90b82082c38e83a7808a1222174c0950f32513c5d7849d06160c1417486db074e0d4c2d28917122a0edc4ef45a585d21b6c04a830506161e641d38353289e2ebc24e86df120624044e683b7a496360c07e940d278d0e9e54c86df150d0ba604a944f175e131c3cc8533093a0c2c1db83a71532263c28b92ad0902360c35488411086211407e87e9106a45cc38492c305d21344221839d231e121c5488a8f0b4a0e3c81f836f02ae3c02174ca8d078a0ba22d2c57d0d52235c46c8a9908de13dc295852d27fe2a3c54d84870d560e3ca2c8a8d08862a441f283fb0c2a116c54b43a7876e0254159944f175e1274185830506a645dc2d284a7096a04b48cd83a7116a158c48c8073123a082c0e5883f0ab61a7c8ae804722b124760228049090522d697f80948aeb15a42b7866a874f025497f809506a6466c8bb944f175e12741858563123215d42c883a722b115d624e835323360c2c2ba804722b21a7ca04457586a64f1a2b1c563001a15d408886d122b9169604a8353076e513c5d784c7093a0c2c0be84f9123e17042d28919122a22d48d287088b4b0d4c0c080bf02fa142c2d283a50742117c34587688b4b247407e85a49a5f1574335491d86a605f427c891c923f0c1404a835302fa142c0c080bb107e02fc27c82b3289e2ebc24e830b120e2464039871d0416011448ec483094a459a48cd177249604441c488b7122e122435492ac907f072c37b85b90ed91c76159849d060a01cc02483a50742082c0e5845f0cbe1da21dbc0950566513c5d784c70f3212741858305173e240c4808a87139a0d4c2408d832496211407e800700e620d438287090d52170438e817d09f2142c8ae8489094a01241db471d800e129c25a848722ba012427b83b784164a3c3b64095860a2e541858bb3289e2ebc263849d039a025438e83b7258645cc4228481139d1c7609285a59b06273a1dbc46f139e009436f8125098e14cc28b92ad090203fc4208843108a1f84893883503221c242be891910120e1c2d28051078a01bc3c287870f1a0edc3b7883f107a051c1f485d5102a4bcc38e86be9233139c96840958dbe0494a278baf098e1e64299849d039a2a744f181850a2e4ab46c1848101fe1aa407e8105108621143f4883522e61c2409e809505d334bc4044095923a247c02883c5179a01bc26882e908861e142438bd317ba1dbc1c78095207d1e6624e846f289e2ebc2999453098a512436f81270f321454a2d912a8f334fe4a278baf28a651242628533093a1e6424089e08f33246409386df08de21044228da122e61e629fcd3f928ba513c5d794532892517c24089e2a8bf049c36f84c506964eb69d69377a6ee44aaa2ed44f175e1274a24812728a61b7c262853308de516e42088451b421f848b981910f33514409e8347004a48040b684e90286052c0a4804d1012043c1c38798a7f351240939453289e2ebc262849d27f21ef4422912b09c6465a9fcc52d106a463c93484a50d524fe2901c74f24061d32a24c305172949ce06f8e10a3730ce4905518f906a45cca2450c9898a49cc8c742e989a20e7486486a901fa46e20c8c191032a0ba2a2cc5c508c9514e185945328b248046d0884113be513c2408baea8b30c2c1828347173d515e2728420a8ab145489554538616050c4ef479d8f3a043aa27c18b289d51462668138a89f43e424e5449899a5124934544d89d61082a25c8352321512691f8138a3731b7c8dc54478b2e1b42a21d15928864572351c2c50d4a1a8c3b35445a2ba456407a9443808e0442a20c70523461d5aa1fc7b90d3d50f626890c8a87715942f55437807e010c24152af8cb60ed41f292af0ebd492e8bb924aa48b4a940bd52038e424914901524ba49641429e3d2ff2812466c241915d0e4e0e9c3685051a2ee06040bf812d20a14e8603980710041497602093c68ef7145480f44658a2a131c299925d027200941e28067078e20c4272846507fa0fec30988390ef64e82a03c1cb04154fbe05c866ea78302243374cfd81d6103c22d932e93e73684920449d99fa12744f98baea55b49a48d2d0df090133f64f98bad13e604541828cfd139a04249c0941d150d33f64f9812526fe273a5cec2331e4527ce4f98cfd099a2e7435a851102164692779c56d0da93af636e93c09ccf399c9f782d3059e3afa733ce671de6)))) (q (q (ReplayFast.packedGroup 6 0x23ec47f89730c32261a488c97112221ac448d49718d6a1acc4bd48fd8d76441a47dc8fb0c2a187447e48fb92e2185c47d54c9899e14948ac4f198e3625526cec6690869363e0fc81b09af7142c3a7496b92d626023fbcd7b1b3a1fdc78c81db1b1d531e24d8168a98b003c00d845501613d9e0cf92d1047a468279ac30b036536766bd8d9d1e6a07447b3546183f652ea98fc4d3090549fe123864090a3020c428480d901a1a0a870c6dd21c117fea30863d0bfe1d9239cc7af221a47f439c50f7876a14842658391021211d43d488250fb649fa6a5c5250905350e23f83ae9127177498f473b8982224a302c5ad0c0a15da399c73309c21cea6a0c6170cfd34e60a190f69a6f1384277917e9a6b34dc69c8d43045e34d269cc21d1a7134de6a58d37044635021d8c0430b320ec2a61d3d3181952f61078211001252f286bc36b21ae1d72a60c19b042615bc0104d39843634e2a5fc00d016124560208914a97b15740d84d259a4a348a693c083041d3496693821b1a4952ee2ca94b9808206c2a5bc5b3038952d634c82c09a9316cc17981c49a33354468c821f1a9152ce01d81b080af07d402b54b18f161f2aa57c5650c81523ea4781a8a95b16cc0e442bf8d3203bc15f40578b66015c0e45483a90634aaa55cd110cb633daa54c5b90389529e02c81c29a3709fc68d5483a90614fc2a08ab1294b0d3462054a38bee1882a50c5b32919527e02b81c6a93b015c0e1549b80ae52662d981c6a92f13f42799418a92b40dc3af5493869a2cbaa48c345067e2a7aa47d3e7013552360e380150aed522e3ca809aa1ef1c6c87b548986962ac2a43c1ed290b015c2dc81c6a90714fc2a0834306822b02a40c04f037d51fe33c947d8b461752a3dc53d0a7e1a1433654798c5a15daa3bc53d0a7e51ce3049472a8eb050c28b815aa8e716e43384d458b7241ea0d1c02d0345346e29e854104e209f46a28d1b011201640615471869a29daa37c4d900e951b6017839720de0272a35c027202951a63018247214d41ae2c3908120d618828b2c5fd0b721a1c8b25081805a40522abc5b90712066c6d787b90012023404790810a19154e2a985570c41519e401878ca8cb196c3ad5463896a1d943b385b905fe072aa30c5fd0c795176269852d0d924562060c0c1208d4bae29792eaa8b7163c2cb8716a8b3130ca2a54538986153296ec4c3076a196c2a692dd108120fe02c883ea89f04bc1a781850301512645488ab103e455c210848b22554c2632791450dce4c22a20d12f2255509e7028f31047e3eeaa11d4230421507e301859b049a1902a0ac24b008202c2a06c8cf0b9623129ffc24d12314fe636e9440a78f085c13153c5a3d2211a840c52d0a5e42027cbc00d003214bc0584f898222120a7b6c5990b3a1d2a6c4ca250b9a26ba6bfc9b70b9626ba6bdcd7f03ba075c0f08d7a9aff35fc0ef81d31b113c567b68f891f8135fe78a8d7e9f133cec11d8e109edb3db47a682311c3d3db611782351bdd382e7058f971e8e086c7dc4e0b9c1608741178f269c173cd41118f889b4b36947a38e1904623ee26d2cda51c1608bc6f54da5847608d479a4d8b9b4a077c0e98d8a9b4b3db40e88da4a76b00e403a5367a6ce3cb4700823b1f3d4d9e9b38229044637ba9b3d3c71e994bce6f0823b1d914b4696892f31bee089c6f352f3845a4bca968ce1b1e9208947cc51a1a34208a411d8f28a34337f41118deca2a3037c9ee50a1898a4ed26cac923124e46824e6c01b001e02c24b5c9830b9625aa48ac59b03612366304941e8d474b44351919b0e421da43a785fd24ca4d9c46c86a30e421d3c6ca88f70c761a8c93293672336129439087690e9e17f454689cd122a044424192631b2a23dc31a86f7075a19ac21f89230d461c843a686a924ca253c9e292ad11793656351919b0dee12ac25287210ed2499429f821925a24d9c3a78a8d0bfa365448a89cd22a242843448641087a19aa850c21907024f740c2901d02a242828a8c7210ed21a8c3a785fd0336084c00d9150a78f387c1128f9ea78b25144a39150a64f167c0d752d1a4c6499496852f3847e3c82968c52d22cd485e02081aca2cf127418951518d46466c25287210ed249949b3874f151a485a7abc095062536562fe859b122a06d246cc4a50e4214b454688d88d470dec3514a8d8a5a1b346ca915891b32a3400d88d89e73248c49391389e573cac7ab82211e71430616a8eb4a07f3cec6f782391eb11a8e35191668e3b3784787822d1dc51a8e8609263172a0de4860903f0e3a1a8c8cd84a524760cbc931849d180a13348a85035a06a143293ccf2d05aa08cc7d887431f59469629684a5032e24740da855d0ac22a328a8c3191246249c4f28107151a39bc2ae879b22a14306860809522cd45a63048210a1834994931831321821c748cd87210ed2129491d894714062514390849d0a5a2a342668125273617f43a98749111e49e2860d03f23361c843b4926524c6430446088bd06260de424e8a8d0cba281414c8ef0951b14b439091a10d9a2a343a450c1a182459e93292630625454628b8ef122563b2442182d30462509a860c5170e3a1314351919b0db63c0c89582e5108a3b4441a81e522d21c1281fd19b094a48ec1978b73065e498c5b28b552856270278ac1d91e293cfe26285cd165748d4895471d865e) (ReplayFast.packedGroup 6 0x40e2aa1c4c528a946be28d91ae9683550c65e85d11681550e2e685cb16714fae9f5958d17694faeaa1958d27d62ea45d784c528aa21343fa83412b32115414f8bb0ab330da4acbc325139d4faeac690f927d61ac45d653eb8dfa43e49f5559583fa41f2ac6d4eb2b1a31dc1a091ed1411564e18e90dcab23138c89550a18a2a4282ac7c31d14115636a75954308a631628d5c341053e46aaa75c34129d5223e8f8888ea7db04849f654eb863e1acc1b387ef106a4b94a7584e321b54b9624792e485470a8c6a05543aa862ed4aa189cf064a560e1b0957d86663c02aa1d57d2a862822abed57d2a86560c63b50b1890642c48ae557da1f255f2ac5c0b7123556261a0816aab0f147c39b84eb07f5558e7788d7903b63b22aa1c341063e1accaa1956306cd56160a18121099a472aab1c7ef091e558aac1c34123d9486690c836cab031edc411470b8b96132441a870b092e4642abed5812afa1bf4369836106662eb4359831f1dfd5606637957d8dfa1b4c1b083332afa1ac477f957f864a0c7c4e7557d976a55d4504557b82860d040b45579854a0db2abac4bf0d6a55d2abbc32521b955d60a1810d063a43c2ab9c6dd1e7d55c619e8b94aadf0d2c5fd556d872255b2415c5190722172c415556d897e1464239556b8df64982415c4c9105555a61ab8766912f1b7c44b556786b63c0a7efcfdf1d560b4c7a85353897e4d4a3b9c7730f2536261518d88a4e31fdc584482b88e620ac824905d110a49c282fd05f0e09559630683f2a1b343640b65563906a4b92ab0c5cb2665557e2ad866aa157133c855555d892e464a1dec38b0779556e1e28808aa571acca955559899e50dca8c531391064642454c64f2852208c40f87c31152059c27792d2a48742cca8e92428f231e443c3470b906a48e438593130791555e3f7836aaaab184c94452d9899a1b741a292d8a9d353a44425553a2721d92aa8c6f90ec9553e1c786a9299123f608588fcaa9b086c7a6554b8b1e17aa5c6c29f052e2e32aa4c29b053e2d1aaa3c6b10e6902f605e8020aa8b0d3495155438a3e53aaa6ccda1224e5362aa0c6df099a1fac3f787e1106a45cc173926905ae04e2a9fc5cb0d0154f63909418877f02dca7140bda166070403880bd077e0182a9dc0b702de4bb4a71553998720d1463c5537885e03aaa9ac0c301d518c6318859f04cd54ce02094faa68b156c9a255318ac215cc368552f8b760722a81c55b2a0554b62b085690bd554ae3588be69b3b15a41c5856f071a36728e3c4bf238d54a6893875ca63b012498e55278d0e1d92a92cf6d0751548e02281b2a5b31c144418da1224e4b649005521808a53f2a8fc0f50591547637d86f52059546e0e181c500ba16eaa8cc4cf21564a6c6a55517910654568939178aa27023c10b53f58abe4fd2a88c22f1eb1100e0cb819b04c50ffe1ff84df0805543e63c834b1809468e8d19190a5030f5c94051af897e46baa86c59b0365542e301863caa07159431e5447aa06511a941c3512505542637c876aaa0f128428655058b2e166424455038abe15b431e550187ca4bbaa7fc6b3119153f62cd81b4a9f7167c0d94559869a31e2160c2e705d60b042d58558a9f33e7c7c7822f1e5953de1ba8f00900f1c843a743b98a7a0ee484643b7900e0edaa7ac33907011e7610d8ec88eeb1e743ba54f3843a3b8a973c3390d452326262912b108a20d48b992e687ef4434824851f097e1ac423983f711914ad61c892b4a9e3167c36843f787ee1cc2779c55d1de50e7e268839ea9df45d480f54ed867a3032a48d491158153ae18f836721b61fb427794e9a21a539e18f86b30e69539632994e30f0219fa86bc29f0dba19441a190d6a9c7194ca1451cda39a0da2a70d1cd06d9536e6d0912729b5537e1648302a447146491154dd8c2a1ccaa6dc34529b34b1c2779200a9af133438454d59e6e4f7c7c554d3842615740da54d1871611a425b4d898c3219fa6bfcd890ba235faa67c0a701560082a66ce3305aa3852795cf2b299a08cc10d8faaa99b3f4c1138f8c9c1f383c2388dc29f4b533411c821f1f4953367e6822d1f0d532e2ae85650be13efe48c81af0b3e1d22476cdb11ffa077c7a848cb9f6e3efc2388e8e9193118428c88148eef232446580208ab31ddc2ac47038e06123438548eb91d623b401053e582fe060427c93e4a54f18542e583e5076a4a9a9ddc4cd02164eea98bc719262d528629b91271062139c96353b98a324ee2a46c199291952260cc94a0a0d708fc8354d958df236529bbc51726ed3af62628ebca7db1aec9f6539b824a4e6a882c4bd22091ea625e87a8a4df130c9374707899a1c1a93fc60324fd518e19f9488a2f31b9c8bc53df84364f7a9ead3d50eaa4f4a95bc4bb256d4cce266922ea5871334961469b8a2e4cca231c4630d351df61c3877c900f0e1c4034877828621da6a1c59d1a85505638d912287e30174a3140c187e20302a08c08328293cbe01d8f2ea6e30224107530b825e4c2a97dc4c125f506960c781a490c3091c430509b8336426a99fc24710a9213e017884ea55312ec28892a89a97133c6a5510783125042852d37121e5425e327944d0eb525c60868970a11b119c8464431876a1082045c50d011610c24c3c3e5212d25ee1f2851f214925ce88584ef101d25c628884bb267d246e1f2883691ff)) (q (ReplayFast.packedGroup 6 0x123cac847998f7e1e6440f848b084d43a636584d321d1459e8b38310a79753b4a4853b989764f2a848c4bd27711836306951285970bf484882cb042d46fe26391be9ee74dd47b94563803a158a39cc5230e71155ea3b8556ac0b04948e5528b89824a2a106c19304194c3e987876aac07176c38b56018d920e72affc6bb18d957f61a686512bf942262dc9088ab73049cadc4c29867a0d1461450d9816e43641b348a191421faaafec841298f3684893875b0eba13bca6355fb8b3e1b5aafcc71b063e445aafbc2692a1a098a6f3c2391bcd0e8e9eb83a3036921e61c6838908391de638d87368d6f11b423582c68c970e141c984310ef2193432586b68d7b21e435e50978eba125c84b55f58dda1c5c2f3830ca637455ca2a52bba8ca22ac05b92baa1cb4c6c2114d37869a194469b875b1156138e8ab90e5203e138c90053ad898e04841a586e7275956e63739038a4bf185c39b483980da497a35bc6ad0d6e20e2ad8c12102d956b605b8baaab1b44b42a6477f898a1dfaa6ccd370242131436e94d92b1956ae09091aa81230fbc048537588d24dd2ad2c2291f1d54a6a948840a0830484a28453da0821cda1f5c53d07d54c663ed8da109de13ac98c5475874a120a936c4c50b96153442295a124d94e4e3fd885aa67b126421352878df20d443b552258fb6152a3ccc7bf1b42207c4208798a367042c8d952238242488a8cdc517267a51d2825c6b51055410e82590269927410c34d4c8dab722102643c64f14212cc63909124827704ec22995f488ef042423b48a9812605621e6c1212449059e0848bbe82b7003400e8110827757d422e95a5028601c40b3813b19364e4c64b413bab4a57d409d807108ba11640b3815b186e30ec87b84471869056e0a18c91191a1b7464895b1250d04ee0388c33115257d4ad2844700e230d403895ad08ba04840b38c3b0b9614e42668447099e14a41e68b31174a041c904813b00c6056a598cb37166a2cc436e95f2915357d422395a502ce048422c845d00e232446468c87191202dc4544167824256b422c845d028601c439090e3233643e42528339088e1d9490086490f761ef43df904922e6207c0b391991925059e26681672656327408493b882cf32341df8c8882b714840a187a10f4636843d7816702b602cc04995aaabeb56940388ba502424e3461c55f3a28a193c1f283b5103a46742738808abe3457424484d120f15736288810b0d6a2322ad2c07113f156661138ed6a9b73b240e78ed0a6271aa48ef521da23234c6aea836680e34c4ca6d80710286566426483411a62172c90e4d31868211740a184c91a624f3c0838bf4a06343bcaa590310e91536eacc94db0b9601c40a184c90682487614f921ca9b756b4acc84c900e24c4c8cd833921f211740a193cf021231aa989d31300e20d045d7831d2b994c4ead280709a87011c6a14d318242132429c86dd068a536caad88830f4213a42778d310e1121c69d887ee80e321c40389599140a282c36e94db262521c6038959910e256b2af3c4c92bcd21c6502829f10e1578e1e480fd08e2579c50055d3847e3bb29a4c6b5104d21c639084c9140a172c43895c48eff220c3bf888ca29716841d74d31a1524b1c1e2934899fb4f3c90484e329dd01c603881652ba501c637e83112bc60ad4ad68ef10e4214fc22e959909921bf437c84490eca1d9c32f833905e60bd476895f11e1601c48a58a0280e334c415a83c309b612dc1e0805b00e233f49d18d78a29714b445183192a7a45a48a548a386ce048445155f18e421a2c3b25341a6824642af7c6492a7d4a6e241929b22b94cee1da945310821f6c8c95339a6721fca91ec6dd247a1c24270933aa47b1b7491e55ed868a282aaf5c0450359556e09084c90a721b74a6d83452072220c3d0920109ce1c24854955b0f7957a608493ceabcf14b493655e5850a3b8aaf1c6fd062d52362dc948cabc32fbcac98c2cabbf0cf41a289f6abbb13143f587f30eff449c8ab877eabb706740cc8302abb303ac0598422abaf18d419855d58fda1ebc8fe54ed868a53b2ae9c35d06823c0aae8d3c50d015666266959908b20d044fd8143279e041c5d3519ba1c612948cd55cf8d5242aaae3c143020e4f3aaccd5c72b9e5662ae6c1212b9a436aae7c4cd175e280c0a18107063a48243d187af089e05742908c52ab9b050c50155cb84f23b42ae4c9e302162932ae3d5990242131422d834111460d04ae2920b140957161a09140ab33311cad689fb10d621046d0902917fa56649058c4f2b870ce48d855c18e42479aabdc1212af556fe0ab8de0ab7b173436f922f11061f848ecc127068e47622cbc5990b2e4562903c6b323bd04ee09d920723e556ee1588b68ab731f6c1df55b7a29a4822adac6171df54d2e26686df2695467e090919eab5b4facad68c3eab630d3464855adab5a56c2ad9c0b7285156c69f58ba4ab5f1aa424355adab0a4fac4fc55ab81d60264aa7c2ab16d14f36194954e91fb146c47e517f8a2a45fa9cac4bf27291f76358882a8eff4f3496346bf8fba1dfc35f4879907621e2ad4c5210132057aad3c1b91da156961a0920a87470e8c24455a38b0206a2ad0c0fd2761553e30b873287f70fecaa78730ab3f0a6c4db559d853e566e3e08168a3a3050c8e85599898a0d1436e812129b634dcac6c8412b22) (q (ReplayFast.packedGroup 6 0x35c473196b91db641e48a5841707455ae610c96b31d72183cb5196a100823b4c9eb8ee10b065ae4b60c80110be5af2b5fc59526d95af60e681e503fe3b2c76e85a7078e19ec2ea56b9804a0864b598eb90c1e5a8cb50804127ae3b842c19093078e07fc76e4e37ad663ae430796b92d463b4cb5096bb03ce3b2c13c80c51c6d5aee10c803b03595ae6b598eb92d6f0864797518b83de462ab5ac2050e220c5aa5ac0ef29695ace1138ee2ad630864993859f26da5ac40fb96a2ad6307dcb5056a9ad52374c6e7822b1bb55abe75c8ec504563afab56c4711e0d5666b56823d2b315ab676f82231df5363e01d8d8e807b00f49ae56ab9dc6089476456a9ad523b7c1148efaad5309041168ed6ad4f5a9c6e7821b1b955a9e118821f1d715a966f08ef1043e3b8ab51d6a3047208b476956a39dbe087c77656a19ba2376c1108dcead3f194c7885541824a5502b4ec3c721515a6e269915ca31f04948c754c7868a531a9afd35f03495a66023961aad135a2484843a780920e9aa0cc32f28314bde985850b25ed5a5e95284b6a557196c95551ff8dda47fa92bc4bf0d621b7492b56958a8e196c42087db224e4b6e96d843088eb042423a56938a5a119c90886c928ba1d24023840726b95a460c6813aad1f0d14905568d852e0db2a94d52909015a2e3589290ad132094b43c7db26555a160c583d8ad07062c87c568184ee3dc2a7fc523020e53fa449c893061911de28e8476a3f30db48fc8134a82f0c941b6530fa82e4c3a964c1892475491e92392c8acff14b4286567d8b6217bab3dc29721fd59e682688928c0f181c1f95557a2e6555ab3bc5930e2d59d6217866ca927524c53155238b3e548ab04c57f2c1159ce36e875cace3088c75d45398ca214e4ae2566f8b1e18f2b36cff91f3e59ae1438f70a31b0d348c6903726b157fe9ee826316d14b86084806d25c123e647c912aa91f1ad48e35035a0d2180c81a512fa25e12029efc0fd2155245eaff8c809223244448b50b586820cec54f4fc99f8a3f2433a8fc69e930f1ca36497992f23aea798c23f0b0e523a4c5c22d1e3925e676982251ba1245e4bc89170d76262a5c3d04d08560fca274c6510cb62e1a26ec1252736041c18e87a10f4620c43d784e909ba05722d7d61f22d21d921d7c5af0b620f4c1d784d30be517b62f785ed0de242d2790cf2127c24f7c7c14f219e623d241108f20acd302fca27548183f6460a8edc51d23b5434618e851721a1428e013948121464052b33c2531e5d0b6616c951aaccb161c11f9080aabb1f6c893955cacc7125c3ab525f8a460cb492f5661869a5362b2fc03902314df61da937cacbb0dbc1bc8fcaa2271c6c8895515aa2a2102b2dc84d0fea456a960c4c5258151062639440ab370d040a183252b3514e6a6387ea82df14e41da80b702de4abab2cc6e7067e4872ac6c05f038d541642692d18fea3d5a7edc651298d3d2e36e91189e833fdc7a68f3d844e3e7a74ec4c72b1a0d9a74dc7c124d539d6376876a861f5414244915d0832134498242fb8432190216dc219041d0b6617c82fa85a30c3c0e4805d096d0b3616882d91d360b6c1668e9c85a30b4473a8f4b05ae3cf273ac2cf05ba3d02168ce751cee0b4473d4e9b85b23a6c16a8ea685b30b7c16c82d31fb546868d092d0ac672c24b198f6723434684120822b1bc51c5633b94a287bb3a140e78e98834f1c541ee85f28063162c16f8031034d52c601494b100dd595e09796152cab142c0c1565386924c22b28c3530d45124e0a6817a82ab18541f285230c9e1c6c29b83b5228a467440d84930fd2443440a840102aa1cda970d2e12121593e1b783108fff1a643ff564d85da0b0ab25ce6f05a63bd2b24d6492c9639f41678f42ac970b641668e9eac933d3475482d31fb9591e6d683c71fd91c362c8870d0da1591633c867b201d59060049640ac8703cc0a84a2f8a22144c28b8a2eac830224afb563f8b9a2c92a58d4b1034958f6290852319b92cae2628b2aa1431acc850550daa1a09a40d6563b8dba1b7c5d150df898a172c2a390df0e0136c67e58f7503ae07540e78ffd1b623d44b1cc03b2c6f16540d9563588da119c08c52b38e8e4aca8e0c6a1058922d629688b523821d22b19d2d104d62c22b18c04d2c5f008c037562d8112085a761d1f5021a20bc3db81589bcf3b0c6f348a18e360d140a183252b360da424d88a0ac571f6c8939612ab9f03f4ae756298cc24c92aaed55d0ead589e00881c6ac4b1b5c98f86d0a84f0924b0682c9002e534a763c1dd21013b0e7618ec7045e08c470d4ec79d86383411d94269d8708f411f82331c09379e7618de71bca0904a134de7846e379a761cf371bda08d47a44e5f9d8e397c2388ec2a6af16ec9ab56238e42451ab10c6e705d5587e305821090eb041c44c44df90da21d43ed9157203e153426f848b0841587629687210e91586e0798110ac33119c23586d6ac2f0d0c9424f5786764502248cf570621107e248841f1029585637c876cac27109c212849725b5364e37c82170c161d920b7c4ef09ce364c0b7561184f60daab07c7110b224d142f8560d8016002412482130ada0b22b05c0230af60fe4b04c3c7072d581e16182c50026159c0e555918c06429aa89c517225553b60848898a9230d5c93245e1a27657022edc5e10bb6458aa3bc16d02d6) (ReplayFast.packedGroup 6 0x4dc8484d61a9f61c5a5b7cb6f071251725bac5e70d2d2dbe2699050950b01c45b94a83867e1b9ca948481024a5842540c31d225d29fe327955c931b0a7cb59407196f226340388187088e14a422e923b094a29fc39091070eca114caaf83310e9d29fe22e844716d6114c5ba8b6f16f6594c5b64a79903e4caa4e2c7ef1ead01c60388b64931b35840c58d61131a27149f24a758d921d324e2cb6901a6111c0748b7d138a0a7c05b8e4c827b555c09e49cb86321d3a4c6c98d08b229e24c6cd6100e229d40c58125131a14ec5bc83c313962a143908a7d1506114c53d9105251629fa53ec6fd0621272e5b489cb08ba2a024e5c33f08a6111c53d930914f913a61ad93cb1e0501c65bc84e916f6272c22e8b7524c61c848278a7716d201c49318b69053e14a48d88b6b0b961bf41e18fff1fa21be42d78fa901a2396c14282f31ef13ffe39090309727041c18e91f896fb050cad549cb9ffe2e4c1838fff17262df44e54fff96ee1c84aa886f924c614a419896230e9e1b1ca93845326292e46083831d02b92e261da864f289a4b4a5bec309062913a65bc8fff2cea13a486b845908ba2a044e48b7d0286556a274cb792cea2e243aa8b91088e03a422e84e90cda3f5a35ec47708ea162435e4b9185360a7c584830908ba2e425c4d0f31ffe468c541812116d60d0c22e8b910ca2111c5c492bb09de4df28d1cb6b06860d847ff813b08ba2a0432891a2aceb2da40c58d61a1f235849574fff9ffe4f9622e8b749fff3ffc9f2967516d14f960c4834f27c959d686b818721e62dda216c42d0cd9468e36e91a32ce53ffe32886730eaa5b0c5b48343053e5b140bb96751ffd5b1606a8ef0ad870624b3a8f10ad8300240da56bd863a0db288fd4c7223d1e061da829f0ca654fc3c09192ac23210442687e10fea584417550978c9e425ab5cc143063a436ab59d1a90eb5105e01f8416ad63194477e52af822a39ba0b7c12102dd440e28e84cb220611d26b9c6e706924aba6b0cd731ac15a660859208ac170d04861560986aa5422418c831104a55b2af4c1212515557e2fe955f262954ee48e93d6a6af41fc9ab473b82861cea866c1430d3643340b441f583ea526a440c125110145368a69198a9db54ec24c9350a86300a4b045375802a007c09994d0a6df1bb473a936f0ecd4b161a38ee89c973d9472582851f054a0638b93270fed49d629f94a92a36140c9915203856e0e028e5c2f32951452e02383aaa20b517490896992d25430e0a184c12bd135866b089bea127131c9cd5051a8ba1b242968f6d25893ba6291832b10e93b760e294a90dee483a25ac18102fe12d428594089dab0714a5381c30ad2001c8284ecb8036007c0a893749d6f01b40849104879f01b41e74e3986ea1a8a71bc919264e1d2a6b9c1071ae537661a68d6e9bab050c8e54dcfa64e0e9c0d64dcd830a4c2a6ddc51d29d935ce0848b5a9ae3050c09091ca9adf050c9e74d6d8cb65a226b3c52d0e42480a6b0c10b020e271a587c10b2d1120861da84dc8ff7148443a47cf8b1e1a1431f476f881e4a021d1c50d0e4241520e4c593260900ce0e48033045a088411596b30c1e08641d196af1dee3b940fb906c87473b241d18dd7104241b21d1d36d20fa168477441c9806608b411096b3043207241d18ec90ede3744b5f8eea8edf07dca40907d1bb1064e0c9807d009a1dba1d1c1c9006608b411096b304320e8c1e387cf0ff641f40d6803b1ac11fee0fb81fd1ae51f3e75d80e11b950e8e0e48033045a0884b5987cf07463aec83e8dd087471f3c0e480331ade08b410c907d0ff637541b882b9161e37342d382851b7603346b0802903b20e8a587c7fb1baa2c346dd828d0d1e3772586c2f3294d1fee141828b051237346ee8d451b751f3e019822d2d661fec0148b0d0f9e372c06c8d6c8f9f2c34587822d044207e414287ce961b08b41108ebb1ae6079c58682851d991fee01982212d661fec2d38d6703ee5acc3fd85a703d63ada3fdc03304425acc3fd8d6703ee35beb598ec89acf3aec0f28ecc961f2c3c6b781e31ad92c3e0f681f91d6d2c366e880c51c711fee0e68033045a0884b59828507461f3c77881f91d911f3e6b98d610192359a1d1c04f2862013c2c285d50c32582415fc8030f1a01ba0e4c03304563c02019d6b30c1e086475c80332d523b5c02082371da607dc0d640339c6e3b6c2c283a32d663ae430782192d6200cc0fe81f703fe35c4b518ed31dba5ae4b5087fb2d7900ce7708585078606b483e81af000e002c022803b1b9e156c2af85951cc635c41fc8edd08e200cc3fc87cf0f56452c7708b0d03b23b2c0e482e305de0afc76a4b0d961a0e7458747fb90b6398c02087fa806700cc8494e37ad663ae45e4c049043249d21d1d6b31d720e8c0fb8bc88ff71fec8614bc987465acc75c82191792520476e4bc9ad663ae410c95eb1c6e35c4b598eb9043241b476d83c71cc6485c6e783f92c161fe43e781ad00164c9c0d78ee10abe11c45e4914b85ae3b5416382e305de3b2c0dfc04f0b4e07640df4bc997962f2429583a687475acc75c860f04325a8cb508041035a0864b598eb90c1e5a8cb5080411da64f5c77085831c6e35c41d1879b0b2a168476e8edb2d82430e01483c70732582423783f5082f046400b90c287470864b598eb90c1e5a8cb5080411c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x2304a89884522e64822228c8c108b201ac1c9893b128e0ff62629513108236849b941138726044c4a384c500d62304a8988411b424dcc49d43a3929a1bf41d14113822623021d1c9372a5a4ff2089c3891a96250c1c986fd0ae6158408989550d9e1712089c01b003e01ac0b281510712352c4a1853b129a24ec1c684690ad214a4a6883a32d9a2562035c8c100d6251cadb89430212003c00f811307123ab41fe845108ae1cb21fec39312762374035894708ca256436e88c12b6e250c084851d238e1aa4007801f02260e242b78569129a199c32783fc8b8b1ac40848eb488cb230437e85c512aa4a5c4a184cf08c917164608541071a11a429495b70e42413c4a1850d124e14740848141261a487c3d186a90f5e484cb1143fda026323480343e1903a229c5c4406b91ba01ac1fe83930dfa0f8436e85c487c324ec1f089371182145c1fe83930dfa5a542e2c9592ca25b0a1fec393098a250c46083fd0b91121e6f38b0888cb0e24007801f022254c424343e9820e23221f0c393098a24ec1f084650b8a0fa44a145c982124a422e2c9550ade158426888c109024ab44208927224e4aec6ca888712b1119623296b31285119626283e987d24a421f0c39307c20ff64a183930d6a242a1f0c6a9098a0e242689159118213e42408845106a45cc4798927030a44d2035c8dd0726131449d8389071601ac1fe806308ca44ac42285c50d5217244a184d107c2121c2e095a08b9324ec1c9806b0b8a1314232912b108a45cc42091270d6225544609199261a126c493924d126a361c4ac45c587261314232912b108a20d42a0838b23be40ac97289270db604bc846894324422302232c51711810ff646084c50712145c43588f9108a03f4084883522e6250c85484d12b5e4b92035c937126a3c644609453108a20d403592e5271a242a035c8c10a2e514c4219049098a433c1e3847512860e24007801f0d5201ac1c1c111091101ae37f851728a6210c82484c5078e11d44a1806700d617242e2884522e620d488687e910821f6c45783830a5a14ac4aa8939064a4654355958707ca246c1fe84650c2601e408f92889e332304a298845106a0e2490d87032762250c35480fd1e321222867d453108a45cc41a9239215204d497281091286491c78cc52d0a56255449c83e50849361e32d83430eb932362388eb2884b21343fa88410fb60c94897941704fe09f421248f3a4d2433c9df48878cb64b521c9c3930e5f0e24007801f2b6e230408989430212116475684530e5b24dc1c889388cfb0d2c37394952049170e0198eec87270e4c4a34575a72e1fba293c52709bf061c1ec439392a20e4c2e1893909be15d2325c4c71eae44b42d245759276003c00a89590c9624d41a981851cea12d49f7830706162404479857508b60adc49b80751b0d192e2638513225621343fa864b126e136422d9335129a3d5c493464b898e144c895884d0fea4cec324932512aa192c1b383391ce9192e19288c089bf25441c9893912761d541c4800f0ade007c2b4865b09be3c64a2e894312164cec49b845b1182046433396ce8a9758ac2a545c3872624e42e1894d1276144c46e8c8d203d170e46e893b0726116c49c89370986169442087db2b15137e28983e5289255743ab8841091a44aa1c9c39312a10fa608488c087cf1cb48fe439388aa0e4c22789368727230449d864b129a194c26388af07ea0e0c007801f0a2e120498f84df1082210c08989430fb61ebc824910d021211dc23a92a90b120e4c4aa86ad086213b427583e707d2221c0ae925f013e1cbc3c9867d0b86214a954c94d127615bc2b4852f1d96256433396c48c9724ecb6888c1263e250c9bf88c1126a192c22a894c8c97048446e933509b224dc24088430f5e210489387db02124aa443d811f0246126c45792db12b20d549328955064a474c27681470c954b6e32792daada3249c4608125263e4dfc4a151f38b9e47cab67c10d1d654c7e1c4800f003e0444295931ead9b0424b6256cb864a1de28c4d18910854dce090814326e55b2619296c7867644ba8e9c51723a53b2e29f8ecaad8b193c75954d18a5214eca6849778d6225dab61c185071215cc2b092ff281e1b448ac4ecbaca23b2ab59c4d11f1314b41c4800f003e3e229a5c1252695595e7cf8fc104423fda211c3e5076a4cac211828f05020a347af56559a964f64a6453758a86063295ac3552cad46861aa904f025e59527b3c4bb2569120e007801f02221bb429f838909a6120c27b876728120d449ba4df99ece46826f4cdf91e663c8c10f8de8a26f44dc9ac5675acea2334291851d2ca559d628a9674ad5f142c3a4568b8c9e25eaab4c6ed2ad159d628b85112c714e8e9d18f0aaca70e244c2945d12ed58e61c4800f003e006c00a877728ba234ab08c35524c956de1c4800f003e04446a555998286555e8a79208a89b1bc4a26552989820c7c47e5527898a5a2aa68d1071d971c84765544d8a76135ca6853e5840258e29bed5992d5d4cd637892bb8a8204bca684d39869a34e2703c50309fa12da6fccdf9046208947c24df99c0e086c6fc4d7b89f235ea8fcc6531945468eadb8158a20b14b48ac505189ae1c5a4bdc3b5072225ea6c1c5171e7e126c6c141579fda3ab40ab8e24a0630cac240810726693de61218d8e9cb707f4a7d4137897a) (ReplayFast.packedGroup 6 0x3f741b387ed221a0d5c0c392710e6a1aa416b90a31d52134c08a52718a2a148c50150a38e2e07fc8bd40fba6de1c841b0833327fa03dc89e8089063e03ec17a8fe881f70c24376872106661c9c394850b0a0613dc29f944906aa0bcc0c684d7289a1164703845d01ca03a406f844708a603ec851927102224dd438b94750fed49c600380090782085c2d8950304d24a02851d0a3000e00241e082170b62540c1348717264e58ca851c11125364dd4923871728ea5894a2d952c81f7004c00b800b01f60f0410b8115214616c4a8195f71bf249c2a24c5030a7e0c0ca4d9448a6df1c841b0833327fa03dc18f8727058a0bb47f4408981ee4ff418f872106c20ccc0448310a27b4ff43908361066644f29b0c7212b05109635994e7113a226c85f8835284103de1b080f727fa0c7c390957c81ef03dc19c8425025e4196285905b81a6060a48bc4cf216103de21280f706c2063418493fd063e1c84199905b099e1b4c48b505b86c2063427b8339084a542407b83090df24ff418f87210666140c29f845d088e416c9a285b7096e04aca218916a0b70ce49b09508922f3fec359891681ef4ff418f872106c20ccc07b846f022a042c75440f7884a0ce4390836106661c9c394936f20ca067481e951f002e002c00f80f720b640cc10b80d1018e5434afb93dd1381416e37c833906c21c9c394818d140242ac6a5905b0b3a15dc2db9508a0cb4dbc21283390e420d84199949b031a41945008d4b10b25922a4dc50b025e526c0c1536f820e5284a68906586c2063421286f906721c8419987290a1613dc29f811502b6133ca83936f2b6e542422e84590d96548c83280e901be0394229960f0b7217fc3fb952da84a121aa83c361062d53461b093fd063e1c84a5ac3331d51528619c850b084a04bc0c193fd063e1c841b083330e4e1ca4b1680d12936547c74482711d1d526e37c94a0a92b056cb24536fa2ba456482883890b26056c9b7442586761092493c9011ee110969fe831f0e420d84199871913ca109449384d3099e30248e18c04924f2794083811518061aec18887131d4d10969fe833906822a7c38c84252a52300a212d3fd13ca148c21286a9124e40c4602492789ee137c449c361062110961b08923124e109418887270e52224c828442589ee4ff44f2944320660c7c6028481017e210c600923f09da109291fc5230e3213dc3d7910d02ba48fc39a547590b2167cb1253758e2216c4166819726e94ff61b093fd28ea0d5c19c872106661c84a4a5475a7fa0d8439083332b1e51d47f45495ab1e0222a3ac341157d51863b08fe88ff70d043fd5449a8ea06329fed3fd0e42563c1b083330e4e1ca4285944928c21be40978355030658b406380d129365254a86800b059252861818d452a115256390949b0df252540f28302a937098c9ee8b78a92b1c9ca8f82ef1d433a84b408fc09d43041c750547585b2135c18b54718e4231daa30d4490e4251840c38c76a8c31c84ac793fd28c20ce489754618e42563c1b0833318160cec7f454498e42563cac153fd8e422822044c7291fd20bcc3b08f711ff259b414782170112395a9f7c677238d4d5608a935496f751c45bd53eb849e21529e1c6770bee0fe4310539783ca472a9c7c21922d14dd62ca8576a6cb09248b453358b72071c998c0110cdd4c6e2bd8620a5b7079ca4f45d582ee06322a9c80110ce217c2a985d4a57707fcb1b44698b5a11a25c5c6bb0d662e2a5adcb610d622d6a234c46b08d2163c9b252a98d1217f43355291809a01ba934c1ed29353eee233846d2cbd3e0e24f95069c37087470d4ded9bda3e0c6f9822b1c093e0e120822d1f0537b67068f8b04523eea6f1cde3046208e410f8f289bc7378c6f6821b1bf9378e11082331bc5428e83c952322b142662ad855d0cd118963e986248b5316a48514e0f8dea426217ec2fd2c0d38267078e088a7b153428a853c92f35a9c4bc524787524d0cb3b523da63622aa910c6b12ad90e661e383989e632fa40d08b46892b00b4798441f892a107a34fc1850d3d01fe03f9640a437131491e45c989761722909c4cd277d471e29196caa15305949ba44b586a612d223ac4c108e916be37c85ae8bc342a42f04ec784623b1a7b3c5131ecd0836116820c991b16346465083849a420a828c6ed20a144de16b94b48f9f17f43e74d4985da0b1223bc4c108ed1c360f98d488d3b1a74386512d8a2e58f2889c72b27d536766ce806a9cb700ec72d50e984aa518248ac2611229023e0479564a19f14ac87450c7889201aa860c43900d542a621d806a85831264160508d8a6e57ca83fc6dd29414136266919499fb131c67e50138a324e3a106c5f90419401e26392089ebb1494aac4f19868a55ba6cac0450221323601a839a92ef4f0c0e5805d20fd256628b913692ab4cc43f9494d8212278a4a1c587202924ee07c90669273431c8264937846608e46e548f385a60b5c7ae48af8a5651d2418c52f066d1cb68608e7c8dff161ca3546ab86de45da333cecf1dca09ec77e44658686444a228c0b72b110ff64bb89848747145c8184393897e118429a83b51061044e252920e80d723041c98947022624d40358143024246ac22e894c8227044c4a3839380d60e4c49d83fd1181044e22e839308a2044c0c583a282270e4c22889370992044c07e806b128e)) (q (ReplayFast.packedGroup 6 0x120c2e2819902b60c1c185892311e206e4730837b1d01171618391391cea0c2c1b9837506de49d433343bb82fe495407b8719238617141dd8c6c8b8b49540bf80f7020e0cac1dd85c5156e048434d90cd0f5a0ce46d08e7526e6198462e45c582fe03dc92a852326ea300ca77909287771aec890417f82fe137c5d892550a160eec5d69683175e120442088450fb617141a994e7094a129c268876b03062e9c324866101664a645d545c5a4aa137c5d8817f07762eb4b418baf17661334544812125621124ad643bb82fe495407b872108de17120bfd471175e137c5d889071216495407b852307762eb42ed817f1511176e2ed86490cc22eac332c0b70f324dca2edce75250e0ce4a058b9487771bb44838727121643ac394850309ee14fc2698307207a2e542bb9139012a39d4585951b06ea16fc1ec83bb175e20e45d344df81121c9c39484f70e6a1bb426f8ba5120e242c2ed8a8906a639d433284d3060e40f45ca8577012a16e458581b928c1199626f8089174a176c5449255175a0454084941c8bb71cd404484df174a13dcb42925509be02245d28735175e482c18383471729137e04480f724aa1cd426f85db02863ba443983390f5a1ec46d0882925f630dc269893512621bb439384f71cea40f433293731869176e39a84f72d0a1cd492a84df028603dc19585db128a25c449f84d3247e50b22edc5db24aa1cd407b84df028621cc3d68da1060e465c6024917928e441c46e44df8e6a137c48b80f724aa0cac28593fd15720d4c73a8185261612d4602890106162c9c0dc829d1d9e0de476653fd89be51c439a44df922e1cd404484f71562137c61c503da39a1b2c38b491781ee495419587350e42245c1998f010a8649540448481108a45cc8498bfb061240f29f6c2831da1245e39a925501ee13dc1d186a90d76176c0ad969b127d176e07b92550e6a0e8c354832b0ce6176c08a810727d91cd607b92550a46022438c93fd187a2e94359832b0e6a227444d90bf105a20d48fa8c37122e470c61c4917987a1c9c39084f7122e03f4a1054d189ee1542a4dd19717294ff69fe8bb301ee526c5d792550a1612044218845209246b45d694d115120d4ca7384a7030a05f2a73cbb30e4e1c8428584f72162463ca8f9361172953469fe925501ee2ecca4d8baf0902210c82491ad175a21148b987270e4213dc5d78bb3098a482407e90b109a249b45d354a1812a2c2aa4dd25501ee1c84b4185c59766045436985c517594ff607b925527fa0cac291871928921acc39a889d113642fc41a81072841512663a9107157a050c43987b110524becb418c6ca7fb0cac28593fd020e120442188450f5e45cc34d9093157a373460453fd8e32470a92ad25527f940f6390833301121ca4285818d06aa04bca4d8183207a031cb1680d100165434aff5255a4aa5124501947189ee5a12a24c8c1117a03dc28a9255139e1bb439387290a0614fca2482c513ca45c450084d3061626aca8d81b928c2281487591ff0d9615dc89c85bf077620e44fd5461853a3b441bf8f68a8930c1c92a45db8dda140c27b853f0906134c8ae91590e2e510c18580470bb6473407883af875e17ba9f6cea906f639ba0bfc72726ea0b141a98e7522721ca4390850b030a1a7c15b817f281e0e04b1691ff066e02ac3185255939e49549fe93ed220e280a9f6d255140603dca248a0127da264a47ec4c111f951361bd8fe8a8935a0c9fec08913f14dbe0858a12a4ab02244fc9255139d4d861a886f926de4a1a92ac0f7140e1acc9b085150e4e1c8427b88c926c603f44f290b109a227ec92a830513554dd62858dcca6c3273c50395cd140103de39080f7141147362c9859122b10f36420886a81ef03dc1e691cd0e424d8207bc72101ed0f360448721187e441c04491cd079a51c43908c3f090221148b99093250e302a9b7c12f0606060c1828d44a4e31ad464043cd8e4249c407bcc77011230fc8838abf239a13dc07b83cd060e32021e6c3cd2d0631ba938d1cd24e21d84390850b271a04740908183157d4d86a1a8abea4e302cc2178649098e041c39084811082211463287db22e6109c24c8138a39b1c845da40f7ad065a148b340898e42022407b8bb4a14713b40ae4a7da39a1cda07bc08914fa03dc9389597139e44bc5d74a7d81ee0d8453e90a2a4e30cec5ca50a381122ecc07b80892b2e1c841b08333214649c489e50a389ee135c1ec86ed172a0cec281853f1fd251840ba817701f6428a938c4f707b203dc04495970e420d84199872908a603a47e092711ff25184ab88a88a4e319cc33b86791fee59bc7f9513d88ba2ec207bc50b01ee4c2c097835503060224acb872106c20ccc394962d01a249c47f440f7a27a03dc04495970e322ecc4e78a8926c2050c9b787bb240144f6044913ca6df148c3d7910d02ba1cd407e86a90d6242ac5d6536186c22ecc544818d22254a060c68f0081ef03dc044913d01ee0ce473a80890e420d84199850b261604bc19c81832782565c06892719f3e09c47e0513d86822a2207bc0892b2e1c841b083331fd203dc044872106c20ccc1aa818d08ba03a4acb9143176103de044959726c10226390836106664ff407b831f01123fa2851cff91cae25de1478f7081f716ec4bb40898e420d8419993fd01ee44f404480fb061a4dbc376831f0e32) (q (ReplayFast.packedGroup 6 0x6846928d21095e25e237ac2b71bd21bd469584ae8deb351c69d821b1a9912be15b8381065e4074058800b02a211247b9400d856e0e041979263001a12bc37d9669017602e437a46fb96f63c0a37ac06b018623dc82244af856e0e04197830512323b7c319800d257a25e2006c2b707020cbc182891901163b7c00684af0b66032c0678979161223b46c686f503be076c7e846f59eb60a2c796400d801e003415b83810e821d0c8f586f50d4e0bbc257c2b707020cbc1828edf12325124065897882630b5416b8e7c8117112493182b7060a513449c8de3173e35141c0832f0ce2156c0d78455274a1d1c3a0808b0df6004c00b80c2811712b425781310116021c0614de3856e0e04197855d0c5206bc9d24939a89a0adc1828b9f1a8a0e0419783071dbe498c2a09177226a44cc09796690a0a01ac37d86710ae224e48c28ef324960c0c2528de2a89b0adc1828b9f1a8a0e0419794488df7159c37d94dea8932c247788ed12806075c8c18f0aa807536c7784b9f856e0e04197830506321174a27918f0d0e2e7c9d2c2b707020cbc76f8830a31f41f40d6803b01d53f1e7c782331f593cce79690ad1e752e7e5848ef11d922e7c5aa4ddb8e861d046ed4edf9a4e083c9b880eb0022002422d80749bc714b41979437288e510c3a1815e9bb71a9c8f54b9d8f7222d24c5c559157124de5ce8f32906300cc46b88311dd9235e0198ede9063086c76247bb8f7624dc76282311bb51eee75d95d31ba11aae1bd897882bf378c4c5411b939e0cbc1bd811b1512057c5d785172ca22edc18c87bb175220c43558bb311ae21044218845224e1ebc8b98fc7175a463c0ae80fd287a2e9c3d294a0a31f05042779135258e2e5419c93a5231d3f1e8e9930d028244d45ca46ab86f6046c54486ab139d1eee1bd811b1512057c5d79651176e273c18c87bb17661aaea01837b0a5a1b2426986ab28851eee28b88d71082210c89387af2b52050427791351f0a4b1a0afc9cf2592133ca01411b939e050c18c811b28921eec6d087af108256a45d48453175e145c34d80fd0a8e2e9ca1e91d31759046e18c837b139e2e540af80991752114c5d7811b0a2e0c1c5d988d710861ebc34d80fd287a2e9c7e3845517613f1e07e88d72bce211208dc37b0632273c0af80991752114c5d78bad0236050c8e9415f972a498c5db81431f8e2eb428e815f0f5a1f6c893944d175e14a422e84472d0a11645d88bab17662e245d3544d8286147408d815e9f8f43e41838baf1f8e2ecaa24c143204a49ac9738bb6a88f14b493b953b220950e629684889f573a1c11c8dc09f1b3e346ff82391f5550b6a16821f045a3a5aa16cdc30442371aa0ec211041e1574b6053fdaa7645627e3c5171f8d42b610d82211eb13e2e10d82311c0137ce9fe8f3a9bcb17f434290ac93173e2c6f2823f131537966f282271be53e161a48b949e673e147994e79a6ea088473c4b9f83b606844e08b7314ee050c5cf53fd9f1e089470853f99faa4e7e11f8e109f8f4e7c0af4f859f8e089c7c253f39bde3cec10f8f2c9f4300e40884f4f82164ca25cecb9d1e9e086c7d04b9d84422e729b6c59f26d94ef616282c30ada50e2279c4f309fa1d229bace8b1d0e08cc73851a3820e13348d1501387ca404a9b0c293207e08cc1188e2ea68f05fcb0d93f286fb3c3c1be8fd48227044c91d52f181124a0a962c6f925892c5e58b8349165d4b3e37692c581121d9a94fc5070ec210d294cc52b09a645628efc2dd23bd4a1e1a492c0a4eb0224ab4525989c24fe292ac18721e548fe89d910aa1ff148ca288325229d3e2e6f18f371f160894706406582b2057409a8023028e051403290fea36f146c38d86dd0d6246dc9ca51c397660c74503488f911e1c228cbd6a32d4142d685a8bfb068e2ac28b8c89106cd442e26c86ed24b143ae3508d48a163148c94f503da992461c85549c5a77e45cc4e24ecd86f63bc273ac675294539862c2802f072d37362c081df202924fe2ad94ae92471b043534917ac321c5a485c4d3096d23c62ca81fb0bdd1e6e2cd825f0f3520e6a2181148e6b513478147299fd23e7c1418f708da3133ca21469f9f82199e72b863184f23dc22edc00725e1137ea919474890712ec885417f80124b3a07bd447268d02260bf808909be30ec38c9255174a120c61e80f72386176a241c4df011205fc61d84830bb7117461c4483811205fc5d29255020e02240bf84df187624d4393893121d613dc07b9255174a0eec61b84d30dda40f438b86a922720cac2418c330bb61ce4a1645db8c1e1874add8696890702240bf84df08aa30ea1ddc6bb021a21ea0bfc3bb09be03dc92a817f090631cca7f8c7b060e50ac603448389be0eec0bf925501ee13dc8838abb2b0a5a1463d43bb890613dcb4284830dda0eec0bf925501ee1c9c27b8945128e0c1c60292c515720d4c73a913922e231a42e2c4d32079120e1dd80f724aa05fca249585122e117455c894506a61c9c39487210a1613dc0c2869f056e3734a079177096a0e040039167288658b419b94cf0c621b421ddc17f01ee495424183bb098e53fc6b88abd030a503a1ddc48302fe03dc92a94ff098e0eec29187270e4213dc858951f0b8a0c1460493bd2125171626394ff0a1635c455e93610625120e1dd80f724aa05fc195872709ee1bb4269903d020e) (ReplayFast.packedGroup 6 0x3cea108c16f056e1a4410880df01b65afc27f86f50bb33c842ec867d043a08dc794467d9e6e08ac78e45d99e424f8411e94d489ff0844348844900d611549c5849d0bb214b43a78d250f710846348874b089201ac22d816f001a0adc03f82110e2213fc0ff831289ff1d2c9c584ff093a19f458485b3280513fe3a58711271614b427f874e84230adc348816f00fe1d2c224806b271600341b091090a5a1b243a7821109ff23d43dc85d9062508460cb8b15035d05be108816f056e1bec27f80df0e0d13fe383837b271605bc1b084ff221208443a590c7056e379c22d893914c2159433e470782de0adc53884ff8a5a05bc38384fe9833020c10a8be3a0ae1d3a578d50f157123de5b9832714051c1e0b790690a5a115447b873f08b61c1a47bc52d02de23da538c49d1dbd08460b78629042129863a5859f033615dc2ec89bfa75e06c249cc56d275e4f5a383c707041d23de8c282108eff046c4df4707801202340bf8f8325351bee8b486968cfb127438885f082df0adc19786351af61d2ca4b816f030a183433e849d08ce14b42868725284a58b41258e5b01d519f600682b706260cbc185867c82df066c362816f001a4f54a6146c5865e18d43a5800d218e44ec6b3916682df0cbc00682b702de1274189867d8c6a1d2c38886970c1219bca128671801253ea0b7c32f0c6a1d2c354800d056e14b4b4186c92832124438c86fb0b82115434b845b08921924337800902fe4a6c25c867d0d8a19c4604816f267630020b7caab185a30949d9816e8cfb1c1c5018ab90cfa31e2383c8f7255a264ca2f8a0a8df71dfc38386fb11ef131c50395c715791c1e63a84cd14061c1c55c477f8efe2aac4f88c2b099a571a3bfc4c70efe486c604477f93ee571c5574707824a4d646b787bd020e20d43838bea8df71c1c441877f1b42282c9fd8ac08d8b27ac552920b183919c64f48c1924162a8a27fc8552c3e1d3a1f4c52d0e461b143a642f985f23d8410d8f6485f308bc1118f5e801b19c431a885500190b360bf8017001214b4a21943909a24d72006c6710c6618d4166852d0df600341bd82b705f21d34391830f27ba2d548bd951f288a0b24a1c84d100164d72187d161061d0be633886290c5e18cc31a8305001a0dd4166852d08ce1bec0c2837b24c60adc39e88f709fe1b1423388f516aa0fa417782f92c9211e47c485770b76357c68d8d5087d30fa458448f7859a1b14338873d0c5218bc31a8305001a0dd429684670df606141bd9263056e23dc3148633056e13fe27f93dd1a6a143480e844907e519c6182800d06ea0b3429686fb030a0dec93182b70e961d3c36686c50e4a508c8a8826511ee19c247ac19d292a23d247bcb0916f652346d8467196121a5ca4483e996f636c2166c6fb001a0dec15b8361059a442406f93e2859b0c1c006818b2792348437d818506f6498c15b811508aa0fa457882cd11ee19c44c748f7830a23dc08a9263030a0dd41828939069a298408482951d3124e60c2818b12720a547e548f7952659845f142cd8d520b341ba830505de336c47b8a710d6a26e414a834d02163a42578c6a9022a2bc4166837505de336c52e86b51499336e1938ea095e32a744f18be717a6253404c919a87d34f249318a2f19b60fa45788d3b064e0d3443a4af194e246cc338c34d0ce129c6b308a4887d3045469583e90b922a4a1f4ca7107d22bc2538c327021a3af473b8305034229c266dccdb153a2c1457389a715ea0c9c04c8ec299b7336c4f18a5d1472488c5264cdb828634ec1939053064e340c66d8099234534ee69d91b517cd34eea898845106a4dac2e48be29a57263c47bc9a3134e43844ce44ff843213e428284ff0a1635ec81a93dd010223dc0a84d218df600341bd82b706c2348431a885522a24422692c019297d3486006818b24c606144c5837b0e961aa46348a0315722e7e23b90f527f52e769ed8b9d1c3a087c7ce4b9d846a08746ff4b158bb21ee237dc00d01be0adc00686fb0c6a0dec3a58269060a53ec004845b162a19bc34b4b1586f618d413483072996085a37dc00d06f61bea589c21f043a387a03fcded00fe2c4c10f8e1a962701fc7cc82351bf901fe11b8239044237da006c00d06de01fa588c01711ef002c05848ed9cf239ca045c743106101fe03f800d01160adc18288ed0c6a1d2c72d94fb015603aa045c08b056e0c14183800d05e60bb403f834f0672498c10c8edf11da4df415b82191dbe4f7422e863311ee458473348f784323b7c49c82951c9659c4769407f801a01fc10c88ed26e20d3c19c926306de0bb4183830511ed24e658a8b1114c2536458948f7856e11749ee80c526fa18cc9ee821922c2399c5d788f72ac6298247bcbb329b22eda338c98f13c653644ef42e9822a056c5ce40c39232460c0d7869705d2156c2ae867080ff00341a782b7011623dc31a832f0e960c1403f94fb000e112406148f781160034476c36f0df70c1471b408b801a0adc37d830501151bee15b8635065e525c6bd874b04ca0c1ca128ef30c1a1c94257c4672cfd022e58482f32805003615b8381065e0c1476f808b001a1a5c8c184af0196033c0af86f5aac62c22257c2b7060a0e04197808b001a1a5c8c19263289e4e9437d400d856e0e0419783051dbe498c3a387430e8218cc48c800d289e1bec08d86f52926)))) (q (q (ReplayFast.packedGroup 6 0x1d44193863b16e12cee9318c7125722ada59cc34d11312c6628b8d3893e702a491548f993e62102448c33f098e0d9c4489116823f0c74083938d06da23e40ac815d023e048c01181472cf52c5e24088411b42409490592e718e12c56a8a854c962713849714b1198062804a158bac94e32aa49cd8a9291eb23d449cc353259d24de63788f7940231b4a7f8bac91eb4b3c19c8c6f14022adc7748bac801b31ac0068c36915722ac8ab854c91db0d347ed489189c24ce2409c29f282d1fdea2583e08faf0c74abc470f91220c7488847078fea505a37ac6f50e0e3d1c1208dea8e0f08f411f8e188deb389c7a9823b1fdd169e13686f504c5121e2d3848704da1bd62cb950a890f190c24346c59a4e379a180c4c921190bfe17f830126ad1aae1da834d016e4aaa272d19d09ca4c0a1fdc64f0e36147c30a83e52aba204c44a83fa8cfb132c03691f28c5319443298cf88baf194c95345bfa6be32322dac49f1749169e9ee8263161113ce020963689472e2c5ad44a1863e563a24fd59717691006083936e86bf36b47a681df1fe50a9e70f8ff7045a3e7a0b7d0e70e95030e517912a8117131c47c4073856e01cc197816f0c6a09a406f800d856e01cc197816f27a218d40cb82690156029c6bd800d07021b1406590c7248a0d7a039c00d00e60dec22e80c301162d541538ec91dea47048aa82c79e260b7c73742a786f63b24169813196e62d948c089c0811701cc061816f056e1aac098807301160a9c3198747061e1272153c00d00e6022c153811b018605bc15b8f2b1e3e0b5416b821111d9022e03980c306f605bc15b808a826301cc061816f001a0adc098874302be0dbc18986a3126e1c4434b80db29520b1a098c0c302de003415b8131022a14b48c28211022a056c0af90c7062618bc319945d0dd6011c92d935c8263030c098816f056e1aac0394157a94e52740754131856e100422a815700e6046c061837b02de0034a6282a71a4a2c441b783130d4604c431786290e8e1d0437587170892127c250901d01623dcc01b81511daa1fdc58b8f1704de3b9a200c0730236030c0b7800d056e1004a6282a70626177c2eb84a30f72115469244a38bae1c3ca6291e71a4a376c098cf2b02623c7a153c2a705891006348815e82af01cc06182b702de0dec0ab8978858f1fdc58b415780e6055c3a087470c5218cc85c862f02de351c061837b001a0adca628d2516220b0c1b783130d461bac6ed85d71ed61124250901d01623dcc01b81511daa1fdc58b8ed882af030c0b7800d056e057c0ab8f1f058a4704153c2c30e46005c00591e70161055e03980c302de0adc0af811b001a055c108937505a63c741b783130d463c8c3888f2701b635f40f08b16842311548b0415782be53142798f2b05aa0b5c7388313007e0454b0d916102b658042698f6b2d26433c3dc40c380e60dec15b8157231e0dbc35180c2841b38b416b8e1282af055c039927706f605bc339849d08aa08447878de11dc6083478342118a5a18a4a7e90b9074d055e039927720fa4db422a91610e0d01ce0398157008205e6a7e93d70e95055e153815700e60adc06f8eba82af01cc06d84a302de01cc153815704f238fc0638eb882af084415b816f00e6055c0bc8e0b09460a9c6be81e108aa176431782c70c1e024c00682b708ba116c224868701be0e0419c840089470844039815702f20a9c10e80df1d7d0b1e1e19305058e08747a283c701b63602163cf25078e036c6be42a7842205bc039815702f20a9c10d822f01be3b5a153c211056e05bc006807302ae05e470585810bb218bc307809308aa19cc16380db054e009c22e845b08921a1c06f930507020ce425183c705f21002251cfb704463e1a200cb3d16762ce458c83e50a26049420088130fc20bacb1086db241e2cfa1f9c007002202c217cc04f0b4e50ca163c2b703a6077c17c949d054f36641118d9082f30adc5848179054e3f440ef80db1b450a9e0ee81db01b636d20bcc2b71eaa3cec0f080db1b09055e006849d07d20254039845522c2592458882c680e708440b7800d056e055c9ee82a709460fa437a90170b7e025447a817f22f61b3423c8f8900e61cf4a1f85b50d2e03c42dc8133a742082a039c15702de0adc9ee82a7001a084425183e9202e16fc04a8d5522f611e47c4817f11ea14b423384550e9e18a422491eb07e64d1c2868007001601cc10585bb026606140bc83808b6b1cf4a1f86970b6e16d470345bf801a08440ab816f056e4f7425186f506250a9e0ab816f056e4f74006821109460fa42df82a689470d84884849d094516fe0b782b702ae4f7410883612422442418584a396123b2478581dd1de10a9e16296490921055e108816f001a0adc1b081971272167c0da800f094601fc34b8157030a44242968b6f249e1d3ca1f835f0b722dec33e8fca82af0adc251816f00fe1cac038800d12724f6493b86a91c6e07341b086730616127404a846f1382055c77882a70fae1ff42df88f716ee4ab45b245bf9c3e213c7fb44a39272167c0da800f1c6e065c1088629093a079434383e9288e15dc25184a50b7d24e693b874b2a4224e2530c6fb1f82569470849399c6e1c1ea1c849c8df72c4c7cf82351c011bd647a8b6e8cfb19f47ba82711ec519f613782771f4513fea7c84ff2a9a3f0227fd3ab043a) (ReplayFast.packedGroup 6 0x54cc134413187ce1174967813106aa31720b7c31d151104c61f3808926461984035865f0cba0424363831906420c744928131120e05ba363c08907ce4c8c6c88c5f0d521b1c360921f1e71317e260808926461984324851d2216570462f912b26fe210c0928d8c98bf04246238c5f2d12314a6c8c10906c211bc08a94b482df18d40b74d8da0920b045ff4d81a21e51522b6c1b91cfd159e2b3856c9aab458c9914d51864a31f24e2c36106663c04492c361063a16d2282c50502f524869df91730fde47ba35fc355259d1ab61a08dba87cf1afc1f381870d59214e69785ee8d5b11bca00464d98ca3134b448c588adb15b433546118c76478a1f3c3e70d7d10c619d83251aa2575453e43e79aaa130408489c50902211442691730fea4efc60383e71816499419c914087cf172428e84811086412423a8589021213044229173277e1ebc4908925221a21043ed83250d5a0f9c8e981590e6e497c2768147005e18543088bff013e1e4c21e844f10a630045fe864d086127166398109098227146024d7da14610826afc5cf0d0135561aa92651aaa31cc6bd8c7c9aab0d549328d55090221343fa8d5f1af7120442187af06aa04bc19291d30282416c9854d5f86122cb43eb8bb49aab13041aa926518ee25cc5d74af9816602fca728c5e8d7f1afc57c8c5d08a6499419c90c315652be635f8af89aa30a7c8f74af9ac162be42298ab29a77194c2184af9ac16130457c8481109a1fd469c836d053e2bfc4b98a969a730c741928a9a95f32be44b98a949a370c741928bec99df02dca764c71853e1a0235fc6bf24ca0ce41fa86ed08de04248618c5d21e6135c22c80e9248e045474c8ead053e0e4456d4c5d82120d84237818d255d31168dd93be94fb0a7c30a8a7c964b4c0439b488f8d52537235fd60b157e2aec192829f0c2a486419281090a3a47f4a708736858314745fe839108e9047e636811f001a0b040c6813b156d0b0622e80c2823f31b4061811f0d7e1174160924d18060cec63491ed17590b060618b1118d20194435912f108221343ed87f506da09f413f942905811afe22e8c6910d6210463891270dba361c160c44918b903fe240884522e620d442091270fc21b742668349024a4ab4849933324264b1c173907f0d3215f407f871f0581109629181070849171e96a9399238d06ee05d8060818731ac0618c6c820b4cac62840c3820a047c061872b0dbe13340928f57053e0cec3f587ef2a82417c3f0883522e60b9ca6b9451226e1a642e386be820b31b408f80c3020a300c92681ba820b047c08280c31806435c14f8c710e4246c422c9551067219241b587eb0fe236848f493fb2a7e2b5a082c10518d51e1614f96bc8377435c6384105823e31a4240884d0fea0a7cb5e8bac818731b46358c6f023e030c19284cd1806049436f8f57053e0cec3f587ef20be223c3f091730b9a172c17582e724264b0c0dd810500de1e143d591368f0714d436f85cb23220ed4441934b0fb6515a08fc00d186d030e6378c6d0f06003461b8c6b00ca150c9e483f50186210c192910d0c2a471c29e8719001a31c4827811e8f0731b40068783186e2c9486b8d00964b00343c18c37064a473a408c121053e566a1dfc3bf25da4dca3c1c00d102230dc6358c6f18d231c430a8783025e0d540c3844703023174059829f29c92046628845318d11e0e59295ab156d19f633e806d0f06204247bc4c52a2a169247ac29d1fa100360068a008fef36841a693fa801b23dc47a852906c233bc883818921e64e9c6388c6d188a1b74223800d0fee3172677c8f500e623d455b812111ee346c6288cef088e3172677cc6b0a52062cb428459247631b462284b90b963c2c7ff8c710dba423247ac8f508ba23da47ac8f711ea346c69d8c6f18a234e438d818907b213e489a844708b233bc62e8155188933be6038cef1ae6332269dcc6f11ee23d469c8c6d20c22eb269cd10718e123d66378d3b1a722c9455b8c0322de23d26a6c6ed0bff516c2ff4d3b860e34e247ac8f518e134e647b845d11ee062c22c849d0be63c2c636963f18d52c960a18ab6962f4b0413f92d491ef280463488f7090221148b98bad21260c1c60148f791ee346c6288c690a2628046368c6f162e31c436e8b2500e631aa592cf3f16492c5eb289263156e2c5c6014d2b84fa0a4433f48f791ee31a2690c1432721346e2298d0387ea33e60328c6899b7349c70f43779f820ddc7f44c2da0ce3fea59fcb3f261530ae297832f0c76201a612c08926451b6605b86d8964b12745924be5892e2e2e13e842896f7089c7ea4b71893213ac2144b5b980e564c5f0470f86821c3a588c31d064a2f924a0cf15127b085427f48f9886a01aa3a8c8f910d5019650080651759047e61b8b1110d501963a88c3700ca31b4435884d0fea210c3d78941127a131c28b811e962321046d0957b156d01962638751186e2c445ad8c6f28aa21343fa884522e6210c88687af064a250449e8517175a041c81883e702b2505c39b8309047201945924b5b975a30dc18e912f0672499449bc34318e11d465888751126d2cfe285904e967b196cb154b3b9086544a49bc307126d1d465888c510902210c3d78841224e498c59d8c710a2e2eb4083830718da2324354875106320dec0ae814122691d46297923318d61944969871923fa)) (q (ReplayFast.packedGroup 6 0x49941aa8c51180631a43258c6a81f71bb4098854106c204d435f90c701120ccc49292cf138a4c8c2248d5b02ea05dc0b8865f1cae0aec26995f501f61b0c3658f712272066c1f1c2851f3d0aee1998d5b0a621434303808f00223e7c0e581bd850a3dc209ac1310dda0f8c2698089026a0d54b0a8649037a0aec2a08467025e12dc1d9848110821f6c8c983eb18fa120442187af025e2ec46308873017e4c821f5c481109a1fd4492915a8577315462c8481109a1fd440941bd98a604bc6398c770c2a2ebc14f941715f21fb40c187af028221ca09ac13107c6134c492912d07de04d424084c70576210c1f587af0fd244340de4135826a31dc60283ed175d06f644781bc87df314c5ff8481108a45cc8498ba887d7192c60542bb890221148b98c0721265b245f941bd864a0faa09acd1b180e2fa4682897f12fa049419d8107237a31143f587ed0fde12343f087af221a42c48b982e723ee21cc0ac91fd0d721abc09a82bb009e06f40a380972aaa1cda1f6c10708610fae30a853d2b0e47f41c790ca87c704c402a8b1118a244b437683e307d60d542408843108e44348f48c6f18d6185414f8737262e19fa1f5cb112d8e300a1f1c05518d104c629381308783056c044904f0dda45543b284d308ce150438b944322be0c340a696788263115402a813106c2340c90880fd032231e424084c7108a21348b987f508ea31fc6ff8e3e83231b2429787211bd504c602a83f507c604c42c48c790902210c1e086a908ee06448588c848783134c378854108ce04bc25b852b073a510c38b80130b6210f41e043e387ea16ac044892507da145c24088430f5e0f8c0a0815d020e5b1c8278b9487c7022429584d308ce15041f5850d07c6413c240884522e6210c42087db098e24941f786a90812041cb638b9488134efc8588c0a87df131c295915d073a03f49df8bfd180234ec60343ed87ea16ac044852b09a60fb40a7814d2886413c49283610666134c1f784071d510fbe2848361066614ac07e961b08fe3014a1b844f123a180420e8293171a18b49e343ed8112413c1f683ef080f041c5d743ef924a0d84a5a43ed8a820fd42d5852b08ce4c7c044850d07da0fbc30683610666433c26986ed01fa056c60284070d8615dc2278601052655245c680af04c606ac95284b70b6e4c8a203c52b08ce14343069299073a101c2048601052609a45c646019a3624842658c468b57015467c458998f215d62638481108a45cc283c47508ef041c5db4475a77e30321ddc6010c7d04c60328cfe80ab04c41a1857500aa2eca18acded180d0b8627c917c826304c402a8c8285832a241dd8abe83230c9464240558c9a117432681310dca14742378361021201541709101204e1aa442188450f5e41248b98475261a0e3c0c882c1061211dc18a86350e96045418c8eb102b20fe41a18575175111de084902710861ebc42687f50642056404c91e116410b065ff845b05810646297863323ce1d2c283831903210b8602a82e1021211dc354887a88ef1bc4184925b021214745978c4f072b01b409a9173108a151a170d383181901560848c7900aa253422a85890d5211dc41787f50fbe1d4c5d7834305c204d41b181db0729162602a86f124b60c246298c4725c22c9a1cac309164d01564a680550c660e5202ac94d180a01546294395980a14bc084921f024a4c343548d910f46479c1c787af0a0e0646454841c80ab130408485370a3a118490f8125261a1b9c19f8e071b221e843d1875310660e142c483950fc2449c3d782e72c4206440ae91fd0d3201542d58147028a1d7c00292890caa1df2372c46f022a0d8419989250d7b0424754464d8c9a1af4879813108de111c06980e90cda04540848e991c6a0a0475946bd82621af463f8343176215d618e8109243a0d9c24d85748dc30d0c8a046bd8262399c326872b0a3a04242608e71204e21044219127209211d41c283430ca237b4b0b875b063a1b94370871f120a1af2738c109129a37b2733cdff18f2596c8134e3faaf238de1848b2e9bff0c745db494d863a2eba383c71b0f5a1edc71b45bb896e16ecac646ad821a2532326c1090e0e1ab46ff8c7d088e194422984590c9937fe38d95291bfe2ec2356c131190a04c463f870702620c943568ac1088e061c336969f18cd1c1e3838e3f18fa24940848dec9c7f0c9438d8dff18e6409c421910d238e409c42190490f5e2104893851d021211d40ac83f918aa0d0ca32843d18c138de893889f27de1d6a383c13118fe3214098829f18f2409c383884c82d30d14247848d02d240dcb0b4ded853e0d0c6f695d506d1386e2c7918a9c330c74b2c4e07824a4a2a6ffc71b064a37b26fec7b7113e5372543d16d150d37de8bc92d11159263632883430e3626326f6c651068626326f5c61106621d32677c767067233ba6f1c325190118e631c94788f530ed43d44ddb867630226ccc2831be1315e05b83b526a104c662b8131238636646dac089209d36666cc87ad1b4255ec55e4d99821214746c6c15d02862af26bdc187167d315e6bd813118121164229810909824efc3d18c57189641248484d7b9b3204c46c6924d18ea35ec6404d8d826236346044d9982622af49c08c749b2314748cc90fb08e936369c18c7498bf39a477b84711dfd317637d8fc08d8f0d7c58443e784ca) (q (ReplayFast.packedGroup 6 0x41422e8066812f1bb4044955280cf03ec082809700ce0554292846709ae14ec1b0819102ea1aa436486c305ea0cf41ec92cf0612116426f833301be034c229844701d2169c24382ff0b5e354414d8e4a867b2fd4083833c85eb050c1a2887705e90cf668883250a460d0444c42f58c362fca0c8c105012e0644364852506c20f6414f80e9066624947e042e98a42555a0c8c097020a03ec033852509ae14ec1b090ab03221b44a2280f106ba04c20aac15515750646378852508ce135c29d905108b21714967830905ea59f20aac15502ea1b2455f41758de205a629284590b8a114c81e4155864a43e4074872b06c20ccc8a140f38fd61fb43ed87af1af9019e08280970a4a03ec1b0806701e643cc364921128ba116407486d1008e0c3422980e500260eb497a90790ab6501a079c0f3180e15d40aa959317e5055681487c3115a0cf4a0a8ee917e903ce2ba80f302420554617853d1741055681487c3115a564c8bc8bf881e7050c192957701e6055435488771746308c6fe887282ab42aca6480fd071e05a2079d57701e61aa443b8ba302423754265815481e755dc2918325028642ac1ce80fd02ba03cc5d184dd183505a60a183250a4605743d987b701e6205c44f8c230c2a561a0aac44b183503ce1a287071141019e08280970a4a119c29d80fb06c2019c87986c92422517422c86d1008e149c1868453088e03a4079935d075a4bd42ad905506b64f2c55d8fc92c8a3ff2033c105012e03ec0aa8aff180e2a5c47388e908b22b6c229844715c22bac29a83b500cd055608280fb06c2055493a816882ab05d40aa8aac82d305a45834155888e1164229815482eb34e40ba8a9b020e59620bad5f9150d05a654e8aaf08b2114c56f858909961854218415595462a9c0aa8aa4812f041407d80550322025c378817508b2114c2238c51156e050c0b48be119920484083831d245105a60b482e9063a2f9c5ea8bcb02420d148a292ed26b10ba61e0834510ea2f5432782e88783050c5f38ccb0242041c914416982861c841a083c110ea05a2174c143240221d43df8bcb14f22f520b4cbcb18ae2f5204bc05501f604140c882e902ea05a41e090dd012e2262174c45318a2111c22c8aa915de2b5c574812509960ba457a86e721190ba656b84cb264a192453888192655064602a80fb16222adc0a1834103223404090959c8323204463541758a42114c6284169867a300a082c0fb091e05a408284d30a5a1b24908945d230a3dac1c4804702ea1bc42ef925b266e0ba20bac361031a0d84a4884e8820b123c0b480fb00aa2adc082847700ca145c932962907820ce4035887502e904165ef8aed0286041467f834502860c740838875279e14842658c51089a331a082d629020a33b441187c308a104164ba872b2ca64c94b14923f0bc219246768105198d05a624780fb00aa05a423a81910aed0ebe1e983ae8323064490880fd271106469088361032203f43168b01152e0c741f7462d9512120442687f50fae0c2453145778aee11d230dc31d0c0115de1b08577028606444a695390c010646908815b032115de90880fd152a0c7457b836111c606446f68afa83234844a2e804707121b2429684d308ce14fc99287212c3a064454693150c564d741669243268d11d66348ab708ea11deb47847688eb050c28b926507820ce48b843158f8248020b4c0fb091e015423a83150a4e484407e8577279605a430d8b9482d3149c90880fd0c5a050c868937702d22ec2316cbb72b26303230dc31d091915de293921101fa2b045448e19153d0c56293921101fa15dcaf0894d062a564c5d7457795562a5470c8afa8a4f51741c492110d9214b426986ed264a1c84b0e85c50e2e17f487791551246056c2bb44758a4e11d430d8aa915ea0cfc3164527a4ca0ce4293862d0286145c5ad901f10823684814870f173518b628b8a9312aa46f2293d26506722f7c67d8aed184e0c740a185268c3730a49054613a3724b3a2efc4d30d96177c38b46018242436a2dbca9d28562aba2d5c35b27963fa22c4cae7154a57e4547457586c249d229ec3452d71149e14f8e9a89bb132c6b8448f81f60d840c689c4891b1a6c86687af091e2cea23bd43517cd11d65768c272b262f7a1e5c3252161025e0838b9a80cf132c08383250a4a58149df84dd028e05143d187a70db61ba437187af20ba17140ac903d012e1aa439c861b0c260fe49448067079510c60838523064a58149df84ef16490fb608383ec8813198499143eba44a50a207dc05501f60fac0c3925508ba43e45888c6f131a31aa1f5c05501f60fac2048319063a10c4908894d090221343fa815b16de1b845d84431864a346c240884d0fea2a0c605830923c22cb2098c6f109a6119c0984409a2a60fac204921101fa0fba204cc7706861c6c20382d887df0d0c1f6cd3105b10fae6348481078221343fa83670eaa24da16cd11906ce126c24691fa857731fc3298c66826b061c87c40fb81f6061c92a89c481f703ec63c85751bfe120442687f506da0a6c71b413186060c2416c40fb8262015409a80fa82eb58a49928649121e2f5491f933b179504d6932835506c205d46018c51026a431c15d96c707830c745d642bbac524c94324926506722f7c4ba8ced237a48fc3f59687198d05d629686c9242251741c483c0826b) (ReplayFast.packedGroup 6 0x5af424c83390116056427682930eda018c04995d92a6e2ad20aac0f306c20f140c6805502aa04ec54a415589420bfc37c80f306c20f140c6832500aa1334033831d020e04ec47288e306d22bdc14f81552d7a2e4c9138a6d0fda1fbc031811d09360aac3d7883525be46447328159023e2b640bf85db01260ee4a9a436982ea4aba17fc0f306c20f140c6805500ce0bfc09d85df062e0aac77883690b4e2a022efc05505fe0d8407983c5031a04ec23b8841224e177c54e86dd1b0e112454845df80aa0bfc1b080f3078a063409d831d0a7b454c56043c5864a128492683c48a6b11dc42187af0a2e2e421e2c3c5085311dc422883500aa128429a812f08521b74a6b834308ee21048938055150214f4b398679176114d619284a1249a04bc02a83c508ee210489384290dba454c18e8d8708922eaa214cdff225e0ce423b884d0fea0db442187af10821f6c28b8bb7271a041c13f827d093205740a084ed030610a405f8c66878b1284192924d05ff03cc1e28c7901e60bfc5d74325864a14d42ef8477109a1fd4492915b18f90c9607983610a6a177c23b884d0fea0154a7f9417064a06348898368864b128409785df064a44bc19c85e100aa177c23b884d0fea505c29a8841224e2c5c14f8c7e8a6b186c2ef8477108236841b185350c5b36d4250461b8bbe0c94897833909424b1429ac5df0a6a11dc420912700aa186c36e8d870892319230dcc850a6b177c29a805529fe2eda29ac05508ee21343fa94170526211441a8843221a210489386dd0a6a1704a6b45e1a09e419459f45df81e62ebc07980fb18ed171e7fc89271cad169e1a1829f160116267da82d31e7515de0798ab88a6b171c02a432186425a3226ec8830e11109628e852118a10d6e36e835a85d3172c17440f388ba01540798459088e114c5d88bab17521e045d343c1853e2aea1b4c29f152d03ce079836909ba019c08f436980aa03cc0338369078219cc061810d23ea4b7c417849b0ea6514402a436980aa03cc033836887830f040798067084a117455d4425884a49348b3442588ba31fa1e0c05501e6019c08f810d0d6a0c7408a83610da60ccc75343698dba4b7c08f435b853e585c1a191a885d3193c340886d0fb6449c5c440f388b203cc1ad842508ba03cc174853506d2133c2928067176e438c7ff80e9078114d602a85cb174d0f0614f8fd086b7015417480f306b61b745d39191106a111c1f08baa86b703cc1b484cf030e438c5db42e9a27a03ce02a82e921ae0ba41e0845306d2133c033835b0e422a342ef8447207a1aa4621852111261c8418e810700aa1334aa891b10c920ce4ae3857706ce2b5424b80f286b7015417483c1020e169c266917306b648242e58ade85d30f0418e810708a6117429a858905d114d61e08055099a11741b484470a6a301c8d883392b8e2aea174c055099a2c0462d814305d10f0602a85e121ae061c1b484cf21c6178429280550782169a2f0c45d06d2133c0c390e30b1231fa2efc4cf0a4a0da402a806706c21c2c3f783112b8646f2212c4251511169e3f787848a6b015436f84cd18c214d4624458986860bfa2bec4cf0a4a456481e90790b26082a29ac535104115de1b38add20551286033889288971404225449f8942127a2bac57b1ce915461bc8ecc873315fc1cc453da3ae015229cc32f0efd13d60138dcc89d30fe473044df8b023b1a26ed57500a9123e0068a12890f010c3b7447790d60152033c6fd00cd11d6992865d0cbe58a403590e6889713d45c34431839a36c21e2c34318f10ede085948e86d30da487c4051a246139c36e833f0eba0dac0928537099a47546c3865904f658843f287e1217e201444192c300a2535c81583c50afa0eda212c055099a050c96c83450d524f7c9e7436988ba0da21f7ce5704f23f021e5d04f06210f063858c4e86d3061c1e0818706d203ec4088a88878335448e88aba86d32df455f4363aaf62afa1adc8352762573c3814315a4ee595217ac4cf0e1505562e688712af103ee02a86b3084a041c27783cb21fe2214972405580ce224c03380fb00aa31b207dc15508a603ea0aac35b00ce378c1b1835b00ce0554581814307de343414f83410629055603383ef02aa33844088ae282ab0fbc07d815506820bd414f852314fa0da427787ed0f5e44340ae95cf29b90d8e09a80fa86b7019c02a811f01f6114c1e080fb0896117421880fb00ce0d6c23a829f06c62a645e883bf088e2f621b1c10706c511d6033847517e10d8e03383630fd61fb46d087af27f62b8c2908d8c88eb019c67087fb15f9112e0338431249a320a218c0fb08621174033834318f6019c29c8abc886303ec26780fb0a52061c2a843ef88ba03ea1f6d2ed0db10f0603391c286b70ce41a091b116090cf632d83ea820b09cc7cf40fb820a019c8e180fb22a6320a17fc31d07d905d637c920f0cbe19743908d672bae22d2082c17505fe041407d8067249a378c1aa80892c2a19243308c81090221343fa88430f5e21043ed80671766318c9c68873093244bc1b684ed17150bfe07d805500ce047c08282ff225e254403383191bc6253c6b342ff80ce376a17ac06718f506461c5838d11f105d607d848110823684abd815580ce2af2082c0fb00ce31ec240884d0fea019c8e1915a81f7019c63a40978dda177c361809680cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4541e08661042218b41e28fc10dc23d3478a823322c200fc7fb852b219e586c1dd43c582fe04546ad8d5d04320acc36881112c3606b407a8f4d22f6068479886cb08fa2d2c30b83c48c5b04ac03381071d520f0431646d1843200fc02286d11c3d0846330812b00ce041c7548219056e1b841088f148dc305fc10c95212036084cb2b46d19e9a08fc1128ff70d7f04fc7cf46618256019c0838ea9078204546ad8d5d043201546578cb10a46418438d8cad0cc232ac30b925f1fee2274a9086430f6a3d3429590cf0c7e0eec30181411f3e08940b0466180aa041c754866102fe086415a85e71f823fcc35f8f4d09fe08cc09f8ff68d7f49dc0fe845b2c8e322a330c21916660684af58f4c87830454198c219062a133c29290f908a6117406f80e90781019e095821900ce1afc08d83308cbf14aca214067820e197c1bd92af0cbe0dec095806721f20c1c182836f020e08642a886611cde45dcaf58ec9034208c453691a31691019e0338115285e197a172c71b11f9019e095865f00ce041c10c84670d7e14b436884d324221b24a239443061603c417246d1820e31d4266964f0da22ae4a878d6e8da30dec8bb866085cb176c1b7837b0e6a19846998ec901ea54bc0d08ef51da20b9458d46bf869a04aa330ce6f0aa236540888ec9007e08c46f040678432198403383368cc3459c267834d06f648ea32fc3630255177e1378e848b2f08642acc11b066d13860d08b26878308641e0437786ee3c02218c4310c2e186464c4431996a187464b43c587763fda1e0cde727ba165c83b436384320cc21a6c219066d019e033837b21e504d69ec8f4c825704d4095834d06c62d741e283c116c10f160a1807122de2d4c02a938487830d8c0a18b5d233e01c21b1cb730cc201c21a6c05516d22e3c5b183c500e104ae218813502560f045d78363176a0cbc1a6863286c7148c59c80fd0212003485586a906c61fdc44a4431826a13841e0cbb7025604d432f83c10bbe342c09a812b0cbe156477443c1826a04ac32f810702ca34241e0898b0861197e09081432d0600348a691da8bbf0cbc03344319ade18cc266832f1a250f161e285de825704d432f8431025601545e084e1820e0d34270412b80aa1b4409586bf178a11740b48459088e2f0c5df8bb908a62ef487b8bba8d7f1c6c02a812b024211748c68bc2825704ac08a810700aa117422386be8257041c368805508ba05a409586e1196913860908143113235bc27092308dc304841a6918d09c22262095c6d10a4a135c29d81431dd221cc19c87b7113e04ac1b146d180aa2e94083845d069a04840a1805511324fec27087c3207222b436e875b0ca232ca32fc431026a01546588bc70cbe32e43688cbb08ba05a422c844708a632dc6548c91194643dc64d46d180aa2f1c0a188730f5a368432f8cb9078a32a422e8cb70f6e227c2928ee90672135c29d937319461b84399812b8d521b44a22812b02611b8630a84391935197e083812102860154a2887a10f4636843d7815d0a42326c21c9373194510c609a805502ea197c5e08c15020e10c232fc0550cbe1b8437180fd020e04245e29211177d1b8e0a180550862117422c8447180e303c2298c13182214848a2958102b91b860a1805522de2e5c330c34d1dd1197e02a8ba500aa041c2188c17099a3762319d4f71fd110c60a1843125ae1eb48fe42e785ae0b9a033c067060e18cc9084431869656e2192c055186904d62188135064a2ae42188135064a2dcc3308305065e01cc15796690cda1b8463986510cbe3ef2370c66d1a0e2d34679829d0ca63ef236cc64d1f8119861978c790cc23c02361c2731cad198619783750cc23fa2192c72b00e20cbc19285e1099e4b245444633a8ba1b248aa80471eda3cd48bd43258e5601c4197968300cd04d6190843102de04d419241698de21b240b44135826a4954319811e8d7f19b42bb8eb28c6701540ba93b7187915de328865b194112863648114886312842bb8baf094215dc63b8633094215dc55c8b7318f20c1c38d88fd001a134c23382af08620c2c2a0951b0d373f047b8827904de09ec72b8f9f0d034f047fc4431855e1c6c47e800d09a6119c2a0830b06de546c3308431164d19861a48c048cbf0a74593465585261544326c37f1e0118ce25085770c5b31dc63c906118e9186e1e08c748aef062cb4185768bc3003408a86bc8bbf5a0c00645a78ca2196c5eb4577a802003229ec71b190512860b784a1064911de26586e708ed14d602a8c3689cb45cc9cd44a182ea12843398447030e0ccc33696b08943015422e8c3a88ef193c1da84e488534e6c5fd43c5898225ca1e0c6b3020e42c444287a328410da60c4838086c7148c869432580aa2ac2190c05517490c7602a8c3c82eb0154620416f80aa30e20acc055187503ce9f28dac80cf4d54006405580ce01541b080f302ab0594b4840fb8b96311a033c15902de18b423b884d0fea0554033832114e5019e1b0815902de18b423b884d0fea21046d0805500ce4e34ae68a8101f65af408e811f0672224c37c95db06c623740ba83c082df0564214816f0a790bfe324867e82b30f142bb415582aa11dc4208da12af605641e28a8882b3055423b884d0fea210c3d788410fb6145c25082ff0df20c9439080f306c20f140c6938d286a0c7454081070a6a) (ReplayFast.packedGroup 6 0x42f20dec28120c6395a087cdad1f823d340ed802700060fd47fb823312861f2c3ca810f014a387a087c00307ea3f047fb8f4d0b0e08cc6d6802703b6250c3e687d30e2a3fe401e80cb1cae09cc2de8f9e81ef22947cf403d815e000e00180e70079015e20a810e807b000c01e803b0e1a166c7e080f7113e06c402b8ff881ef000c01e870d1f8209343da406f8362015e0f3876c807b3d347e0800301b6387c78a802d007a0f7c026c85b1fe500f67a680030e1a036c70f802d1e2a3f0401e8fed0063206402b40038fae36b47e080311c3e000c386804d078603dc7f981e108b6507c62e806e81ef1c347e08691283e21c2026cdad1f8200c470f80230e1a000c2cd90791fda01347f996470afe1e243c980f7113e201c7fc40f78432093404d807b1f3d01367e0870d01ee150c348941f08be3e7c13a8ff9211610bc0f481bc80633f0400194111f3e1c341308041257a1b0a001cdad00620f0c7e08f4d03b6009c386804d1c3e3c544108fed07ae3fcc2c084df0f121f2c3c98002809b3f047a681db004e032c72b92910f0e1e343e3883d009a3fcc2c084f528fe086444984fe809b3f047a681db090e180c7f68219034900c66d68fc11e9a009c386804d1c3e3c540188ff3116a137a018c70d009a3c5470f8dad1f823d340ed80270b1e22d40d28fed26ba461c0058030809b36b47e08f4d03b61ffc0658fed1cae013446e8ff32c8e226410c94b091bb3f04301825102091c363eb870c902b08640fb81b090234f0433347e984f2395a386c70d102a36b23d1c68b10211c363f48e1f1fee3f0411c88dd0e1a0f0c4118fed07ae3fcc0f0806f915201bc72b470d8fd2387c7fb870d0f45237670f80231fee3f0411c8f4d03b6599445ac7cb0f2a423c72b88a981a63c021e2c3c51f8122961378f7091434f142d2489f8d0e4c5244ccf4d0b0236b40268fc103b6009c7f69647252252c43c684ff107a51fc449c5bd1ff1180e2c786910c824c5430181d51ff1223e1798fe890ef19d4a3e406f8046423c3c8929080071e2c04d800300dd1ed67cf87b504f209d47b888131ff121c64248f9e90bb166c12b8d8e90b7206426f478983c221743c4947f00de4a447fc804f1cae45947b8484984de3dc413985b303d220ce83d8e56904700bc11c83f909d241bc05248219c3e3f040178f4d1e2a076c0d294b10f96000ca4545f18ef2395a02bcf4d0b1a00bc0d284df035207340e78ff31ee2163c02b85b30be20bbc388917a90331f2c3ca908f0f6920560728f009027079ca4248118b5a080442441639c3e008c7e08f4d1e2a076c2c6816301491c3601180f70a8608e42c283f9014a1e4c3cb87fd0fa650c49e18ff31ff21a2c22f842f1cae09e413e8f710e1a3fa2018cea900623d32403c1e104ea3e7c30183c70afe51fc42d885f0f8e1e2c26f96311e9a395c12690a68063068c0188c2d2c9120162bd83f91e911dfe03d80790efe3e7a3ffc59926091fee72b80c71e011fde0718f008fdb0a047fc47e981be3c023f2c28d1ff11f7e51680b713311f5e0748f008f830f147cf47b79b5a3d341af81d10b1e462c7b847b5819e395a3d6c2851cad1e9e177917a8f4741e47f641bd837a395a3c2c367298e1faa3bfd4691cad1df621790588ef30344780476fa6624a3a3b6c27b1ee103de07b8a03030e3c023afcc8714391d564fc8a0b067e279239ccf710e6f0a3c7fc46e38dc627e239ac9f90e3f0d0c505470fac8e3fca371c33b13c91b4629488068d7b1944368460b8c1658b223ec6510ca633ca07bc0f708fa264c501844513f227fc090834121b116ae13a8f9e8a6f26e492b89ba83ab0a347cf40f383ae073c0ea8ff301e63d3207bc0f70dc64a0422c89f90d7a16ac2ff81692a4a3fb429b87079332265c1c8899c8bff264c2ff8a0b140e27ec7a584ef2ab51af629484591ab63574390874f0e0e43cc07480d31f82395c35e81048e0f14a47ff8ff3140a281c2e589fa8dd3034472b46e5851a395a371c0f714061164b41800d2a4a3fb44fe839113f51b8652b864f147d1b4652d865314851b2e51c839114551afea438f708b8f09bc13982750b8d1af6301860d0cc342dc10b45ffabda27e229bc9f92bda14da07bc6611406282450289fd0c2a3fdc2ff8a0701ee273a2ffc6ed09ae17fa330c47d13f214dcaf689928c5b147c3bc45e183de3dc229bc35d1fd111f6501818b1e01108621089c91466187452c4421884201c430c8a368843185c4e1441b8c1a40621e2c2751ff10f0630b861d19c905866df8dd708e2377a09ac51d235e20bc41487b711360584277954682570f943278537102a206c4529663084100fe095821900ce08443958d5d1ab60f041e2811502fe176c0ad846f0a5a0cc4489813522c200fc1fa89f302f2586c07a8f4d1fba11f420c841b1fda1cf401a87ff1ff511f610c8ff718323cf21e2c3c10422019c0958ea902120f141988bef1d5204241e2833100aa2f040398be924222fac36e8f01030a348454a43c580aa17845df43c18422019c0958219020e3aa408a817f0a5a04d401f8179183213fc06e8f00826b086470f83c104323fdc3a5823f02690f06a908f4d044a1afa1ddc0331df508c61188ebe842308441dd80670bc25a0c5d743bb8422019c095805517820cc408a86bd177d08460338d5b1aba04ac10c81071d52)) (q (ReplayFast.packedGroup 6 0x6a470f85ad0d1a3fdc0de8f4d0b2a07ec47881ed1f3e07540eec1dd1b59075600183f5004607543c981da83db090c30489be83b701ec11680a283ab0f0c3fe84e907ae3fb20dec003006200f40378f710352387c2d6868d1fee0fd411f802d2cca1f2c3ca824501463e7c03c9059085e395a081c035020506a6088818f9f3e1de43d641118c122142037c03d0b5a00c43468d5b1aba07bca5481c700be01742f690990df2069c2dd403d80623fe4037803d1ee20a3c72b94692cd900f601e8ff3006201bc088885d04ae000c1fa81e3122a41b40b1ce1f1fda591c3bf857f28d90446037803100063d3408881631cae51a40c741638e723d34088806f0006058c0c7cf9f044a104c70f416380de2184018409d9fe6000c1fa8dad06be02742069646807b01bc01881632cda00c403781631ee23fe4a34803c82c73fe48578e5710c20752088cf4d00de000c1fa818f1fe616040888f9f02c63dc40e984131c3e09149f3908082c701bc0b18dad1ff200c40f6828d1cae0a2c44794a682c7000c1fa84f50f961e544008245286206a2088cf4d031e058c0378ff9006251a472b811112ed06a67f684191c3d04467a68ff30b02000c1fa8215027e387c0088009002e01dc01680a30f261f2480a95a3039a070c17781112c91063e0c78f9f2cda00c40ed8ff8831f00c40378ff928d2395c0de926912ed040e3fe87c9031e0e142c68c8d0ee206a423780ed0206597c75441bd80de3d340b1803128d2395c7fc8dad037a07444308f70837b2c2414785e082c701bc7fc803100060fd410c825b048e387c7cf82450f261f24146966d1cae42bc7f984f5019a36b2037cff900623fdc037821902c606f47cf82271e5e3d320dec219037a363c83a855d1ee2429c01e41bd9fee3d3411f80d91c3d058e03782191ff23fdc018800307ea08040b18f9f045a387c02090e91fe615ec1ef81bd07e307340d643dfa0da078cb354163806241d40b142019fee01bc7a682271f3e08fc10c8cda837b36b40de8fec80df3fe47fb803100060fd40378ff30aea21943fe820107be36b41f8966d03f23de4121859f0b423fec7f687d92bd63aa21f8d0751f3e0a340fa43df84023fe400183f50aea219c3ca88650ffa00c4a188fed07be3dc4147966d1cae090c9b843df8062000c1fa81e320ea41b47cf82551c3e01ec01180a284033fe400183f50aea219c3ca80311e9a08047cf828d1cae09140648e1e848b00b484a420180060fd42ba88650f923d3427a8dad10ce1e541008f7103a6599414781e91c3d08067a684f51b5a00c400183f503da43144288e1f005a028c03c81f5819a395a037c06f00623fe40fa81fb0486460a037cff71ff201bc70f824504023dc2122c031051e17c2100cf4d0062356c6ae90af03de16cc72b81c7296e01e402f805d092a1a542f685910f4d01be7fc803100de07d67cf966d03b742bc372406f8062091403781639ee20a3c0ed406f8062013685781ef1cae52dc17982911fd100f61478e56806300c401e8fc103ea058c018859b007a00ec7e082751f3e0934037403182c6000c2098f151e9a387c2068fed005e00f47e0804d02c6000c2098f151c3e10347f6802f007a3f041ef803083d3031472b41639f82058c01e81e903eb3fe440981f483d33fdc001803d03d2036c70f8fc104723fcc1fa857510ce1e5400183f5019e395c03c80a083d33f0401e81630402165400181e903eb043c7b841e987be16cc22a85ee83bb0f7c3d141639fee3f047a6823300060fd40b18e1f04da00b40fa8f7103d23fcc33d81dd09be41ac3e585f70bf21e547fc8f9f014601dc6d741f5805a3f04119803d039e20644a141e983ea00f20b1c0db0079043e06787e8807b3f046d6810f007a07a40b1409d804601e4b1887910139098613d8ff925961fa20f4c21900060fd420684131fda387c37d802903d23fe49658e5700f202743c987fd28623fcc130863083d3000c2098e1f081a3fb44038ff30eda16cc0f49627027d058e01e810f1b5a058c7e042618d0a16b42fe81e92116079e21b866a82c7000c1fa840d08263fb470f8029014a1e4c3fe94311fe6058c7b8827b1ff2079c438416383d221249ff8f9e807b043c6d68fc100060fd47fb803d1c3e008c11c80a50f2e1f4c13081631f3d098611c85f910923fcc33d931a82c70fd411c81631ff2098440843d384f24f0472b4261a782395c13e93971fd1079e34585ad0efa395c31885ad0b2a499c0f484370bdd058e38a827b0aea16142c18f711fe63fb47fd81e9009253ea01ecff7021e3f0401e821902c6595a0edd3711cad058e001840f11263fb42c28dad00060fd40b18ff303c206f6b239431272621da0b1d4bb03d21db201ecff7021e36b47e0800307ea103c7f68585007a058c7f9867b03c2591c2a9943082c73f047fb81631ff252ec0f48f710b7a068e1378f9e82c7103c7f6858507ea1c5443287fd04f650c47b88ff30b6607a4a5d824b1f3e09cc419410f9b5a3f0400183f51ab635747a6802703b6043c2098e1f1e2a058c7f680a5071216643c987c909be51ac0d18ff30b163fec0f381bd1ff217f43e786850b5a1cf41308f9f04de3dc42e381991bca383c87383f107a6552a130cd5b2596155c33341bd84ea06f47cf41e787123f04209840304c618ec0de8ff90b5a18e435096490e22) (q (ReplayFast.packedGroup 6 0x15413a8f9f2b220a2410c81e71e9909ee182890080bf3f0472b87ed1f82395c0f480110bfa16e413e82730cd209ec7f4405983d2017c7fc805905a33f0400890630b5501667fc80591cad017e6ae8d5b002207cc02f427b9f3e0d443b7405f8b1e017c13d41e985a21a6c008946903d23e7a121c2430bfa10bc98342d19ee21a7c72b82cb80224cfc1f142bf83c6095c48c428b961a0e02144c24d2b2109eea5680150b6642ec2c785ef09b206642fe846928f61bac16842618b724214a54425b80520e62125c46b0e4e1d9c123c53f0ec20232100c7b90d4e40b20fac03b0365079e2c0820081ef04a424940f3807603da029cdc51c2e11c470e4011802203cc0f280f300a64cd4079801100a63fe40f38e5720f61594b1641e7a0ea01661408fc08023014c008805903971824a114059848e079c0088fc100a603cc7fc827f05023fa472b82cb00b212741858305012a07d40e5934522f5091e7a68ff700223f041198053000601545b4826d010619bc008800300aa3d347fb8fc104662da41368ff905021fea0f3c0111f82014c07993351ff209fc1408fe9161a395a008cf4d00220acc7fb800300aa038412d8e1e802303cc02993350c9a0042026c23f1c3d00467fc80f300a63d3400180551fee01340f386750ca23fcc59b9499296e00446c941e79fee000c02a8b352b7608fc0708e1e809b03cc7fc804d0fee0d7a029c0f31f3e079c02982b3078a095418289011cad081e02f94b683cf000c02a80f300a6079c0f1965716d209543fd826883cf014c7fb8f9f000601547a6822716d20aac13240539f3e03cc0298fc103ce351436141e780a61f047e040539f3e03cc0f38d451cae472c02941e79f3e3fe4780828d0dd106f606f817a80bf16cca4c805f037903dea378d6081e73dc40798fc103ce03da0d4c219042503de07980f71f8103ce0d482b301e507a67b8829305060dda0d4c00300aa3dc47fb81a91f8207a470f823916d2079c13441e9840e06a47e08f7104f207a2103c20703523f047b880f30416091c1258260835303cc0fb81a91c3e000c02a8ff701e63d3412dc23f2a9d06a67b880c9035109560828fc0840f000c02a82071f823fdc12a8e1f047203cc5b481ff04d909561038fc11ee209e43fd424783463f02122cfe90baa3c020d4c1a91cad081e10280f2835306a439b41f58a5a182c3a741ef8c461554313408d8a1a023433741db8e42506a087c72123b903ce3eb8f711f8203cc7f9810f03b5079e13c827b0d02395a0edcfc103ae076c0f38b0904f63fe40fa81d703dd079e7e08ff70432595c11c8e1f26d252e20edcff71f8219ec10340f38fae3dc40ed8dad27ca076c6d68ff71f82079c0798b0901b609b20edc1db1f8203cc7fb824504f63fe40c783c307ae3fb41238e1f009e519c274424783ce03cc0f7c1ef161109167fb8fc103ce03cc584826504f63fe42d6877d0fd1090e13d8ff883eb0f4c13441db83b6043c7e041db9f8207d47f981d71fee15ec3398dad040e116c22a90791fda591c0ed42079b5a3fdc2bd8fc1000601547a682330403009c3ea41f59f8209ec3458ff883df092c0d141e7843208e41198e1f29763d320eec03b29f5076e01482f8809f013cb1740f581ea3e820eac4f725f106f602e85ec831f165443e4163838a070c2ad800703610446b0f87648207119c48540a58e464e2c30240a3937606e44fa40a1888e214a04ed59f142d01f6008800900e901e6047866080970d2c55d40498a825a5a01ed2a5030500d62d7884a80630104024841c8003028400080a4805b12ac28187648007012c001840d00060fd4018804b005a095c42e94811fe6058c0fb8914805b00f4018804b00060fd47a6802d039a01e46d694871ee2074c7f9908b07860f6c7f6807d006a16341cb8f9f10061e5c06c8e1f044a091203cc5fd0d12018c1af87b70b5a079a016cf4d009600f4018800307ea01e46d6807d1f3e040c70f802d044a09143c987c9202a06942c08fed1fe6081c1ed908a80fb012c99f803080f300c403180791ee2063c025803d0062000c6ad8d5d0336091ca348215027e41a472b8e1f0036023404e858f0b5a4bac3e7407980c600c4025803d0b724aa434480030826459421b8e1f1cae386c04e40778c4241c40ed406f9f3e014e1448fe8809700c402580e71b59012e0258f71006200f403780531cae0a147cf824322d1014e06a80308097000c018803d1fee014c7f9804b1c3e01bc0f18d4520ea395c7cf807d100a01e2037c0531fe600f40188f4d00de0d7c0e986be80df000c018803d1fee014c7f9804b1c3e00b411f83f52cca1f2c3ca824501463e7c03b866e809701bc7a6804104aa0fc40888f9f009636b4081d4871ee20a140f4404b80de3d3412a83f50206018c2dc81e3038e41b40258fed2c8e50c401482be80df04447cf822700de36b4a43810383523dc2037c3f509ea1f2c4009431081e3fb2029cff7007a00c40378f710352387c0de805303ba00c401e81cd0b2a07b47cf85ad0d1a23c41e1800307ea008c0ed87930ffa13a403cc8591fd9014e0de803100de3dc47a681d11b5a014c7cf828503e9014e0378f71037a3d340e88dad000600c401e81a91c3e00b47fb823f039a16b434683f520b21df472b843700a601e42f780a30b261e4c0818fec837b00c401e806f1ee2) (ReplayFast.packedGroup 6 0xc4408491b10672100c35a805506be43c2201c0551b762a2a1f8cd7b06210f2e02a82cb159d0eae04483ca87270dbc351433584320cd21adce351c9e0b4c7204345868a0bae03382eb2d06100a1a2c0670112114c1998459068a4c8c324844706b6283c4e88493141a2844b44848f02d305a4293435b88a60ccc2948459068a4954033808926461924223845d21e603a41c9852707560d6c4cc839913362c3c1e243ab93aa274c4eb89d90a32132c1c8932b036e206c307904925fa1d221c9c6ed09ae05a408a9247140a273c1c9835b940227f41ad89fa87271c1c1e2829f02163a4a1a2c9f900ce1174199845306320c4422c8d7b23620ce44e78393140a281c294845906ce1fbc1a284cf0e1627ea1c9c999134626841cc8781088e266a1a2d34914010bae1b792ce83d338442438fd4836f0e4428c83aa83470a6c4d540c9824a1b7c1c940678a860c640338a0b07e2114c06481a3036e0d1422e82eb08d643e4006831908ae11cc22381e913ba5a2c4eb447388ae114c06481a3036e0d1422e82eb08d643e400690f314b2111c520864f2d12042c4f0446ba1e6287c4cc8a370e36111c3558a2c88af27ec1a2c3f101920bac21f90f308d60c64504871b068a091444a8a7f13fd0d1622b8a0485d70dec0d141b787e2282c17581a30192135c964818907b213e42238459226a43e400685430632019c23981b7145227d46b98a4085d703240d1818921f2003426b92c908a6150c18c8c5900ce06da12ac651201d06de17289ce83470fc40648453066614a492a90f308b2117422380e901ca068c50e8a39134e28ac52d8a430242132c4f184ab06b619f409c8a4d137a1e843648169207a15f43f089f72bbe17140db86db05d5068e4fc80c90666111c92a845d08b2114c18c81a3068644541a18345097e4b5ca638255180d0d164cc92d713d5068e26b845d08a61bc40b49247022a114c18c84e9068a068c4e74345948e28ec327834489d3263c1e2870702163ab225fc9a10732266c984899083cf12f40f344ab81fa4844ae4449381fa484420041e98a3e07a21adc4cb06b5121e1fc8fce88e71c6c50443b79b72369c16a8d848193150c18c803f01910c0602a8c3281930c6422980c906010eae1da898686030c0452e435b8a32042c1c8916b2d310c0622c830121f2117422381870dc2268c1a2968314310d161a287848603289c4ef8a351492045408583911d5a4d0c98e83a907563ad473e855f00160b541648e9e83d30e4425e86bb111611ca064c1e908a603241bd853921f2003435a8529274e11742238301147228ac4158a5a86031b749dd8a33076e28b2064c1e92d0603240f4845306321b4c180849314bd0c0622c800d0dba12fc18040c983d2114c0c490f9001a11640648a3914be28ac3ee845d14b503260f4845306321b7422c818921f2003418080c909550c062438a3683d73f5c718821f1f5d07a618c835b08b2111c0f581e9143907ae22e84530dba07ac5078995141a285c5088121060107ae18c81ea89bf1d0c7ea4493aa56124a1adc4530632061c87c845908ba0d6c62d89e3149a28ac8258a5a86b727e436e81f306b627749dd8a46897f0d8424786b1097e03248698895113a449c41684732a8a1c1a255c4ab14161ac4869889d105a48844fd44aba36e28e224ace6f2d5a3c4a249c1152b923ad2243d3bb13c111ae2a1831900ce11a622989fc823f047c500443795a201544d2442f8ca20aea15fd3cb057d105602a8bfa88070224941916687e3150c1f7c31900cd0ede32783b687c719243c143df80aa27ea1edc75f142d07ae1ad81ea87af015450440c98a3603221e9c75b0eba1c6c3738c0a876f133436e83b70d6a49621e2cac900aa26721cccac300aa265a1afc14315610d462ae943a85b315dc8fc413780da04da15fcc411e320afa168c6530f050b2e09081430a3a04248a79198857f518c550428b8132038471542898dbe4942123c615048d09ee02a8a0684c301544c942558c9e27b2126c0551415091e2668896848b1854316424380aa1c7a103c055139d07ce02a89fc83d7015450241e980aa0d842ff41e78a32202a0d1c3450216180427782d8820b1c6c36e94e92329032628f8c5080df01544f2405f823e123a01ac5f90c41000e3eb80028023000c06a8003002207ac7b840119cae0b2c001c8a9006a3f0402c8dad0006015472b869f00223fcc0f08b350cf23fe499a8104802300d4008858f0d3e356c6ae8206806b00d4008805f22ca3fe47e0805904fe091202fc0351f8200447b8805f04160a240d1405f9ee2004401a82431f8100d67e08e570fda1a7c02f8ff31f8236b472b81cd1ab6004412a908924ce085401a842b1c3e09347a6827d09be3fa43e582f3048e1e2c94784112c62001c221935d2c8d017e1f781f31ee1016600880590d2601640f4801100be4cfc7cf806f215e0afc7a6835f01920abc70f8225161101be0088059267e3e7c72b87e500be07a400885fd266a0984037405f83d207ac02cc1e703d2016472b80d30515016602c805f1f81079e13d8ff905a2079a13dc1e704f607a20f3c0591f82395c02fc7ed0d0e004202ccfc103d236b400180591fe607840f3805f016635141458ff90cf22d1c0c28a6f04eb048426392b083cf07a402f8dad00b23fcc7e0801104f63fe433c81e10006)))) (q (q (ReplayFast.packedGroup 6 0x4ee454f882f0ea6424a1e9c00500e62afc25d9387151101a61e9800d085e01a2219d027108236840a181230906526a034c00500d21a8c19c920b1512573455e40698582050c034812382462ed2034c48300d10b0600282c0885f0f4c1dcd2cf0672003490583b888534e0400644258b9a23d21e9c00d077a0f4c21284871906410c5db442598f6410c5d843d3877a00340028abd15821b7496f8a88877b00341dc92b9204e21148b986ad200d0ee60029027108a45cc25d8a8927360ece1838a9e872b5844293433dabde582215dc021077a06ea122c5470b9e57420bac5510db105766408bb30a7a203a0a3c327176105162a094a70a0a546a0a0d5bf1cdd04ce377926082470434938887a823b40cc16440ff89fe306478a40698902210c82491ad1765001607f811d000a0154034411d864200160028353259e03fc08e96510af50476002835301fe4b3c248410386a64b3c0c291772ca2022486382b725fe4a0ca0484b5281e0c4c8b386f3017220fca21856329e21a7409940ff9b6a0016002810300aa0c84034c4c7090221142728bfa800b120442087db020603fc28b805502ea001408e810700d230f487086dd271a232461b84990d52112461a865b25ba464c618839d186501a6083851700aa1bc4034830924b62c741ca8c3080d3015435486c90ae9001608181750902210c3d78841224e145c02a811d020e24cc4978c3f29fe0e8c38d8873187a1abc35c8147028a0c2458e938d0116126c09180690eae001432b865908650476190810381fe0474240884522e6131c9cd810310861ebc42091270fb6061422482b700e630346058c0110e61c6c32d8ef109da1d6c5f28756823b03fc081844900e62edc2408841224e131c7c283d30cb62f6c8f28b988207120442187af030a1124039944f226a02cc0a0810310e63194642833d08aa3162081c307089201cc5db84811082449c5d58bb5110e2eca07fc4c701fe120442291730206047402a8bc32736301a08ec10301fe12044229173098e01542148520820703fc02a8c3b01fe015462080ff023a1204422883510861ebc4209127098e01545d281070ca2040c61e90e10dba4b4c3828c370e3247f4354852d16fd040e02a8107025e120442391e9108a48e442187af1082449c3ed84c70a821bc40ae8c35087a30cc1228c3728ba040c1dc838f076630c41e485cf06122c72122c1070902210c82480552122110c618415d8ca204bc28b854b0166425c19c8d2b0306183c27c81410a16272c0ae411d80aa30ec097805518820ccc240884320922104893854100aa2e9461f865125f653fc19592e91ff230dc61e86db085a040a07fc2bb098e1204422917301fe301c9cd8bb081ff061415d8245017e12044229173098e03fc08e8c0d2736124208ec481108a45cc4209127098e14849cd8c090dba4e34942811d26b503fe240884522e603fc15d84c7030a141c29081071cde04548aa86510d92517477a8f111e26011c18582d5213206cc7644245848a19b42178f10870f172c59542bba89e59a418380b3057631fc2408841224e1f6c5d88c7b18c21b749c6865b16e21d5a15dc48110821f6c21283870576319c99e938c870f2f743298387084e2f4c22783b51799109624088410a2e2cf46319573060a2c8a122cc07098e19b42408f11108a45cc9cd857c81ff06142128581180e09142bd80ff17e9160612285210af712044229173098e4e6c60494ff181514862408841224e15ec5ca4425830a59a489a866d0282120478888430f5e1094290857d8b4e2fd2290c48110861ebc4398c7c884b18a443986510ca62f72122c481108a45cc263824527362ec4240884522e6131c9cd8841224e15ea122c4811082449c6038c0d048a45dc19c8520848b1204421910d2092131c5ca8c0b25f61c6c1958425048a00343548bff09a6197a2bdd179176d15de02a8b1c8aeb172461b43af8b260eba1fbc055065a30fa0a9c32d2a86211441a8843221a131428b85330d62549c398870102a60fdc2ba456586a606149014557853a48b216cc67305b1155625e920c8663019c19844fb8af621da225c4fb08950f1600683c48aa710643ff44e780ce588a1f5d635268d01467ab805082630c1c098433d8a260cf217cc1d905f10e1e28983ea83a307442d440ff890221143738533024a131c420912706921d642738809070e252407f8c7a8a730a7477745218ca20f4a28fc32d1e01146e4f589e9267627b2281c5031415146602a8a008a0722444f244f592360a3c99d420f919a01544b0407da6e2083c693807d01d513be4d3805515a50b2e1b082ca86fb40fc9b0939f06f913a610c84bf10aa4d849fc903e897f37cc7c593f289572b2c02a899e868b019c0b78344890f57f481344739976015452f415982b22812235c18d1e05115e74b8fcd08e23f4a212c5151b01100e81393c51a810fc6269871686bf01541a2c06714050bae0338c38859742a4889416980663c3a033c2eb08ba0d14033845306320ccc1af925508b2111c0b482ca879701541f842cb8596109496783390dda01541e5887507e32b341e28ac721ee0e62165c055158a0b2c628435f86660d14033845d00aa114c18c835f21f2061c5d283010a4230f402a84cd020e566455843cb811201545e18bbb15162ef40a18cee86bf030c1f883cb099a) (ReplayFast.packedGroup 6 0x40e52985070205054e0918a088273106c10b41338a96280a081c123042103ee76895e51c79022e085808a80c718ac81686eb2c05017602e830b093a0c1404a968300c601cc07d81230a0e04cc08182108267048c63b8ab92b0a31d207dc0730265018e02e849d2d060254182830b0272018c07d80052ca200fc6398c75180a31e436f8125099a0d248bc88a7106a1f8c87e936a81f706e455c8c75099a571c19c86a32a1d018e07d805d093a5a0c182830b00c659445018a0713ca28144fe88f71415018e02e849d2d06280c19780fb00ba1274b418095060a0c2c50389e513fa264c36f94130a26054c8df8063000504e602e830b060a025424e968301f604e4091912d0a0e31dc6398c75180a314c3598246827301741858305012a1274099d6831406281c4f29363141103ee22a805d093a02bcb418095060a0c2c099832f0c7630ac15481ff089e069c09c941b0e9607546a1810703723abc63980fb18e906e6a1a83bc834f0174057832f0c760aa40fe8185065e02bc157863b04d203ac305941a8273017424e9683060a280c09bc1b913c904ce02e849d2d060c2c099812309f904ce02e844f093a5a0c18583051406281c4f289fb140a282436f8515070d0176157805d2d06062c006813308ba4c4422c8447026e26ac5948b21163e43dc591413780ce0e0498890f306720454183800d0272042426090c3034e07140e7806d026e0e4424c9102839f313c5d393871899071619c84d7060e019c29d9107157e07142b641a789ae0c1c033853b18b22ea40e284e48273273c4f289fb13fa042c09c415b94d2299c2fa87a914d504ce099805d2d0600344d5810908b2114c58f8b212bd2298c8838447165e35b45914145983e33a46708cbf19ae049437385cf079d04e6092813682670174b41800d0316019c157813306260454978813900e6141491d845906d20ce40d381091cda430c2fa4139ad06019c09c8c81096a2eca09cd683001a019c09c845d0ae904e600684b523922eda099c05d2d0600340c582af139e281c18992f10216282c9d48a0900e648ec50281a70849017615781cf065e05140ad82bd02720c1c0998551001a0454039830718e6301408482c1030a017427842c195e20b0209cc2bd164e0af463a81cf02b60af409c807318e6061415783132cd211f4336853882730af40ad8145039e01cc63c8c7315721b742e68121099a1c2444690bf080e04e215ec145039e00140808133057a1602099c32f02650af60a28005057a2ecca1a8abc857b073c0a2815b00e6001415e415b828a056c080800d039e1a8c19c92632ca20b06602940b1571056e0e792630a4e158a0a2c9ab1406073c03982c1028a0c1c5058a05140e056c36e85cd0e12220c446912722ae16944fe843d13fe2c4c79f4145935605144f241b993264eb45054145855e073c03981b880bb070ca53805d02f6051438982e0837328140dc829d0a410b060e792631dba38e403982af135627942ab8a04839f0b040e781230a65073e1608123039e2c9a0ebc12318ed073e97882c10246141c157831301124b3c991836f29523f0402c8f71039e075c7a693e51fe50b064d58a0314120b0418389e50b0e0f4c5054587860e27944d58089259e4c8c1ba94a92b4d0b0650489cf0626281c97882c114150f9e1f382170ce2508a2c0cb0b0afb50d45314551865e0c4c0998101164d13f6283855118ed056e26384cd14a104ce23384d30a5a1b24a2e921107d23e243a6874b2886056c023902d09fa18ec9ae80f102650af62be82bc8a9b282c5018a050dba15322bec6dd0a2e3cfc55d943517610af65db8c7f057a31e22a6c4c50b9a48d42a645758a3a2ed46408c8518fa1ad408686dd123d15b62728b9528162a22272c10709c90da603383688ac74bc41894369869e0da22a8c61b175d152e5038a091416273c2a2c6b324a514862908f6886930d2463c453d93ca14de1a48a0a8a67141c01f452190ae52a4a538f8f1fae0a34726450798ee0cac5d7450583160e02278c29d0ad91396195934d1d1e3a0438881d71d4512d60068115269d07160e294b72a36156c3778916890f36e46d984711ad5120e29b89bc88c74f1494e44338dba4132217ca5f134a4eb44fa442993ee278c9b18a5c87a722041a487e725410ee644083490fc6229c95143b386560842160c6dd21410af60838d8282a7131c09085448247048c00283b9157d048e0a98123000a2af40028a89238a4d8c56092f1153d054e0a1812302a6048c0a182c125e20af2160c2c11765048e00283b3157e050c1d98123259e0ce40449283181649ac3de87e306162cb40dc91f70a910ece1d98123259e0ce40a1917e879b49ec9e2877a82a70b040a18bb302a60f3215ed4ff057a2eda1dec005151250ac54f4123877a048c0a18c8505822eda1dec3b316320ee6090938d17690ece0028481108a45cc544909307650b068c48480857b2c645da415d88520b040064123800a2b02080c00d00d20f4c08080892506048c039843282a73684a4d412387720406034800d077a0f4c0399027108a20d44218841028612ec091815d090624144848bb726ee1b7488691270976118428b85330d62549c96a92b70e36434c38081010b4615fc27881530bf6218c3d5883b057a118a1e9c00500e62afc1e98ac11512022408686bb2506)) (q (ReplayFast.packedGroup 6 0x158409a413b80d610f44e641358a5610ea086c20f026a01542b982130ac204ec367856902ba234408685eb281a4032086c10d087e01aa09ac10d00d6111411f813b12ce0174086856f0ac218fc86088ff026908fe086823f00ce084c0ae805f0d62259402e80710316147a11fc10d00d611141be823f0ae6084c2b0813b0d9e15bc4ae863d066d0df6860810c847f0fd4107810d00d60df421f823e86fb158409d856f0c7a15cc10986cf066f017447d9010847f084c4b2895f12b61f744b1420f80d61114086418991424a7208cc21312a1043608c810d03120644461895f208624320c8c0551181062610988d100aa25920aec13b0426003c00f801b002a234c46886b10eed0466107810d821a01740388119218e057430b88ce82bb01742b785610276431c31f81358ae6084c2b0813b0d9e24448084119821a04ec469410d80ba01c409d815d130a0cb4109898307fa00342b985610d9e003c00f8119122606d48fa810d105239ec09a889b047e1cca09dc2130e5e04ec02a8189130604044b24189827601543978189066e064410788e112d221ac42088ed218e258a0c8c13b0e5e0174038810100e62604109806b0ade15a42b0843d088625bc32089cd0bd625ac30c80991c4d04ee3978189066e084c007801f0036005446a88d10eee22c4466813b00ba01c4212945f117104ee10988d1118604ec88f864901a606420c4c189118200144a3418984ea0174038806b001e15bc00f801b0ac200540c48445298210e4320816884eb09d44604371853e54fa19bc8c104ea3b2c0808529128d09d602a8934842709d402e801b218e15bc2b0838b0c822734109853284fb01741be8070842709f413a805d07162734863856f0ac21904007801b0426148c15981b1066e0dc4932438b887a01aa13ac06b087a431c035838904ea1cac1c5838d00aa233c4639639053e3f3c1c8844311890e361c4827528ba1cbc10790c707190e2e1c4827528ba1cbc10790c707160e364b188c312be001481388e1108236841c688ed12d10e3600288e124ca0ce49fd438b80d61cac8638055119e231cb1c9027108e47a413e86ed241e19246388d8900e20aac22188b30b9e231213ed0c701aa367213ac3cd0e5e083cb3a90c700d6110c13e80b301aa02fc2a688e104ea230a13ec20f00d60e341c584350c9209f4149855100aa233c46288c708c6234a2a8c96312ba256c4b3846388c6151a13ec5610ade18f42a6896312ba256c46189670c2a132c0028eed1c76238413e812112b115362b0856f0c7a015446788c711a60a7c92443cd8ac2431c2b7863d0e5e083c0358389071a0e2c0c68443017e001421a88c3119e231446388d30c920394074829f0c2a0f346cf83c71f99152e426831f23e114e611e8f3a86e30174291837109790cde2b78561066e191425e45338426148e02e8071001e15840da815e896b12d41dd452180ba0cda204c089081110ee43c843b0c7d12f62b7801b042609aa03fc07f04d309a403844a38a42595c7c7822b1fa91216517901e84a3094493e426b84d637e4038447d88fa0d04a52447d95820d0c55843758e4229d2183c12526f50506b258ec882571acc242407180e211f44e0407196e6128c4e0805516d204ac88d807101120dd486a4071938201545b4812b0946446c0c480710e56150c1d98a7316c621bc1838b52825701c44e0805516d2128c299910908c22dac1ec9311097a13e4095845d088e05042918a7b17062e0497f9135076a2e145b3871b27e1148e9fb8b6a8283270402a910916d60f0c2518b692622019c3cf92bf227e4cbc8a5830b02821b1a095c9c100aa44245b583c309464c4429984d702561bb49238f0707222db2095c9c1028601542519109262214cc23080710a461cac2a183b316c62d5c038871b08ba111c5af812b16b1128e2a689c10a9614e402a8b7922121b4c2518f128a97152c5b9454d8a961cac542454b9382001453b89c100aa2da407f8b6513821d445bb434f825e0d3c0c045398a725a0c5b4453980aa2702299c00d16d201544e34521acae087411b8fac84473d041118f5904563cb2111c223047a3eb2283c577135513f664a8055146109ee13d8c3c89e301540028c3889cb0c9c18d89f88627001401f4153843a37042388dfa826708d41148e8708e23e1a07fc13302a6017407f831308fb00145aa943514ed0c4e18980ff80e60c14183926301fe26ac182830724c603fc18385430a9a281a212c305060e498c07f8073084903fe07f8293020214b402e8dcf09e23b240ba823d08fa139442a8f0e81ff0404296805d1b9e13c400280ff0b2e3b240d0858089e301741bd837f01fd11f628b832708fa2ec2272cee302d208a4111862f1bc252e476444b58b86087446b447d976e2c2cab98bb2884b28145058d371325106e76481a1135508be20d822f047a3bb220dcebb046e3b12203c2411fa90f4e6e88dd3045e372a189c05d138104ce395805d06260c1c978872b0246150c09983cf8652273a1d3c22d1f1d0e1e36285d8870736946938e0a86930e9c1c1432fa4ee4ff2189c12313810b867648f0f047e3782160cbf717ea2f34b1d90de857b019c1f78a02855f0a746af42a98b9e3ada123d1e5154908466178b07068e482c58341cf923a50dc13641c58b9e334a0dccba1275a2a6a0d3d5152045) (q (ReplayFast.packedGroup 6 0xadc223866d021a0accb41818b00ce051487984532a4a0384073814721e617cc02e80711e123c146bb8ddd078e02645a08cbe828f35e4a9292051e0e0f1c32886531989051603e82b700ba05142298642828b114c0a3810d08b201f415b84470cda0a4c0c5806700ba01c40ad8629028a3c3430c8ce719820ba466c4147821a116403e82b7088e19b4159818b00ce0174038931101ce051c0adc32d2b69051e3148f0d0c3233045a1806d1aed051667586290c320a2a086c44708a6051422c810d00fa0adc1599683001a062c033805d00e219b40ad90f30be60af40708e291fe6402c1208651028d056e03e82b70cda114c22c810d2d06003402e84210c8609540a3ca25146628f432d81b6828b114c086807d05660adc4db865108b226bcb41800d00ba01c44d88619036e0512086c4592d060034260807d056e296c15989bd052601740388a2b00da173c2298a390d96186440683d080fb01f4505807d2d061274006818b00ba01c4086845d21e64c442108643028e0a547ea4147935226ec19482e4821b01f4b41849d001a062c033810d028e01cca7a8482828f01f4b41849d021a26e422c89af0dba26dc8c8883507c2051622389b2821b116422e807d057a062cb41849d0be60d2c775407d80ba01c403e829500ce0b9c28283392d0600340c5845d21e6114c91d84d5093a17cc223807d2186042425c805d00e204340a2814716823a54af58382828f0034084805d00e202640a38336828b33846668cf5013201b40f3410d801a118490a810d0552312a086c14506d22b8a03ec06705ce141419c9683031648ec26a8453088e43cc24e845d001a017403881092186056c1b4807d021a2c8458f9091104a1f6c2118b2285cf5a0c24e82e7165a0174038829508a60b9c1be845d00ba01c40a3830e86fb5a0c006810900ba01c4339864318b2026430c8e97082e38321a5c05d052a01c20e2c1c51a1a174466741c58b9a071219bce8f082e3812187d683001a062c0338115021239a2173c05d00e20cb40c580671e0100fe196803e859b038420e42c183aa3efa15ec1cd1afe295c2e78a26820301740804119a97a0462141c32d079d09f602e838700e109d65628055133105ce00784b7009205cc82342658a420cca032c06706320154599805500ca25c4532423f9a8e353c10f8d16845b4fb478141c39c523d541128fa8820325e4038404d809a3d346f782411eb10136080804d1fed040611e823b1c5d00ce0198f8d038611c47d54033844208b4704401b80360174a0e837b00ba01c40198100844f3ecc709821f1f2104061bd81011e1d084ea168e8a824f01742ac80708037040400d805d00e20de41bd88308037006c1bc827d0203017442a81270202017403886430236019c270837900ba049c48c864306f601c43a1874712f20c3c20b83b11cbe0032093c1270202017432187430e8e019c038837906de127418286a304260c3c5788de8824f040402e86432ca20af2080c05d0c86089c00681010f3649dc1bd87430929040602e8855024e089c080805d27ea03fc162864300e2046c20b836f0d4614f47ef422780ba190c3a3874304260b34187813f024f01740388379097d040607f812700ba01c432187430c1e0c640808005044e2a7c04c8513028656a43d987af102e210c1ff912b071e12e4882422780ba190c093807102360c6411381432b521ec48b99092844f03fc1de42138f3657c2093c9fd00ba190c3a08067024e084c60e928307dd084e07f8bfe824f27f402e864306f60174038811b0e86019c18c8c53000a2acc093839318b61b9c1a5911d091a0b9c789420f80ce451a0e1cfa51bf5067631a8070820b1454262810483373b8c76482251bc106467648ef505aa3c4a00cc01900aa22f200cc01912610576479872c803b09942ec8070803305741bc819100ba01c408d819b032e12fc7cb8d25033a006479d8f8f05aa089c26f8fd88033066c0cb927900ce065c00e8019215a086c3a0840b1a7a34fc4a288bd0a1a00140a8419d8336065c0ce8f431f26086c7da419984de3c6a0c8c52102bb0174038890702ba06440e1819b03321ca20e1c32912a505760ae819186e60174038819b032e13fa0aec073120e0174038815d064e22f20aec19b12961a8c4ab85710ad619a40ae86511f3505764a589570ae206642b586690ca23f9c1418f6e82af156c6974135801e02ec925802105da40ea08cc919035a010403f410d8386055c0b183f308261762035c05d10a9006e02e8d26801f230400d800504ea03fc0078119021a0e2403580fd28721aa409a92ad11b504d609a8275003603fc08c84c526ee50d44814135801e04341c4806b01fa50e435496b30036145c002827501fe14b476590c7042623bca1a82c080d7043400796b304ea006c07f8119098a14b476590c7026a544c0358845131225b4496813b906a558209ac01b000a09d407f918111b501ae13a801b01fe0464262805d00e201ac8cd9377013210f4494401f864e00fa00dc72f128d00563498a60801f064449a838b001e0174038856f0ac219144e68015130a23344b7861d013238ba00ac10d0712019cb2a84bc801f0464262800f003e006c00a80ff026a234c49580050a9223aa09ac0ff0232131402e8123117204ec09a88c70b4a211441a9207116d04d6086806b0ade) (ReplayFast.packedGroup 6 0x4cc00686bd0806028c7be4063830a0604031804100760dcc0754063830a03dc048817b00ba142c28484f9032e06c4159824701d6104c20781b508aa0fd42cf830b23c60d24031803f00d2281a0d8c05d05d2012c0d8834d0b360b3425141bd819606f2048c0a9029e024221dc055000a32ba21cc05d066510d619189f8886736f413c8df0885f3c04a798ef086470c8c50442f98afe0f1c17c44299c2a372416b8e3282d713b40b54133940a056409980051576056409980ff180e4eb463f421984324de2109c2190425046610c8118839f08648434071839e01c21f3c3e700e10cbe10c832e80bb01740384201840201c2088c2190221109610c94b282c708640b141db83b601c2211c219113d0c5610c8314884308644df441b8c2201c220bd41b00e105e610c817887ff086469243f384320fca1fec2192d7d0fa610c893e87c308649b643d1843250721e7c21927790f3610c8d2687830864af543bd8432460a1dcc2192abd0e7e10c948087270864993438f843245221c6c2192c3d0e2e10c93d6871354f40384387843253f21c1c21910a906e60dc8070836f06dc038437d8432534a1b7c21929790da610c91a4869708646d7433784322462194c21927b10c3e10c9160860b08642de42e9843241b2173c21920d10b9610c88688583086482b42bd8c5601c212fc25f00e1095e12b8070835706ac03841b5843206d212cc25900e1094e129807084bb0974038424f849e01c2124c24900e10ae610c902e836308640d841ad843206b2158c21905710ab6158807085570ab4038426d8432190a058c2190161099e136807084c7099c03842278c6e01c210ec26300e108361558070814f029c03840ab815601c20b0c63b00e1003e29284cf00ce4844364945d07d20584107874b008e1c94206935d001e0e7a0d7c12f2ad505860338f6d0d9a53220a9ca4700aa329a057c0af00e104ce502805d00e2007c5d8410d83ee07f424e8095060a08643238219062a0164194832702a6058450481790a5a0024086804102660b3c74382291b85058610c9521283a128a0a9c219062a016419383291412087411a821902f214b40048041008a043409982cf1b8104fe08589da826704cc701821d1be904ce11a82291f01043609f8be280a700340868133046a08dc7118e2d08e2371a025c05d2bd641b49939439000e01c40a9800900821d2c09f800d00960dfc62f816104523b6c73184711dc1012e5ce804b1196014c10f8e8908e23e520a9c05d035904ce22b82411c11012e09981531c11001e1bd8379035e019c02e807102360834039800706f2012c4d5857d164d012e1bd805d00e2046c0d08ebb0542301c1b786a31d82012c63f4213a0da246490b82c0841b0de41bd805d00e2046c0d792f101fe017403883ef083506be02e80711232485ca5e9196806702b40a34007806604041bd8019000e0dbc8bb828a820301cc00d400780320dec003836f028d00ce1bc805d00e2046c080906d123206bc0d695eb264e52f4a1c855f00160034164803308ae089c109820d05ae087c7c6410186f6040402e807127d61eea080c37b020108be02a913106ce26d43f9915728a626bca1e902113610436465805304723a947f584711fe9040e1178efb1d7e08cc77240998bb64ed201fc07d14060174038801f00fa2fb402e803f00e1018e04c810d0205003e00780628577003c15d4201801e0802052c00f014901260078048807b003c01e4295801e355204bc00f012d0a2e00789f284ab003c3754247801e4e82108c00f1acd079e00792a4838b003c8ff40bd801e02f20dcc00f2a3906de00794ce82b7003c8594147801e492a0a2c00f0f7104ae00790728247003c4444021801e0082081c07d00ba01c4081803f13b604ac081807d00ba01c400f86b30866221488693cd08aa293a081c07d020504360918005141204ac02e807101fe1bf40868490824704ac0a28147250e03fc0918990828f5984095414581fe05140dc812a828b04ac37e805d00e2043407f857b085d043636e871b021904ae095807d1a16297c00280ff042104ae095807d18f104ae09580ff0dfa10a400285b6825703fc37e842929fe482c1a38ba2813301f404c8cdf024628e204cc07d0256337451b8005013104ae095807d00ba01c4518801f179d04ae0a28147025626620a3c14501fe13340028246828b03fc9d6812313d504ae07f805d00e21b7438d810d000a27ac1dc809513610436194812a8133337451b8ae501fe4e74610407d80ce01f415982b7021a111c22c8145036e051c6618b4500da02642f98cf50ba2039c6d44099856e062c033805d00e24c4407080e719aa02646b14147836e01f415b814508b20acc0c5806700ba01c40a38cd116a201b40ad90f32622039c6888643078236aa0a3c65b028d06de0a38145088e043403e82b703160174038832d036e43cca5541b780fa0adc223814518c2056e0869683001a01f415b8145028e042422c82b30cb633445a88d0f0ba2114c3d48ce4828f051422c807d056e111c336810d2d0600340c5805d00e2051c196815b05660adc2f9805d00e20cb4b41818b00ce06dc229952501c2039c7848f051aee37741e38099197906de2f98b4f038a3c220add0f32622333c67b8ce302125a220a3c07d056e111c336806703163bf20a2c45900fa))))) (q (q (q (ReplayFast.packedGroup 6 0x9a2163d423003900a601482f883771304183412d825a06ea162c52d06e9057e0af8262857b138c446416f8e42435423a81c526461bb438b86850e96179c00382ed02dd092e379824a843b298410e428b872228ea133cde704cd09c629280671a963d74a8c90791bce01c2134cc8900aa288212fc47304be287211dc0550475097e02a83b3178d018602e831c804301840104259941a0cac647423b87662a2a118c23b07a608d4118423b87a63b9411d8eba84ab00144d642219c020884717424f9bc23c3c11c8ef0848f0d2c34b422d845a1d0c1a6422d86c60e2c00482db07c20dec8cb422783fa5aea109c4e50065080660a800513cd07e6215860683d70acc00341b99b4221043df881f0b4a122c94a410783d61aa4033831900ba041c02a805b039e12ac4d086c9098e2694b2d9454820f1aa4024806706320174100810709561cec65286c9195e3ba419c92cf07dd041e100805d03721aa4024810703f21284737420180ba07ac50b87110372043c7858f0f0cf6083477841f980920c641d181070902324c21b41eb80ba06e400c804908721b2423a847d06ba0454735849303cf015402d8992839f0124033805500b6267c89083c48373019c02e818c82e30f0c03a416f861a179c188410f821e067421c410f821e05bc12f805d066601243a18090821f073c2a0805d03ce043c1768d4902e21adcb2786a5066659341ac81612566005c2259322821f01740dc816f049e097c12c8049035e043c13881dd9e5a077474641e7839e05bc12f804902fa028a0eec2df1f6105f617886a1127635240be41cf82de097c024806700ba06347378ec905be3c4c0dcc743066506be79d8e9905be3f620b7c24f04b201740e781dd039e06bc09781150a82017419984d308ce00643a18747288a05ba0d7c1cf049e097c12c831900ba07746da8313035e012419987350e863f2c17681d4835f073c02e8259049e07746da8133053e286402e81cf04b2093c0ee8db5143a1b740338a150266150408a84670032012418c85452192286c50687430e8e089c0dc84d1035e511410041dd80ce06347718ef1031a09bc1388ed105e611aa0eacf3b1fb20b547da416f857a089c12a816f0e2d073e00c805d022a0c4418684d308721d0c0b08227057a517412a804725ea1c5a0d8c22d1dc505be2d8820082c7407c8ba830682bb104420240f981f20b0a09fc0670319049e2c48e9882370bcc186409182ba3d0c0488fe4821f40047a882df1d55043602480a3858e3b22048c2df1d3d01a602d8a1480c71cac199405b86820d7c18c84c71145012609380338642273a008c049014600142a1800d08aa00cc031852f0e420d8c9c7874d00b60ca4172903b0021015e0f381bb004100461b18337021a004427289ce80670124006845500d200cc19a838f259e14bc21e87490ece159c2cf83690da900ce006810f00d201240518005001a00cc02b91a10dc63fa2034c0490146150c00684550ec20d8c9c791dd00ae595c00181f90561016e05c8090809300340248253014600142a1845501ce076c02d80028093028c002854308aa01a4024833300b607f4001405b893e27e2024c00d009249941d5404988aa10f42b3800d00d202240d581970ec60d5420d82c5023602ec05c8021089e11b481d805b009211e408a411b801a022420d86a903b6092418c8455067202bc0518091023605c4002852f0a82113c74e8a17141a2744890848f2d2649b450c4069801a01a41aa830c80d301a422a843d02c20034390852f015e150442c841d0a02142494686f70ecd01a605180050c9211544d5813f1436285c28a829d048a01a209fc0a3000a2824051800508aa26ac50280a30a2a001432482a5048a113c4fd410d832e043208dc19701ee03ac086c24703b903be19d8c388147114c00f4033817219bc01980c701a201fa019c1970066035403f405787ee10d200fc16f1405003621e800d08aa19b2006c00d08a61154099805700aa001465880a307de007c7fc832b1781028e327843d193d015e22a813300ae10f435e40638b36073a02bc455001a015c50e843d02660a7c3368fd701d23c4202bc01f08a6003402b8a1500c6130c034c44f1419018e28a871b00c644aa02bc01f08aa01a402b813280d3114c50140639082449c39a875a80af131c91e8464803f114c00f8455001a10ec50d8a5f0266194403180af066a015c1918ff880c7114c00f8455001a10ec52f81330ca2015c7188063066a3fe41208229201e420c7d7406394be286c328829f1fae094c24f8ff880af10f4336401f88a601a400f806304a610f402b805508aa04cc14f866d0d7a3f5a034c00d06c614bc109801f02f201040fb8a6080c70584057841704d20754106885880af015c0068c3880af003400289f8805704fc522401f801a11541fa83d102c202bc21e82490e9604cc33684170e460754392844f1a86085c229879f002e11bc16484f10d7a38c47fc8fe31d660004077802b059e015a006c05d07a20034065801e807f043402e401f88aa003406a843d00ba00fc025810d00ba046c0318005003d018e099866d00c6017201fc455001a035421e805d007e0014336813300c71af40f5400d887a065c0c2805d08aa0d3c07b809100c6129c09681e70516011401d80eb115e0a4c159804b02c600fc002866d00ba) (ReplayFast.packedGroup 6 0xafc2788754843f13e4b574205866a041a0f7c1fd084906d602e832d0095026608a839d0131069e2ae81b4826f04dc69141a1842e19bc9f4406980ce01a4255403d818e029c055803c832b1314aa190ed1082211442684eb0fb620d43fa870506da2f941b3418586320c4c4fc413182620452096c05500ce0c642818a02800300040f74057825e0c0c2588057025a02e409141298252100209bcd2d05aa34a2094c05b02160f1208cc5df1d1903fe502804b13f25414813404b8096281c266812900ba014c50180ff13ca046403996510d4628144c98339053256f4b2e82bd19fa18cc4d591df012904660258a070252014c50180ff13ca1b7c1328a090a2a04641a981850aca0e0450282b31e7e26aa08cc5150096281c07f89e50dbe264c80f9363108202543f091d91355012e02e8205140603fc4f28119140a012c1328a09026e264c1a3829905060dda09bc2051406012c50480ff13ca131c49c81a71415012e08c8a05009659440ca404b80ba08145018119139e0c2c4d581a1140a0a8402580ff026e4b3c71c83731d75046602e830b043e0adc0d682cd02323c540418215048d087e02e830b1356273c0d08205140603fc0e585e50e2227ec0368d85013201cc15b809104ca0f3c27f420580e201f20d6c00704c904a6094807d1406281c2628a0b01fe27943738073141214dc8944129940a01f45018a07098a04a20d3c53d25250656505807d140603fc0d389e48253282c07f8b1513c900068388000822f54dc22f4111825220e2022c04525760fc408b406ba6c201ac1108e2f032a08dc71893651c3d01ae1498239046a087c7fb8fad009208b4808806b008a5834088406b84722f2480281b5035a1654804822703ca36dc0358f7a832b4d8414982211c5e19dc2fb82371c3e01241168bc91c6638942c183850496073410281b50abe1654a138e291c2a168c0ca86990ba620ec0fe86b50ff2096c6b2420580920114102424b809206b41e08205ac1a10a2046c7450e7e183404641cb83fe0ef20b3c0550926059a0c7c41304d9062e12a8b328117144404541579eaa3c6c0ec8d8482233f8416b8eb0809f0f1c42f878b009d014e02980e100ba014c1bf8373060e063c03381110c125aa2088c11105ca017424e805306fe0dcc18382b7088e055c210818f00ce014c1bf831480a7017408882e5093a0f04229931d05b6063c03380530222063c102855d00ce062c0e5805c8223063c033827d031e019c1b9837f060e092c13581110dee1a3c223905884b3020c058424b831e0174033837f21364df2102c0410651072e10c84b4831f114c00a415384523b8a088c05d271e0442050c0670da1023e12c831f189901c6050845d08a60814038808f05b60be2038c4d708ba114c0e58d4d040a019c29f852508b2054c2238089066209c403f932300e218241f5408f88ba072c050808f030e111c1ec84f72646159c0c74207869a0b1a0a9c0df07b1023e223808f08ba114c0a9827508b20f2a0a9d2cf0672114c05086a902a6081c5cf8c5082a711740a9420780aa4b3c19c834a811f4b3c19c81cb09ae114c22e86ed08b2491c04783d909ee4c8c1548649040e04847838349049656c45198a1f07da28b2125d50104d1081e4cd8275132e26844d2897b0789023e26b845d08a6072c6a6820500ce153c06f826700fe023c0e580a12bf6022412593228397114c05086a900321174852800f24ca495422c844703960c241ab41cba64a19249328339040e01540e5829518a20d2c1e24207840e0d3c50088270216266cb448274869f0e644138a22840b135c229845d040a353407490f2840b019c36880a108ba111c07483d909ee4c8c2b390f9031f055c36b40a18032117426b806709ce41442298d4d040a063c27b932321de1164050434ba1860efc64e42a9932a283c508812107ca02dc9774295a18609d41cc82a914c9063e0c780e907b1063e0c78c2483972b340a9d0c302a5063e033801920a2135c22e84e708a6353410281cb003a11640c741cba0a216b4033801909ae117427384531a9a08140e5834b031d072e03384d708ba139c2298d4d039508160ff82050bba178c133801d11b20a521a6c6090bfa00721a5c43f20b10d2602a87df0e0e02dc134432b865627e219bc68f18490c8e3048696864307ec158429d80aa28da0d8c691283d027614e809c80d70a64014401580d60174191832103620052194c1b500b90c8e19080730a410c8602e801b0362298402e801b04da06c418e9366807f00fc025431d8566012a0e3d25d09fd06c610a805d03620adc92e831d09fd06c60d8805d24ba0c7449e41b180ba0fa41f9837306fe0acc10a81c703610c76080834d021d0c56b54805c804312b4254846d00410c1e3b58769094a534217cc05d00ce062c03e827d04da044c22383b8859301341e682228353019c29482c8801300240d442f18d261d2a172c31500b90b6e02e8393062a1272115c22b1c5d081e10389d0859b0b3427f42cf9f82101c70842c9871a1d3a118c207174a08c415b805d00920b241e882cd8946497453042c9856e01740248941056e012406f82668463012415b809500ba04641188103042a10ba11ecf011e1e08f476442ab833a0aac5ba41b987ca0d0405b81b902da51dc24c90e485172944522921114a509a602a83610516)) (q (ReplayFast.packedGroup 6 0x544b28800c800f0994039801b0a5e001c0f580ad006a00c4205874308321d0424e91050912586c7c1403586f6005c92e8168802700d4aca801300ba0de41bd80648063005c79980311f8d004e02480350026565401c80d70281019600b8ee300ca3b2201cc0390d42352401a80d701b203140888e3d1de20c5c0f895ca80cb086c7784039806a565400980d7021900d600980350092027c01c8065011a396c2af84291a92044418b4065806a004c0838dc9009237bc16f8e330072027c3508d491c42005c700830d05de3662022c01700ed00e600b80448027005c0098039013e0c5c022c05d06f2089c25f403981ae00e484e80c501ed00e60098039062e07c400b80c5027e03ea01cc017063201741bd82271dc61e740ba4013802e0474009805d06f20c2cb5d84bf01320c3a009c11d1f7600e40328013213a176c08a809d01e2134c3768717096e0f5403a4013806a0474024809f061a1bc407a94cd1bde4f9407980130089027e00b820303fa01de25f807680cb14fc04e403b86b6012201ac065006a024c00b803b097e08940718ec88077019401d80350126005c0878263019a3974146900f290e0a147bd4077821e098a032c03b006a024c00b8fad021e12fc071819a807700d404980170c1e039c0af40358126599c01d93e50236043c0fe81b310b215e4067803501ca3bc47878f0b1e0e17e433d802f07f201da01ac0cf007607f40d9857910b253ec04996670236043c9f2803500ca07a4094823880cb015403d810f00ba0124033812b047200bc04f87930f2e1ff43e98397073611bc09690090b9e062c032412d809217e433d87d1201904ae03d810f1faa3f3c2fc802f013e09943cb872b0c4900d6b3381fd10b203947788f07019e00ec0fe81b30af2156c04996670236043c017803502530fe40728f0e806b01ec04f87970fa609bca4f80351ef5033e01d81fd0366156cb3380171f1e033c724827925b63d8a08dc387005902961378f76811b07f40fa4031802e3ccc8568b7a805b005c0358fd5074e384200bc03104ca0174016811b0e4236d400b93230621005e0188265005a046c6da80170a820924024866f02fe02940468090823700c402e802d00ce0c6418987350236007c18c8e9c823700c402e8184805b00c4132805d00ce063408d817f022a590c233852d005a0d74a418138805b0994296802c8237019c018805d031a01240f3940513f1005e018824900ba470400b8310805b14fc09c866f005903e607c900b201219dc7e84101805e213c837809a80630d8c1bc8363070600c40808264806306b424e837b079a099429687bb05ce2f24018841d01060df203ac20900e90446967809c802f0174024809d01124c8c13286090a4e085c08a801705860242083c0491c2a37bc1698dc881f359147ea86750cf63f5a052c0491aa634f41698d1c813b00640518541013a134c1b18265021e4844364852d0e92044439180a50de20c241f8812b02b50296096818501450276051806706320c4c052809d01f20c240838a4d148a22444f7410786320c4c03384c1020e29544f8833f1889041e18c83130eaa44c207cc09d022a0294186811b1d320c64051831303450276052831901460c4c08a804900ce123c50a90272242211435491730376279c07c818b02363a64045809d03c23aba07cc31901460c4c0338049142a409c422917303760c244f340a58092100418c80a306260454033810b2b92291444889ef014a26d408d804906320d0c14d94411f9628bc176800d024d029618c80a3062601240858067148a1004ae48891061227ba051c04900ce06340518115025239ba051c0a501f2019c0c68049020e484410280a2820f019c0c68ec9039a134c237804903a63c1ca2e8335021e041c2df8f0f03220fe484f8de081f3019c0c681f71de20c240f28ed104ee559a052c067031a099426980490d9214b4a2e944510b2064204ec48f014a1aec04e8a1b022a3aa407c8e7d039607fc42c84f327ca043c12989ad1d5a121c6e48eb11d3201b441140f980ce285468e8d1f0032067c04881df061217a42ee85e301f228340a29329141e05748f141df935a0c34177811b07b9029608a8eb4813b084c18c848f0d76286c3a5860f0b8206740b08a17141e029450a90272652211c50691e9013902963a5819d003201c41078447022a02941ed8eb2813b17a4341809d1359073e1958c3e83530c8412b415782ae06a41c18157a1e603a403382cc80fb0c8c03f405380a601f209bc45908a60eb2098c06b059d047625082648237046c1bc836304ca043c129811d026e484402480a31cde1aa40e78400823b0de41b18253055a099408d86f100920c642a0812f1b6a056c189873502820bb4781411b86f21bc4024806706320344071818d0a8204bc6da836304ca043c1568253030a090c1a2811d0262046c0ad822f01225ad40ab415b822a119c269945d0d921c5c02383ae826301240988fde823b04bc176811d03061b0410f41378de20064024811502fe119c269945d0d9214b40238717288a04dc3a491cd02b616c40a241d388fe11eca22819082af01240ab8d8b03be0b4c0e98eae83bf362c1698e8303be35a2134c2ad0196057a12dc00505d5095678d82df1efd092e717867b1c51091e7d6867b1f5108e6802867b200508b61378f7a8443) (q (ReplayFast.packedGroup 6 0x52087c38301d901ae0358e1080030004178407d800201f2086c0012501041e000817882070004387410180020e2207dc001058903e600083e681ef00040ed40f58002232a079c0010b8d03c600083ba81df000462f40ed80022982075c0010de901fe000807e81cb00045b740e38002084206cc00104cd035e0008b3081a70004a9240cf80023db2066c0011c15032e000821c818f00046ac40c580023942060c0011fd902f60008ef6817700046ab40b980021d3a057c0011f7902b60008ff0815700047fc40a780023952052c00104d50076000801c81470004754409f8002345204ec0011ab5026e0008fb8813300046e940958002390a048c0011d9d02360008d74810f0004729407b80023e6a03bc0011c8d01d60008f9e80e7000470f405d80023fca02cc0011ff501360008e56809708cc01a403f80023c0201bc2370a710056000801500ba00dc25183cd026100de00a8037009a00fc18e804a809b000402e801301b20162009c00100260a9a01bc04b00ba00dc04a836e8097000400a82c900b900de000801500ba012c01a8059006e5adc06c804c806f00041668fc1026208cc10c8037034e3d32025c05d064e012a00ac01500e600fc32a407380ba0e0c000805d038e298201fc04b036a075a00ac001007e017400a838300cb0004032936708260004111806480070004001406980024d9a033c001224901960008161015e09aa031c0010e221d2a030c0011281016e71282291f4d015e3718055000a03bc1004049800236b2022c0011f8100f60008f7080770004103403980023d3201ac0011fed00c6000852d095e3e0c1978d34805f16d424f81ce805b000477c402b800212d2014c0010945009e000874a8047000411e40218002088a00dc0010205005e000804c8027004c7d682411c01004e114822a801b000409840078a36001c51d8a211e9e28b2003c00702c63142003d33b02c6288a000c0070026000400d805d0092019c18c801706720034188809d0dda02243b2801104ca0e54249816706ce1fcc8ab84850055003600b80070026094c12e800101fa006c087805d00320c641718db505e60274189800d062e008c0d581ff006a008483c8673005e02e40bb8134802f001c009825304ba006c087805d00320c640888311062e0b8c6da81e5035607fc189800d028e008c01a802120f219cc069802e8027000407e801b000e01740098019004e0ab402280ab005240ec0db801702220c4418b81c100ad005e00080fd0052001c01380190092024402e8265002e0bcc1ac84750621005e00080fd0052006c0038027055a011400c903b036e02ec01d8049024e005c13982791ec500a60038027055a0114055800101fa006c00b8019009200a40d781dd005a051c17e826f04aa0122016c007004e0ab406f8044805300640be90eb127600f2013c01b000e0174014809d1b6a0444013800101fa0124186820d024e43ac0d74029804e000407e801b000e017400c8049005a0c4418b82e3041a008c09381af05da24ec01e817c804f009c0038293008a029c05780ab000203f400d805d00260064014831700720bbc0e0903b036d00a601880278002006c003805d0092027413283950926059c14f8a048003006c003805d002e000404e86ed011236d43b28265072a0454746830d041a3a641398e3512020462000c0270526006c018812f000e01740098019062e000402280ab015e029c014803905e607040a380c7024500e609780390032019c06f80cb08be03dc05e403980320aec0a681bc8053001c1498045015e02ac0e6801b0026116c01c820b039219cc1718007021e004c00b80291f5a365c7968fa71ec616140e8868b1f5d00a6003810f014a00a41164039825e043c00b801905e607041348122805316142fc800700ba00a4031861e805321943e481a503310006003805d062e009c149801b006236d4016810f002609740f281ab2576003401a9079004219cc01780d31cde099408a872b08de000402d80391aca38a471280291be1016e6db9005201200a47bd403980f6001c08080a48003001c08780171f5a0004700402f800e043c00b843304ca1cac0178fad00033e9c1fc8000805f09bc1398e448043006c6da800d0026001c087829300ba0c5c12e81ab2576005c0f2803520f2150400c80670266091c07c824b0472045c336807b070a00bc05f80c1017a026c01080ed20661e4c3c78797085a07e417b82ed0ffa1f4c0b9903b09b611e40968db70326397201ac45b026603e4221866c804f00c4171802d000e043c02e8013002e00640248317039a083474c8f8f1b463f542ed802304ba02bc84f81b703aa3cec076887f004e1bfc7e787c5070a064c0658e4c8047004c003820d1b46005c7c7810f02be38440f281ff00f6008c7b48fd101361dcc0df4031800e0174188402d800e017402a825b0037001c02e802d00aa006a016c00700ba00b402d801b8666001c02e806700360634051810f0092124c737811d2c3a0452016c00700ba01a400d81110672028c0878319132a51048988515078a10dc364961c8037006c4c9800700ba006c02d89f880370154003805d1562006c003805d00ce055200dc061000f001c1b1400b81d205a2003c013002e09941bd81eb00e6006c003802d047e346407584bf0e8205741c380870016) (ReplayFast.packedGroup 6 0xc403280af26b9019604183830102166400d83a5102a0192041c031081a09b2040c599010210341d44081815e00c6349801a8057006c2a98693015d006e04d801b0056010c20c859907620ffc058825101020214041826d07d2051401840838136006c015845b0aa500ae01580830005023622c80448107020c01581350036026c06f841308b2063c87983e9008a01e4aa585cb042a0332041c53b0056006c04d81970082166c06f841308b2063c87983e905f602c402280bb028a0d4404f901c8057006c0ac81548037006c22a809b003b00dca0880288037006c01a8135011a026c06f83050055006e04d80df003602b4058808307fa007200dc09b0082006a04dc09b001902f614e8118817714a4001409b813603b204fc09f01760f1c063409b8136000c229941f09d1026e22d809b008a00dc83c8158815f116400140ad88a6000a04dc40d0d2211340818044811b026c057867b015900b6046802d078e02f2068c05d0092076401e40c58786040c22a9078810f021c1e380c4807f034401f41598d22040a04dc6770cea026a0aac45b0089054e86b80788143028430784e70d52417c1b586db0fe2483c8f482fe81af059406b41098fb602dcad992952632107a06bc0d30a86047202bd353234e0e4408480d6802b005402b4151802a0c920a6c0150351051e00a823a8283005412f413f802a084a09cc01504e904d600a8158826300542784033802a00ca096c01508f904ae00a83008253005420a4127802a13ba091c0150a69047600a81548237005416c4119802a10c2017c015005d045e00a90b4822b005446f4113802a0632086c015193503fe00a8bbc81f3005465140f5802a32a2079c015126503be00a892e81c700545fd40d9802a30ca06bc015141d034e00a8ab0819700545e340c9802a32c205fc0151881028e00a8c3e80ff0e0c0ce407d82a63782003c19d004e0ab406c8e5b033a0ab403f845b004e1b2422a80d30892000403e85e705561174a398309002a01fc02293c104420d64003407d855a0674013806300fa03e204ec015143a00146584097a0265a2433a87a8811f005419289fe81130d0405b86530f3205b42289477093213b4872407589ee413a033c06701d249ca033cef101c2378202fc60f00fd00ee00a89f8803f00640714011802a00ec02f8055141200440228067003e01d44ff8449140a4324a29829f0dbe211c4f291e9067901d600a805f00220154022803b1412019c00f84c9076a408c42088450fc21f6c41a923900ea28142e5926f2bc64ec203ac01501ae493437189fd13ca13d4144406780aa061c223845d249a044c4ff8a0507c6279202fc0150076011461f89f9000a007c0388187088e4934273827b21f2114c61a8bfb0d52017c0648c328077005401d8045003e019c03a8d7b17f501d600a807104f6019c22e8c3b088e0b4461a406788ba0054223805513fe01c413d8187140a019c97b82d113c9019e00a844700aa27fc038827b0c924a9c234403b802a011400284c30a2a00ec4fc8a050022151c2e58845108e20d48f4922f13ca582432483708077005400289f900aa11244ff8011008a1324a2a884d0fea21043ed80552afe00ec1da891b23260a041488364807711544fe401180f2000402a8a050112019c395804500ea004424f829f00aa00ec32989fe8077130ca2a884723d2145412282a3012e02ba008c01500f201c40448067008a01d42619455108e47a428a829f0c92091433f82a30072183c106803b0022117a044c07900ce0114224808f0111025e1068038811f01c4224808f0c9200541498055087a007c50289fd09860622047c0bf261e4c8c285929f096603a40bd4089817e01e40388089256a023a044c07900ce1cac331808900e2023e21e801500aa007c4f28a050c9627f2044c0bf025e0d540c18181029e085c06f843d00fe032c2cd863c80cf019c03ac07500f3005413d4075802a01c400f4067802a09ec000805507ae0e54b088a0101fe279202cc31f2881012e2a5877a808b0f7c00a8c308073005428340078096396413c8f748003005496780010dda00640038717038a179c91b4007984a19740448409066e0064000816f00e214fc1188097000e00e404e804508aa03cc298807900e900e600a8019000205bc0174007802a01c46da8119093e0432000c0a300aa1364269807100321bf400380390e5611d4ae080d3022e0ae408a828b00020a5c07a4039800e028c02a807114a6028c118831f000e134c01c86bb0e26016201cc07118d1001e22480a300aa136426984b90462006401c80892646413c324806708ea5704517800680cf005401784d30146022486a83392262146201cc0890146134c118801921aa0ce401c8067145e3144a20831f0636045c57981b919e1019e01c80a309a601c41188067011e015418f8a4a8073115401c408f802a043201cc01521aa0ce405184d909a601c41188019007211d40698117022a063418d80ee807344c400a808f063e00e462c40a3802a134c11880190236045c08a840109ca028a08dc23109a6046600a8115005e10040514117833a11d40134111802a0ac206ec015141e001427e402381ba008a029c015003d012e7e28d9b078e3f0a01ccf6705ba4ca201bc06100a600dc0258038806f00dca884053808a00dc7ea401580a6)))) (q (q (ReplayFast.packedGroup 6 0x17a003c007001300b404740078006014c81188410fb6055409a94e3006200a2002c0070045000e0088003003600cc085808d08a6111c0148097011d000e001803b002200140058153000a004400c800f0046005c0054005802200ac237807100f213340028009006e061c0068121000600ec1a0829f2b8a46ac09e80a10fd61fbc0a4814b004636848b994eb2b62410405a80250ee900de01584cf00e201e4871808d08a6111c01180290bae023a015c45d00e2047c09a807100f20234229802b005100d601a80010485006e0918a00802f111c229808f07f600a200ac0030075004e00a805300aa004c50084bb002e409c003884500f220d4989801a802700540298017000e007c03c801300150056017801500a6005c448800b0002007c03c802326c600ca00ac055140200548988052802b0b8c00a4017826a005c01195050ef5005e09a8df70c96002c00b8028806b0a7c09a4015802a045a007c0e5001d00c62278044805b110c022402983e6036200ec06f01c5003613080d28017093405f400981de015445d400581e6015445f400380aa000c00280d28007000c004811d00f10026001805300120014096920a8013184c0018052800b04c4001c44702a200740028055000604d400580d28007000c029800900aa001406940098012015400080d700f1002622d801d000a00340148009024d003600e851708b6011400185471082449c3ed83b50cb6584c8c980b7001900a6001800700f2015404e80c9024e145c26281432a262104421810908aa043200ec00300a5003622a805501ba04e2001c0030046003403c803108b2011422e85d70269000e00e80290a52000c0808134803b00c432986730a52003403c8459008a0ed499585cb103a48e42aa82f501850036018800d005a194c22c804526561f6c43682af003900c6229812a803b0c2401c400d803a0034008402d80e200a622e81328023117409a400d8ce604a400e8011001a00a403c80c3005a4a5c011402d800619cc061851d00f21b7c02a8459008a172c01680f709ce1aa402b402d806201e2015c7dd1056008c35484e680530074038800d002204a401583c5024e00a48bc402b8252004400e8071001a4f4c02a93fb0f8622b48bc90c301e90036008801d025200b4022800d00f200d403893d300aa132c9fd802b0f8645cc456939b22f2032a01ac0710a8619cc02a8115001e051c01140318062490409395172ac100c609d87bc801b00b402281290dbe00440069341248100b622c801c80571ef4453924122f2049a014c1252599004600e8459003a111c0c38543025201540228011005201e48798023005a00ac0a0402d803a150c01183b300aa03fa015c71b08ed00a600e844708a601140088055025200a42e584c90dbe1372014c11b0fb6449c8bc8c5b265603e200ec131025200341a3920b00a5005e00180f6801b0154069400b8ca61992001c00301be00b4005800d002e002c0144017802e0074054802a803b002c00e4003806204fc06d80028063002c127800b07065a92016c10f001700c4016800a806300c442e813f000500c601680e100d100b61c68017070602e2015c2c10171005e0158093005a005c01880e9005600c4b5b8003048200b47874031805600b4049800c805b00ac0498031005a00d42cd81ee806b039c27440318056024c296852f263a033c27480690d2649fa016c02b0006024c01684e901d24bca016c02b000608d4049852f006200b40d8839f01d900c602d8fcf0d26507a016c02b000608d4049852f005a03b46d18fd1283e0f1c0aa402d8b3600ac00180930a5e1a4c93f80e900f900ae01580e1006e0104083402b805601ac296852f01da13a40d8931d283e166c7148e2508b601141e381ef1ac900ae1498066804f145402c4009808a008ca2c88411b421f6c224800902ca150c0898ef1011e02dc1da8427106e09fc0b5402394120154051402188820042009c4c7067657744558050800f00840318023000e006c364845b01be036c022932d0025008e010801b001200dc1f0800c804306740108009021d00860ce925d0d26018200dc027033a002401b925d01da01fc0134013a74635e2004c0e90d260ab400482e100460ab2004c0e10d260ad4156836f0e39000e00d80e100060e0c00940038012000c00d80e92d550026004801a8027000c018801a801303a404c40038036000c349801b009200840018013029a002400d802b01aa021a015c59b008a0354227809524fe108c03b8287014d004e001859b0042006c009802b01d200b4022844f08460244147828500f500ae001814d0035004e1c180038056000c0468013005b002400d80e9005900ae004801300361a3c01a80210092034406280c100ba01cc01e80ab009e13ea009c0130042006c2ca81fb03da00f4055828f007e0132010c01b20ea008407480f08043006c0f1869302210026015801b0012115415a82e900ca010c12c802080cb006c00482b505d200ac00b4009803603840158009004e00ac01a81350c32185c0324009805600d409a86170c320024032c0ad017900265e48008806303a417040098056167409a800302ae01e4052803108b204dc1a88008806303ac2e5808c80572f242cc803100ca0bec0418383010200ac09a8085008e0e84908804506a201e42e581c2810b) (ReplayFast.packedGroup 3 0x45cc41a93950d624adc24d969d0e05000601c800700da000c02980330116006c000807909a60024011852d24221b24a2e85db288a011c42c8171076d002601980150006014c013803500950006001800700a6000400587a50dba144c864800880030054003806d0006014c019808b0036000403c87a50a1e144c93680098052115409a4001800203ec09a8023054a012a003c155026a00540018053000e00340448008800f004400180532046211c8f48155026a005414f8013003a001c059800e8023000c0299023109a1fd40aa8135002a0a7c121836a801f04bc37c8355256a06040c1864901d2037c0a7867f0342)) (q (ReplayFast.packedGroup 2 0x260018053000e001409a9453108a48e441a84c72322172c937849727620f2407e84712bce006a002c00500f2000c02980332b9a006c004801f00161b7400392dd0892023a004c00500f20054019800300a6008c01780270596012c08286b3001a09fc00581950042023a002c0090009003e2639455108a) (q (ReplayFast.packedGroup 1 0x514c42288350012008c000807923220b2c00786dd001a006c936807500150006001801500260074184800080130004001801500260074004830900f1) (ReplayFast.packedGroup 0 0xc0298015002600740038005026a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33182 : (runProg 6 (evenMask 217) (s33182,get4 s33182 0) p33182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h64 h72 h76 h78 h87 h90 h92 h93 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33182 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R (R Z7817 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1031,(R (R (R Z5142 u29 29) u78 78) u93 93),Z1031,Z1031⟩,⟨(R Z1967 u40 40),(R (R Z5656 u29 29) u93 93),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2713 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1158 23),Z5218,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2202,(R (R Z5750 u29 29) u93 93),Z2202,Z2202⟩,⟨(R (R Z2865 u40 40) u64 64),Z7206,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z466,(R Z4422 u90 90),Z466,Z466⟩,⟨Z1404,Z5309,Z1404,Z1404⟩,⟨(R u109 Z2322 109),Z5858,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3073 u64 64),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z775,Z4696,Z775,Z775⟩,⟨(R Z1675 u128 128),Z5481,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2526 49),Z6784,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,Z7567,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1099,(R Z5158 u78 78),Z1099,Z1099⟩,⟨(R Z2017 u40 40),Z5685,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2757,(R (R Z7015 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R Z271 u8 8),Z3880,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1214,Z5248,Z1214,Z1214⟩,⟨(R u107 Z2227 107),Z5770,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),Z7257,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z4469 u29 29) u93 93),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1533,(R (R Z5365 u29 29) u93 93),Z1533,Z1533⟩,⟨(R u45 Z2338 45),(R Z6234 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 Z3134 109),Z7414,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z894,(R Z5069 u78 78),Z894,Z894⟩,⟨Z1772,(R Z5596 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z6826,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3432,Z7608,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,(R Z5176 u78 78),Z1115,Z1115⟩,⟨(R u104 Z2081 104),(R (R Z5716 u29 29) u93 93),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2783,(R (R Z7081 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z341,(R (R (R Z4148 u29 29) u78 78) u93 93),Z341,Z341⟩,⟨(R Z1279 u29 29),(R (R Z5267 u29 29) u93 93),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z5794,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2973,(R Z7299 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z618,(R (R Z4531 u29 29) u93 93),Z618,Z618⟩,⟨(R u23 Z1580 23),Z5393,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6404,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3193,Z7442,Z3193,Z3193⟩⟩,⟨⟨Z970,(R (R (R Z5091 u29 29) u78 78) u93 93),Z970,Z970⟩,⟨Z1833,(R Z5612 u90 90),Z1833,Z1833⟩,⟨Z2628,Z6904,Z2628,Z2628⟩,⟨Z3465,(R (R Z7659 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3800,Z139,Z139⟩,⟨Z1140,(R Z5195 u90 90),Z1140,Z1140⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5734 u29 29) u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2821,(R Z7174 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4216,(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R Z1333 u28 28),Z5288,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2300 45),Z5832,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3011 43),(R Z7330 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z696,Z4572,Z696,Z696⟩,⟨Z1625,(R Z5440 u90 90),Z1625,Z1625⟩,⟨(R u113 Z2509 113),(R Z6715 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3252,Z7492,Z3252,Z3252⟩⟩,⟨⟨Z1008,(R (R Z5125 u78 78) u90 90),Z1008,Z1008⟩,⟨Z1887,(R Z5639 u90 90),Z1887,Z1887⟩,⟨Z2668,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2668,Z2668⟩,⟨Z3572,(R (R Z7729 u64 64) u128 128),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R (R Z7845 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u92 Z1035 92),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1976,(R (R Z5660 u29 29) u93 93),Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z6975,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1162 23),(R (R (R Z5236 u29 29) u90 90) u93 93),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2206,Z5754,Z2206,Z2206⟩,⟨Z2870,Z7218,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z4427 u29 29) u90 90) u93 93),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u92 Z1448 92),(R (R Z5316 u29 29) u93 93),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2326 109),Z5867,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7389 u16 16),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z813,Z4720,Z813,Z813⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5491,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),Z6794,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3353,Z7573,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R Z5163 u78 78),Z1103,Z1103⟩,⟨Z2022,Z5697,Z2022,Z2022⟩,⟨Z2762,(R (R Z7030 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z277 72),Z3884,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1238,Z5252,Z1238,Z1238⟩,⟨(R u107 Z2232 107),Z5778,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,(R (R Z7264 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z551 107),Z4484,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1537,(R (R Z5369 u29 29) u93 93),Z1537,Z1537⟩,⟨(R u109 Z2358 109),(R Z6252 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3145 109),Z7419,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z908,(R (R Z5075 u78 78) u90 90),Z908,Z908⟩,⟨Z1778,(R (R (R Z5600 u29 29) u90 90) u93 93),Z1778,Z1778⟩,⟨(R u49 Z2588 49),Z6851,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3437,(R (R Z7626 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,(R Z5180 u78 78),Z1126,Z1126⟩,⟨(R u104 (R u72 Z2085 72) 104),(R (R Z5721 u29 29) u93 93),(R u104 (R u72 Z2085 72) 104),(R u104 (R u72 Z2085 72) 104)⟩,⟨Z2787,(R (R Z7106 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z382 72),(R Z4166 u78 78),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5271,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2250 43),Z5803,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2984,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4537 u29 29) u93 93),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u23 Z1590 23),Z5409,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6448 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3205 u128 128),Z7457,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z986,(R Z5098 u78 78),Z986,Z986⟩,⟨(R Z1858 u40 40),(R Z5617 u90 90),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2642,(R (R Z6916 u64 64) u128 128),Z2642,Z2642⟩,⟨Z3491,Z7664,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3817,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1145,Z5200,Z1145,Z1145⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5738 u29 29) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2835 u87 87),(R Z7179 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),Z4239,(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨(R Z1384 u28 28),Z5292,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2308 45),Z5836,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 Z3019 43),(R Z7336 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z747 u16 16),Z4588,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5454 u29 29) u93 93),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z6750,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3261 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1019,(R Z5129 u78 78),Z1019,Z1019⟩,⟨(R u45 Z1905 45),(R Z5643 u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2674,Z6938,Z2674,Z2674⟩,⟨Z3613,(R (R Z7775 u64 64) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3660,(R (R Z7851 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5150 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u104 Z1983 104),Z5664,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2736,(R (R Z6981 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨(R u23 Z1168 23),(R Z5240 u90 90),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2216 43),Z5760,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u104 Z2878 104),Z7230,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4448 u90 90),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u92 (R (R Z1462 u76 76) u90 90) 92),(R Z5347 u90 90),(R u92 (R (R Z1462 u76 76) u90 90) 92),(R u92 (R (R Z1462 u76 76) u90 90) 92)⟩,⟨(R u45 Z2330 45),Z5871,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u92 Z3093 92),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5061 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1742,Z5503,Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z6806,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3373,Z7584,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,(R Z5167 u78 78),Z1107,Z1107⟩,⟨Z2038,(R (R Z5708 u29 29) u93 93),Z2038,Z2038⟩,⟨Z2773,(R (R Z7035 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z298 u78 78),(R Z4124 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u72 Z1243 72),(R (R Z5258 u29 29) u93 93),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u107 Z2238 107),Z5782,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2958,(R (R Z7289 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4514 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),Z5375,(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R Z2381 u78 78),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3179 u64 64),Z7425,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z932,(R Z5080 u78 78),Z932,Z932⟩,⟨Z1782,(R (R (R Z5604 u29 29) u90 90) u93 93),Z1782,Z1782⟩,⟨(R u113 Z2604 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3454,(R (R Z7632 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1131,(R Z5184 u78 78),Z1131,Z1131⟩,⟨(R u104 Z2089 104),(R (R Z5726 u29 29) u93 93),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨(R u23 Z2796 23),Z7138,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u72 Z387 72),(R Z4180 u78 78),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1314,Z5275,Z1314,Z1314⟩,⟨(R u107 Z2270 107),Z5813,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2994 u90 90),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4544 u29 29) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1605,Z5414,Z1605,Z1605⟩,⟨(R Z2484 u128 128),(R (R Z6492 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3209,(R (R Z7467 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z992,(R (R Z5117 u78 78) u90 90),Z992,Z992⟩,⟨(R Z1863 u40 40),(R Z5629 u90 90),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2648,(R Z6920 u16 16),Z2648,Z2648⟩,⟨Z3501,(R (R Z7681 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3829,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u23 Z1150 23),Z5205,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2175,(R (R Z5742 u29 29) u93 93),Z2175,Z2175⟩,⟨(R Z2839 u87 87),Z7189,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4270 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1389 92),Z5300,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2312 45),Z5841,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3035 107),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z753,Z4636,Z753,Z753⟩,⟨Z1653,(R (R Z5458 u29 29) u93 93),Z1653,Z1653⟩,⟨(R u113 Z2517 113),(R Z6766 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3321,(R (R Z7538 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u92 Z1023 92),(R Z5133 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u109 Z1931 109),(R Z5647 u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2678,(R (R Z6958 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3617,Z7788,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R Z5154 u78 78),Z1095,Z1095⟩,⟨Z1988,Z5675,Z1988,Z1988⟩,⟨Z2750,Z7004,Z2750,Z2750⟩⟩,⟨⟨Z267,Z3875,Z267,Z267⟩,⟨(R u23 Z1205 23),(R Z5244 u90 90),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2223 43),Z5766,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4461 u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1519,Z5354,Z1519,Z1519⟩,⟨(R u45 Z2334 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,Z7406,Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5065 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R Z5591 u90 90),Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z6820,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3412,Z7601,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1111,(R Z5171 u78 78),Z1111,Z1111⟩,⟨(R u104 Z2077 104),(R (R Z5712 u29 29) u93 93),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2779,(R Z7056 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z328 72),(R Z4144 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1249 u87 87),(R (R Z5263 u29 29) u93 93),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2242,Z5787,Z2242,Z2242⟩,⟨Z2964,(R Z7294 u16 16),Z2964,Z2964⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4524 u29 29) u93 93),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1572,Z5382,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6316,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3183,Z7432,Z3183,Z3183⟩⟩,⟨⟨(R u23 Z941 23),(R Z5085 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1815 107),(R Z5608 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3460,Z7655,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1136,(R Z5188 u78 78),Z1136,Z1136⟩,⟨(R u104 (R u72 Z2093 72) 104),(R (R Z5730 u29 29) u93 93),(R u104 (R u72 Z2093 72) 104),(R u104 (R u72 Z2093 72) 104)⟩,⟨(R u23 Z2805 23),(R (R Z7151 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u72 Z391 72),(R Z4203 u90 90),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1324,Z5280,Z1324,Z1324⟩,⟨(R u107 Z2276 107),Z5821,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2998 u90 90),(R Z7324 u16 16),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4552 u29 29) u93 93),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5436 u90 90),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2505 49),Z6582,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3234 u64 64),(R (R Z7485 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z999,(R (R Z5121 u78 78) u90 90),Z999,Z999⟩,⟨Z1877,(R Z5635 u90 90),Z1877,Z1877⟩,⟨Z2661,(R Z6927 u16 16),Z2661,Z2661⟩,⟨Z3553,(R (R Z7687 u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3842,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1154 23),Z5213,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2197,(R (R Z5746 u29 29) u93 93),Z2197,Z2197⟩,⟨Z2847,Z7198,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4328 u29 29) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1394 92),Z5305,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2317 109),Z5852,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3044 107),(R Z7365 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z762,Z4684,Z762,Z762⟩,⟨(R u92 Z1662 92),(R (R Z5462 u29 29) u93 93),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨Z2522,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2522,Z2522⟩,⟨Z3325,(R (R Z7560 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z1027,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1027,Z1027⟩,⟨Z1962,(R Z5652 u90 90),Z1962,Z1962⟩,⟨(R u49 Z2688 49),Z6963,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3632,(R (R Z7795 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R (R Z7826 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u92 Z1032 92),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z1969 u40 40),(R (R Z5657 u29 29) u93 93),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2714 113),Z6971,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1159 23),Z5219,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2203,(R (R Z5751 u29 29) u93 93),Z2203,Z2203⟩,⟨(R (R Z2866 u40 40) u64 64),Z7210,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z469,(R Z4424 u90 90),Z469,Z469⟩,⟨Z1412,Z5310,Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z5861,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z776,Z4700,Z776,Z776⟩,⟨Z1678,Z5484,Z1678,Z1678⟩,⟨(R u49 Z2527 49),Z6788,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3339,Z7569,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1100,(R Z5159 u78 78),Z1100,Z1100⟩,⟨(R Z2018 u40 40),Z5686,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2758,Z7018,Z2758,Z2758⟩⟩,⟨⟨Z272,Z3881,Z272,Z272⟩,⟨Z1216,Z5249,Z1216,Z1216⟩,⟨(R u107 Z2228 107),Z5773,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),Z7260,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R Z4470 u29 29) u93 93),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1534,(R (R Z5366 u29 29) u93 93),Z1534,Z1534⟩,⟨(R u45 Z2339 45),(R Z6236 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3137 109),Z7415,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z904,(R Z5070 u78 78),Z904,Z904⟩,⟨Z1774,(R Z5597 u90 90),Z1774,Z1774⟩,⟨(R u49 Z2576 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3433,(R (R Z7611 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1122,(R Z5177 u78 78),Z1122,Z1122⟩,⟨(R u104 (R u72 Z2082 72) 104),(R (R Z5717 u29 29) u93 93),(R u104 (R u72 Z2082 72) 104),(R u104 (R u72 Z2082 72) 104)⟩,⟨Z2784,Z7086,Z2784,Z2784⟩⟩,⟨⟨(R Z352 u87 87),(R Z4152 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5268,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2247 43),Z5798,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2975,(R Z7300 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4532 u29 29) u93 93),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u23 Z1581 23),Z5395,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2435,Z6416,Z2435,Z2435⟩,⟨Z3202,(R (R Z7443 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R Z983 u87 87),(R Z5094 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1837,(R Z5613 u90 90),Z1837,Z1837⟩,⟨Z2634,Z6905,Z2634,Z2634⟩,⟨Z3467,Z7660,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨Z1142,(R (R Z5197 u29 29) u93 93),Z1142,Z1142⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5735 u29 29) u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2827,(R Z7175 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u72 Z396 72),Z4234,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1360,Z5289,Z1360,Z1360⟩,⟨(R u45 Z2301 45),Z5833,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3015 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z697 u16 16),Z4576,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5442 u90 90),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2510 113),Z6722,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3255,(R (R Z7500 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z1016,(R (R Z5126 u78 78) u90 90),Z1016,Z1016⟩,⟨Z1890,(R Z5640 u90 90),Z1890,Z1890⟩,⟨Z2669,Z6933,Z2669,Z2669⟩,⟨Z3575,(R (R Z7731 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R (R Z7847 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1038,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1038,Z1038⟩,⟨Z1979,(R (R Z5661 u29 29) u93 93),Z1979,Z1979⟩,⟨(R u113 Z2725 113),Z6977,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3862,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1163 23),(R Z5237 u90 90),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 Z2212 43),Z5756,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u104 Z2872 104),Z7223,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z4428 u29 29) u90 90) u93 93),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u92 Z1457 92),(R (R (R Z5341 u29 29) u90 90) u93 93),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2327 109),Z5868,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u72 Z823 72),Z4724,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5496,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),Z6795,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,Z7574,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1104,(R Z5164 u78 78),Z1104,Z1104⟩,⟨(R u104 Z2025 104),Z5699,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2769,Z7031,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z285 72),Z3885,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u72 Z1239 72),Z5253,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u107 Z2233 107),Z5779,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2947,(R (R Z7271 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u107 Z554 107),Z4508,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1538,(R (R Z5370 u29 29) u93 93),Z1538,Z1538⟩,⟨(R u109 Z2360 109),(R Z6264 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3158,Z7421,Z3158,Z3158⟩⟩,⟨⟨Z921,(R (R (R Z5077 u29 29) u78 78) u93 93),Z921,Z921⟩,⟨Z1779,(R (R (R Z5601 u29 29) u90 90) u93 93),Z1779,Z1779⟩,⟨(R u49 Z2591 49),Z6852,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3439,Z7628,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z1127,(R Z5181 u78 78),Z1127,Z1127⟩,⟨(R u104 Z2086 104),(R (R Z5722 u29 29) u93 93),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2790,Z7109,Z2790,Z2790⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4168 u78 78),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R Z1306 u93 93),Z5272,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5806,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2986,(R Z7307 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4538 u29 29) u93 93),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1591,Z5410,Z1591,Z1591⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6460,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3206 u128 128),Z7459,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z988 u87 87),(R Z5101 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1859 u40 40),(R Z5619 u90 90),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2645,(R Z6917 u16 16),Z2645,Z2645⟩,⟨Z3495,(R (R Z7666 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3823,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1146,Z5201,Z1146,Z1146⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5739 u29 29) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2836 u87 87),(R Z7180 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u72 Z400 72),Z4246,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R Z1385 u28 28),Z5294,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2309 45),Z5837,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3028 107),(R Z7338 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4604,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5455 u29 29) u93 93),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3262 u128 128),Z7514,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u92 Z1020 92),(R Z5130 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u109 Z1918 109),(R Z5644 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2675,Z6941,Z2675,Z2675⟩,⟨Z3614,Z7778,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R (R Z7852 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1091 u87 87),(R Z5151 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u104 Z1985 104),Z5665,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2742,Z6988,Z2742,Z2742⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1201,(R Z5241 u90 90),Z1201,Z1201⟩,⟨(R u43 Z2217 43),Z5762,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u104 Z2882 104),Z7231,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4452 u90 90),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u92 (R (R Z1463 u76 76) u90 90) 92),(R Z5349 u90 90),(R u92 (R (R Z1463 u76 76) u90 90) 92),(R u92 (R (R Z1463 u76 76) u90 90) 92)⟩,⟨(R u45 Z2331 45),Z5872,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u92 Z3094 92),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5062 u29 29) u78 78) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1746,Z5507,Z1746,Z1746⟩,⟨(R u113 Z2551 113),Z6810,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3375,(R (R Z7587 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R Z5168 u78 78),Z1108,Z1108⟩,⟨Z2041,(R (R Z5709 u29 29) u93 93),Z2041,Z2041⟩,⟨Z2774,(R (R Z7036 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z300,(R Z4128 u78 78),Z300,Z300⟩,⟨(R u72 Z1244 72),(R (R Z5260 u29 29) u93 93),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2239 107),Z5783,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2959,(R (R Z7291 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4515 u29 29) u93 93),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u93 93),Z5377,(R (R (R Z1568 u78 78) u90 90) u93 93),(R (R (R Z1568 u78 78) u90 90) u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3180 u64 64),Z7426,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R Z5081 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1784,(R (R (R Z5605 u29 29) u90 90) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2605 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3455,Z7639,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1132,(R Z5185 u78 78),Z1132,Z1132⟩,⟨(R u104 (R u72 Z2090 72) 104),(R (R Z5727 u29 29) u93 93),(R u104 (R u72 Z2090 72) 104),(R u104 (R u72 Z2090 72) 104)⟩,⟨(R u23 Z2797 23),Z7140,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R Z4184 u78 78),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨Z1315,Z5276,Z1315,Z1315⟩,⟨(R u107 Z2271 107),Z5814,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2995 u90 90),(R Z7320 u16 16),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z677,(R (R Z4546 u29 29) u93 93),Z677,Z677⟩,⟨Z1608,(R Z5431 u90 90),Z1608,Z1608⟩,⟨(R u49 Z2490 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3210 u128 128),Z7479,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z993,(R (R Z5118 u78 78) u90 90),Z993,Z993⟩,⟨Z1866,(R Z5631 u90 90),Z1866,Z1866⟩,⟨Z2650,(R Z6923 u16 16),Z2650,Z2650⟩,⟨Z3517,Z7683,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3830,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u23 Z1151 23),(R Z5209 u90 90),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2176,(R (R Z5743 u29 29) u93 93),Z2176,Z2176⟩,⟨Z2840,Z7190,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4272 u29 29) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1391 92),Z5301,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2313 109),Z5846,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3037 107),(R Z7344 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z755,Z4644,Z755,Z755⟩,⟨(R u92 Z1656 92),(R (R Z5459 u29 29) u93 93),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2518 113),(R Z6767 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3322,Z7544,Z3322,Z3322⟩⟩,⟨⟨(R u92 Z1024 92),(R Z5135 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1939,(R Z5648 u90 90),Z1939,Z1939⟩,⟨Z2679,Z6959,Z2679,Z2679⟩,⟨Z3618,(R (R Z7790 u64 64) u128 128),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1096,(R Z5155 u78 78),Z1096,Z1096⟩,⟨Z1989,Z5679,Z1989,Z1989⟩,⟨Z2751,Z7005,Z2751,Z2751⟩⟩,⟨⟨(R Z268 u8 8),Z3876,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u23 Z1206 23),(R Z5245 u90 90),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2224 43),Z5767,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2916,Z7239,Z2916,Z2916⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4464 u90 90),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1530,Z5358,Z1530,Z1530⟩,⟨(R u45 Z2335 45),Z6160,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3108 45),(R (R Z7410 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R Z5592 u90 90),Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6821,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3415,Z7602,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,(R Z5172 u78 78),Z1112,Z1112⟩,⟨(R u104 Z2078 104),(R (R Z5713 u29 29) u93 93),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2780,(R Z7064 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z331 72),(R (R (R Z4145 u29 29) u78 78) u93 93),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1257,(R (R Z5264 u29 29) u93 93),Z1257,Z1257⟩,⟨(R u43 Z2243 43),Z5788,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2965,(R Z7295 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R (R Z4528 u29 29) u93 93),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u23 Z1577 23),Z5383,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6318,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3184 u64 64),(R (R Z7433 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u23 Z953 23),(R Z5086 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u107 Z1818 107),(R Z5609 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z6885 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3462,Z7656,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,(R Z5189 u78 78),Z1137,Z1137⟩,⟨(R u104 (R u72 Z2094 72) 104),(R (R Z5731 u29 29) u93 93),(R u104 (R u72 Z2094 72) 104),(R u104 (R u72 Z2094 72) 104)⟩,⟨(R u23 Z2807 23),(R (R Z7166 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4208,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1325,Z5281,Z1325,Z1325⟩,⟨(R Z2294 u76 76),Z5827,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2999,(R Z7325 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z693 u16 16),Z4556,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1621 u93 93),(R Z5437 u90 90),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2506 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3235 u64 64),(R (R Z7487 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1001,(R (R Z5122 u78 78) u90 90),Z1001,Z1001⟩,⟨Z1879,(R Z5636 u90 90),Z1879,Z1879⟩,⟨Z2662,(R Z6928 u16 16),Z2662,Z2662⟩,⟨Z3559,Z7703,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3843,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1155 23),Z5214,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2199,(R (R Z5747 u29 29) u93 93),Z2199,Z2199⟩,⟨Z2853,Z7200,Z2853,Z2853⟩⟩,⟨⟨Z455,Z4340,Z455,Z455⟩,⟨(R u92 Z1395 92),Z5306,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2319 109),Z5853,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3045 107),(R Z7366 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z772,Z4688,Z772,Z772⟩,⟨(R u92 Z1663 92),(R (R Z5463 u29 29) u93 93),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u49 Z2523 49),Z6779,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,(R (R Z7563 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z1028,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1028,Z1028⟩,⟨(R Z1964 u40 40),(R (R Z5653 u29 29) u93 93),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u49 Z2693 49),Z6964,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3633,(R (R Z7796 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R (R Z7829 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u92 Z1033 92),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u104 Z1972 104),(R (R Z5658 u29 29) u93 93),(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u113 Z2718 113),Z6973,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3859,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1160 23),Z5221,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2204,(R (R Z5752 u29 29) u93 93),Z2204,Z2204⟩,⟨Z2867,(R (R Z7214 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z470 12),(R (R (R Z4425 u29 29) u90 90) u93 93),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u92 Z1444 92),Z5311,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 Z2324 109),Z5864,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7380 u16 16),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u72 Z811 72),Z4704,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5487,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,Z7570,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,(R Z5161 u78 78),Z1101,Z1101⟩,⟨(R Z2020 u40 40),Z5688,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2759,(R (R Z7021 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R Z273 u8 8),Z3882,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1219,Z5250,Z1219,Z1219⟩,⟨(R u107 Z2229 107),Z5774,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),Z7261,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R Z4471 u29 29) u93 93),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1535,(R (R Z5367 u29 29) u93 93),Z1535,Z1535⟩,⟨(R u109 Z2356 109),(R Z6244 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3139 109),Z7416,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z906,(R Z5071 u78 78),Z906,Z906⟩,⟨Z1775,(R (R (R Z5598 u29 29) u90 90) u93 93),Z1775,Z1775⟩,⟨(R u49 Z2578 49),Z6834,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3434,Z7614,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,(R Z5178 u78 78),Z1124,Z1124⟩,⟨(R u104 Z2083 104),(R (R Z5719 u29 29) u93 93),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2785,(R (R Z7094 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z380 72),(R Z4156 u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5269,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2248 43),Z5801,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2978,(R Z7303 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4534 u29 29) u93 93),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1582,Z5399,Z1582,Z1582⟩,⟨(R (R Z2456 u40 40) u64 64),Z6440,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3203,Z7454,Z3203,Z3203⟩⟩,⟨⟨(R Z984 u87 87),(R Z5095 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1847,(R Z5615 u90 90),Z1847,Z1847⟩,⟨Z2636,Z6908,Z2636,Z2636⟩,⟨Z3488,Z7662,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3813,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1143,Z5198,Z1143,Z1143⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5736 u29 29) u93 93),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2830,(R Z7176 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z4236,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1371,Z5290,Z1371,Z1371⟩,⟨(R u45 Z2306 45),Z5834,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3016 43),(R Z7334 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z724,Z4580,Z724,Z724⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5443 u29 29) u93 93),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3258 u128 128),Z7503,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u92 Z1017 92),(R (R (R Z5127 u29 29) u78 78) u93 93),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u45 Z1892 45),(R Z5641 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,Z6934,Z2671,Z2671⟩,⟨Z3578,(R (R Z7732 u64 64) u128 128),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R (R Z7848 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z1067 u29 29),(R Z5148 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u104 Z1981 104),(R (R Z5662 u29 29) u93 93),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u113 Z2726 113),Z6978,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1164 23),(R Z5238 u90 90),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2213 43),Z5757,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2873,(R (R Z7226 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z478,(R Z4432 u90 90),Z478,Z478⟩,⟨(R u92 (R (R Z1460 u76 76) u90 90) 92),(R Z5344 u90 90),(R u92 (R (R Z1460 u76 76) u90 90) 92),(R u92 (R (R Z1460 u76 76) u90 90) 92)⟩,⟨(R u109 Z2328 109),Z5869,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3080,(R Z7392 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z5058 u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5499,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),Z6798,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3359,Z7576,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z5165 u78 78),Z1105,Z1105⟩,⟨(R u104 Z2028 104),Z5701,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2770,Z7032,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z286 72),Z3886,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1240,Z5256,Z1240,Z1240⟩,⟨(R u107 Z2234 107),Z5780,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2952,(R (R Z7277 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u107 Z556 107),Z4512,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1539,(R (R Z5371 u29 29) u93 93),Z1539,Z1539⟩,⟨(R u109 Z2361 109),(R Z6288 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3165,(R (R Z7422 u64 64) u128 128),Z3165,Z3165⟩⟩,⟨⟨(R Z930 u90 90),(R Z5078 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1780,(R (R (R Z5602 u29 29) u90 90) u93 93),Z1780,Z1780⟩,⟨(R u113 Z2602 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3451,(R (R Z7629 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,(R Z5182 u78 78),Z1128,Z1128⟩,⟨(R u104 Z2087 104),(R (R Z5723 u29 29) u93 93),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2793,(R (R Z7117 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R u72 Z385 72),(R Z4172 u78 78),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1312,Z5273,Z1312,Z1312⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5811,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2989,(R Z7308 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4540 u29 29) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1592 23),Z5411,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6462,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3207 u128 128),(R (R Z7460 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z989,(R (R Z5115 u78 78) u90 90),Z989,Z989⟩,⟨Z1861,(R Z5624 u90 90),Z1861,Z1861⟩,⟨Z2646,(R Z6918 u16 16),Z2646,Z2646⟩,⟨Z3496,Z7669,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3826,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1147,Z5203,Z1147,Z1147⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5740 u29 29) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2837 u87 87),(R Z7183 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z406,Z4248,Z406,Z406⟩,⟨(R u92 Z1387 92),Z5298,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2310 45),Z5838,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3031 107),(R Z7339 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4620,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z5456 u29 29) u93 93),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6764 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3263,Z7517,Z3263,Z3263⟩⟩,⟨⟨Z1021,(R Z5131 u78 78),Z1021,Z1021⟩,⟨(R u109 Z1924 109),(R Z5645 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2676,Z6942,Z2676,Z2676⟩,⟨Z3615,(R (R Z7781 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1093 u93 93),(R Z5152 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1986,Z5667,Z1986,Z1986⟩,⟨Z2748,(R (R Z6991 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z256,Z3873,Z256,Z256⟩,⟨(R u23 Z1202 23),(R Z5242 u90 90),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u43 Z2219 43),Z5763,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u104 Z2885 104),Z7233,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4458 u90 90),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u92 (R Z1464 u76 76) 92),(R Z5351 u90 90),(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u45 Z2332 45),Z5994,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u92 Z3098 92),Z7399,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5063 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,(R (R (R Z5587 u29 29) u90 90) u93 93),Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z6815,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3378,Z7598,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1109,(R Z5169 u78 78),Z1109,Z1109⟩,⟨Z2048,(R (R Z5710 u29 29) u93 93),Z2048,Z2048⟩,⟨Z2775,(R (R Z7052 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u23 Z317 23),(R (R Z4138 u78 78) u90 90),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u72 Z1246 72),(R (R Z5261 u29 29) u93 93),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2240 107),Z5784,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2962,(R (R Z7292 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4516 u29 29) u93 93),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5378,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6300,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3181 u64 64),Z7429,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),(R Z5082 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u43 Z1789 43),(R (R (R Z5606 u29 29) u90 90) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2612 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3456,(R (R Z7642 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1133,(R Z5186 u78 78),Z1133,Z1133⟩,⟨(R u104 (R u72 Z2091 72) 104),(R (R Z5728 u29 29) u93 93),(R u104 (R u72 Z2091 72) 104),(R u104 (R u72 Z2091 72) 104)⟩,⟨Z2801,Z7142,Z2801,Z2801⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R Z4188 u78 78),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨Z1316,Z5278,Z1316,Z1316⟩,⟨(R u107 Z2273 107),Z5819,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2996 u90 90),(R Z7321 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z679,(R (R Z4548 u29 29) u93 93),Z679,Z679⟩,⟨Z1617,(R (R (R Z5432 u29 29) u90 90) u93 93),Z1617,Z1617⟩,⟨(R u49 Z2491 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3211,(R (R Z7482 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z995,(R (R Z5119 u78 78) u90 90),Z995,Z995⟩,⟨Z1873,(R Z5632 u90 90),Z1873,Z1873⟩,⟨Z2651,(R Z6924 u16 16),Z2651,Z2651⟩,⟨Z3546,(R (R Z7684 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3831,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1152 23),Z5210,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2177,(R (R Z5744 u29 29) u93 93),Z2177,Z2177⟩,⟨Z2841,Z7191,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),(R Z4318 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1392 92),Z5302,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2315 109),Z5847,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3041 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z756,Z4674,Z756,Z756⟩,⟨(R u92 Z1657 92),(R (R Z5460 u29 29) u93 93),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2519 113),(R Z6770 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3323,(R (R Z7545 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z1025,(R Z5136 u78 78),Z1025,Z1025⟩,⟨Z1943,(R Z5649 u90 90),Z1943,Z1943⟩,⟨Z2680,Z6960,Z2680,Z2680⟩,⟨Z3619,Z7792,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1097,(R Z5156 u78 78),Z1097,Z1097⟩,⟨Z1994,Z5682,Z1994,Z1994⟩,⟨Z2754,Z7007,Z2754,Z2754⟩⟩,⟨⟨(R Z269 u8 8),Z3878,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u23 Z1208 23),(R Z5246 u90 90),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u43 Z2225 43),Z5768,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),Z7246,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,(R Z4465 u90 90),Z512,Z512⟩,⟨Z1531,(R (R Z5363 u29 29) u93 93),Z1531,Z1531⟩,⟨(R u45 Z2336 45),(R (R Z6230 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 Z3117 45),Z7411,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1768,(R Z5593 u90 90),Z1768,Z1768⟩,⟨(R u113 Z2556 113),Z6824,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3417,Z7603,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,(R Z5174 u78 78),Z1113,Z1113⟩,⟨(R u104 (R u72 Z2079 72) 104),(R (R Z5714 u29 29) u93 93),(R u104 (R u72 Z2079 72) 104),(R u104 (R u72 Z2079 72) 104)⟩,⟨Z2781,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z333 72),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1275 u29 29),(R (R Z5265 u29 29) u93 93),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u43 Z2244 43),Z5792,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2968,(R Z7296 u16 16),Z2968,Z2968⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4529 u29 29) u93 93),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1578,Z5385,Z1578,Z1578⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6346 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3189,Z7435,Z3189,Z3189⟩⟩,⟨⟨(R u23 Z954 23),(R Z5087 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u107 Z1819 107),(R Z5610 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3463,Z7657,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3795,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1138,(R Z5191 u78 78),Z1138,Z1138⟩,⟨(R u104 (R u72 Z2095 72) 104),(R (R Z5732 u29 29) u93 93),(R u104 (R u72 Z2095 72) 104),(R u104 (R u72 Z2095 72) 104)⟩,⟨Z2815,(R (R Z7169 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z393 72),(R (R Z4212 u29 29) u93 93),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1326,Z5282,Z1326,Z1326⟩,⟨(R u45 Z2298 45),Z5830,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3005 43),(R Z7327 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z694 u16 16),Z4560,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5438 u90 90),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2507 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3236 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1002,(R (R Z5123 u78 78) u90 90),Z1002,Z1002⟩,⟨(R u104 Z1880 104),(R Z5637 u90 90),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2663,(R Z6929 u16 16),Z2663,Z2663⟩,⟨Z3561,(R (R Z7704 u64 64) u128 128),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3847,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1156 23),Z5215,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2200,(R (R Z5748 u29 29) u93 93),Z2200,Z2200⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7201 u64 64) u128 128),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z459,Z4356,Z459,Z459⟩,⟨Z1397,Z5307,Z1397,Z1397⟩,⟨(R u109 Z2320 109),Z5854,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3052,(R Z7367 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z773,Z4693,Z773,Z773⟩,⟨Z1665,Z5477,Z1665,Z1665⟩,⟨(R u49 Z2524 49),Z6780,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R (R Z7565 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u92 Z1029 92),(R (R (R Z5140 u29 29) u78 78) u93 93),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1965 u40 40),(R (R Z5654 u29 29) u93 93),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2708 113),Z6967,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3635,(R (R Z7811 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R (R Z7831 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1034,(R (R (R Z5145 u29 29) u78 78) u93 93),Z1034,Z1034⟩,⟨Z1975,(R (R Z5659 u29 29) u93 93),Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z6974,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3860,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1161 23),(R Z5235 u90 90),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2205,Z5753,Z2205,Z2205⟩,⟨(R u104 Z2869 104),Z7215,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4426 u29 29) u90 90) u93 93),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u92 Z1446 92),Z5312,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u109 Z2325 109),Z5865,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3076 u28 28),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u72 Z812 72),Z4716,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5490,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2529 49),Z6793,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,Z7571,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,(R Z5162 u78 78),Z1102,Z1102⟩,⟨(R Z2021 u40 40),Z5693,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2760,Z7027,Z2760,Z2760⟩⟩,⟨⟨(R u72 Z276 72),Z3883,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1227 u8 8),Z5251,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2230 107),Z5775,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,Z7263,Z2942,Z2942⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4472 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1536,(R (R Z5368 u29 29) u93 93),Z1536,Z1536⟩,⟨(R u109 Z2357 109),(R Z6248 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3143 109),Z7418,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z907,(R Z5072 u78 78),Z907,Z907⟩,⟨Z1777,(R (R (R Z5599 u29 29) u90 90) u93 93),Z1777,Z1777⟩,⟨(R u49 Z2579 49),(R (R Z6838 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3436,(R (R Z7617 u64 64) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,(R Z5179 u78 78),Z1125,Z1125⟩,⟨(R u104 (R u72 Z2084 72) 104),(R (R Z5720 u29 29) u93 93),(R u104 (R u72 Z2084 72) 104),(R u104 (R u72 Z2084 72) 104)⟩,⟨Z2786,Z7098,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z381 72),(R Z4160 u78 78),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1304 u90 90),Z5270,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5802,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2983,(R Z7305 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4536 u29 29) u93 93),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u23 Z1589 23),Z5408,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6446 u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3204,Z7456,Z3204,Z3204⟩⟩,⟨⟨(R Z985 u87 87),(R Z5096 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1853,(R Z5616 u90 90),Z1853,Z1853⟩,⟨Z2639,Z6913,Z2639,Z2639⟩,⟨Z3489,Z7663,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3816,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1144,Z5199,Z1144,Z1144⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5737 u29 29) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2834,(R Z7177 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4237,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R Z1383 u28 28),Z5291,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2307 45),Z5835,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3018 43),(R Z7335 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z746 u16 16),Z4584,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5446,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6732 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3260 u128 128),Z7507,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1018,(R Z5128 u78 78),Z1018,Z1018⟩,⟨(R u45 Z1904 45),(R Z5642 u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2672,Z6937,Z2672,Z2672⟩,⟨Z3579,Z7773,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R (R Z7850 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5149 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u104 Z1982 104),Z5663,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2734,Z6980,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),Z3864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1167 23),(R Z5239 u90 90),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2214 43),Z5759,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u104 Z2876 104),Z7229,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z484,(R Z4446 u90 90),Z484,Z484⟩,⟨(R u92 (R Z1461 u90 90) 92),(R Z5346 u90 90),(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨Z2329,Z5870,Z2329,Z2329⟩,⟨(R u92 Z3087 92),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5060 u78 78) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,Z5502,Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z6801,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3372,(R (R Z7577 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,(R Z5166 u78 78),Z1106,Z1106⟩,⟨(R u104 Z2032 104),Z5707,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2771,(R (R Z7033 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z3930 u29 29) u93 93),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u72 Z1241 72),Z5257,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u107 Z2237 107),Z5781,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2953,(R (R Z7286 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4513 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1560,(R (R Z5372 u29 29) u93 93),Z1560,Z1560⟩,⟨(R u109 Z2363 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3176,Z7423,Z3176,Z3176⟩⟩,⟨⟨(R Z931 u90 90),(R Z5079 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1781,(R (R (R Z5603 u29 29) u90 90) u93 93),Z1781,Z1781⟩,⟨(R u113 Z2603 113),Z6860,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3452,(R (R Z7631 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,(R Z5183 u78 78),Z1130,Z1130⟩,⟨(R u104 (R u72 Z2088 72) 104),(R (R Z5724 u29 29) u93 93),(R u104 (R u72 Z2088 72) 104),(R u104 (R u72 Z2088 72) 104)⟩,⟨Z2795,(R (R Z7127 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4176 u78 78),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1313,Z5274,Z1313,Z1313⟩,⟨(R u107 Z2269 107),Z5812,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2993,(R Z7311 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4542 u29 29) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1604,Z5413,Z1604,Z1604⟩,⟨(R u104 Z2476 104),(R (R Z6490 u64 64) u128 128),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R Z3208 u128 128),Z7464,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z990,(R (R (R (R Z5116 u29 29) u78 78) u90 90) u93 93),Z990,Z990⟩,⟨(R Z1862 u40 40),(R Z5627 u90 90),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2647,(R Z6919 u16 16),Z2647,Z2647⟩,⟨Z3498,(R (R Z7672 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3828,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u23 Z1149 23),Z5204,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2155,(R (R Z5741 u29 29) u93 93),Z2155,Z2155⟩,⟨(R Z2838 u87 87),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4252,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1388 92),Z5299,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2311 45),Z5839,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3033 107),(R Z7340 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z750,Z4632,Z750,Z750⟩,⟨(R u92 Z1652 92),(R (R Z5457 u29 29) u93 93),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2516 113),(R Z6765 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,Z7536,Z3317,Z3317⟩⟩,⟨⟨Z1022,(R Z5132 u78 78),Z1022,Z1022⟩,⟨(R u109 Z1925 109),(R Z5646 u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R (R Z6945 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3616,Z7787,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5153 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1987,Z5669,Z1987,Z1987⟩,⟨Z2749,Z7002,Z2749,Z2749⟩⟩,⟨⟨Z265,Z3874,Z265,Z265⟩,⟨(R u23 Z1203 23),(R Z5243 u90 90),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2222 43),Z5764,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2888 u128 128),Z7234,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4460 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u92 (R (R Z1465 u76 76) u90 90) 92),(R (R Z5352 u29 29) u93 93),(R u92 (R (R Z1465 u76 76) u90 90) 92),(R u92 (R (R Z1465 u76 76) u90 90) 92)⟩,⟨(R u45 Z2333 45),(R (R Z6098 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3099 u128 128),Z7403,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5064 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,(R Z5588 u90 90),Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3380,Z7600,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1110,(R Z5170 u78 78),Z1110,Z1110⟩,⟨(R u104 Z2076 104),(R (R Z5711 u29 29) u93 93),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2778,(R Z7055 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4140 u78 78) u90 90),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u72 Z1247 72),(R (R Z5262 u29 29) u93 93),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 Z2241 107),Z5785,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2963,(R Z7293 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4520 u29 29) u93 93),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),Z5381,(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6304,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3182 u64 64),Z7430,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z936,(R Z5084 u78 78),Z936,Z936⟩,⟨Z1807,(R (R (R Z5607 u29 29) u90 90) u93 93),Z1807,Z1807⟩,⟨(R u113 Z2613 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3458,Z7653,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,(R Z5187 u78 78),Z1134,Z1134⟩,⟨(R u104 Z2092 104),(R (R Z5729 u29 29) u93 93),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R u23 Z2802 23),(R (R Z7144 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4201 u90 90),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1317,Z5279,Z1317,Z1317⟩,⟨(R u107 Z2274 107),Z5820,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2997 u90 90),(R Z7323 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z688,(R (R Z4550 u29 29) u93 93),Z688,Z688⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5435 u90 90),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2495 49),Z6574,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3232 u64 64),Z7484,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z996,(R (R Z5120 u78 78) u90 90),Z996,Z996⟩,⟨(R u104 Z1875 104),(R Z5634 u90 90),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2659,(R Z6925 u16 16),Z2659,Z2659⟩,⟨Z3547,(R (R Z7686 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z194,Z3835,Z194,Z194⟩,⟨(R u23 Z1153 23),(R (R Z5211 u29 29) u93 93),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2178,(R (R Z5745 u29 29) u93 93),Z2178,Z2178⟩,⟨Z2844,Z7193,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4326 u29 29) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1393 92),Z5303,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2316 109),Z5848,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3042 107),(R Z7363 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z758,Z4676,Z758,Z758⟩,⟨Z1659,(R (R Z5461 u29 29) u93 93),Z1659,Z1659⟩,⟨(R u113 Z2521 113),(R Z6776 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,(R (R Z7551 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨(R u92 Z1026 92),(R Z5137 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1949,(R Z5651 u90 90),Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z6962,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3620,(R (R Z7793 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,(R Z5157 u78 78),Z1098,Z1098⟩,⟨Z2008,Z5684,Z2008,Z2008⟩,⟨Z2756,(R (R Z7008 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨(R Z270 u8 8),Z3879,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u23 Z1210 23),(R (R Z5247 u29 29) u93 93),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2226 107),Z5769,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z4467 u90 90),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1532,(R (R Z5364 u29 29) u93 93),Z1532,Z1532⟩,⟨(R u45 Z2337 45),(R (R Z6232 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 Z3119 45),Z7412,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z883,(R Z5068 u78 78),Z883,Z883⟩,⟨Z1771,(R Z5595 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z6825,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3418,(R (R Z7604 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z5175 u78 78),Z1114,Z1114⟩,⟨(R u104 Z2080 104),(R (R Z5715 u29 29) u93 93),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2782,Z7069,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z335 72),(R (R (R Z4147 u29 29) u78 78) u93 93),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1278,(R (R Z5266 u29 29) u93 93),Z1278,Z1278⟩,⟨(R u43 Z2245 43),Z5793,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2971,(R Z7298 u16 16),Z2971,Z2971⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4530 u29 29) u93 93),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1579,Z5389,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6348 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3191,Z7440,Z3191,Z3191⟩⟩,⟨⟨Z960,(R (R Z5089 u78 78) u90 90),Z960,Z960⟩,⟨(R u107 Z1828 107),(R Z5611 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R Z6901 u16 16),Z2626,Z2626⟩,⟨Z3464,Z7658,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R Z5192 u78 78),Z1139,Z1139⟩,⟨(R u104 Z2096 104),(R (R Z5733 u29 29) u93 93),(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨Z2818,(R Z7173 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4214,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1327,Z5284,Z1327,Z1327⟩,⟨(R u45 Z2299 45),Z5831,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3009 43),(R Z7328 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z695 u16 16),Z4568,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5439 u90 90),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2508 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3237,Z7489,Z3237,Z3237⟩⟩,⟨⟨Z1005,(R (R Z5124 u78 78) u90 90),Z1005,Z1005⟩,⟨(R u104 Z1882 104),(R Z5638 u90 90),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2665,(R Z6930 u16 16),Z2665,Z2665⟩,⟨Z3570,(R (R Z7711 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3849,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1157 23),Z5216,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2201,(R (R Z5749 u29 29) u93 93),Z2201,Z2201⟩,⟨(R (R Z2864 u40 40) u64 64),Z7203,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z460 12),Z4364,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1403,Z5308,Z1403,Z1403⟩,⟨(R u109 Z2321 109),Z5856,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3054,(R Z7368 u16 16),Z3054,Z3054⟩⟩,⟨⟨Z774,Z4695,Z774,Z774⟩,⟨(R u92 Z1668 92),Z5478,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2525 49),Z6781,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3328,(R (R Z7566 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u92 Z1030 92),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z1966 u40 40),(R (R Z5655 u29 29) u93 93),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2712 113),Z6969,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3637,(R (R Z7816 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33182 ok33182)
