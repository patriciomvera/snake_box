import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s31228 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3473789) (lf 1044946172144058442) (lf 2113540)) (node (lf 131404458745999) (lf 7379481339386699038744) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 882794047717539862) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762365821102) (lf 1062927584633176078) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1216014782356914191) (lf 774708756708950046) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 3825655833) (lf 8043699236229295472668) (lf 3825655833) (lf 3825655833)) (node (lf 1745045) (lf 5460875831733246869512) (lf 1745045) (lf 1745045)) (node (lf 1711438235534458940) (lf 8560172037099036901396) (lf 1711438235534458940) (lf 1711438235534458940))) (node (node (lf 819742003801809042) (lf 1080962877555081268) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 17114325167) (lf 9150566932148176764958) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 8560172030501967134728) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 108856349081626) (lf 3424537) (lf 3424537))) (node (node (lf 1319069) (lf 7822104113566684741648) (lf 1319069) (lf 1319069)) (node (lf 128107668906183) (lf 9298113886230101524552) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621357445551554600) (lf 1062926485121548300) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3539273) (lf 111055640870950) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13745036271621) (lf 810737552788455440) (lf 13745036271621) (lf 13745036271621)) (node (lf 7583703057) (lf 9298239960631389061144) (lf 7583703057) (lf 7583703057)) (node (lf 8781587041621250719886) (lf 107762944606244) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132506789224625) (lf 8781559984283183562766) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 82209907429036952849072140) (lf 783718705078321192) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622809) (lf 7379454321087469649950) (lf 16711622809) (lf 16711622809)) (node (lf 14430036119) (lf 7231790284410349322248) (lf 14430036119) (lf 14430036119)) (node (lf 17114587327) (lf 891795194289274902) (lf 17114587327) (lf 17114587327))) (node (node (lf 7969822190145161576596) (lf 918836589504331834) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515697) (lf 8855364989270316662824) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 639588115450806284) (lf 6375989279) (lf 6375989279)) (node (lf 3522847) (lf 107760058925082) (lf 3522847) (lf 3522847))) (node (node (lf 31338833174565) (lf 7526983229984559317008) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033081294923) (lf 88519813136392) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 8781713105571002810380) (lf 16040960235) (lf 16040960235)) (node (lf 3359063) (lf 111058593857574) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9597722763) (lf 774708756306296856) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 6862945485923151052828) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 130849266090017) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 675621315885056020) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237139) (lf 819749701120606252) (lf 1237139) (lf 1237139)) (node (lf 4094009373) (lf 8043564129339985739806) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 74770146344968) (lf 16711885015) (lf 16711885015)) (node (lf 3293443) (lf 82471291240470) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280084) (lf 1144024267454660680) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14228750533) (lf 7600878309163263246382) (lf 14228750533) (lf 14228750533)) (node (lf 1056863) (lf 675616911664529420) (lf 1056863) (lf 1056863)) (node (lf 3244331) (lf 127550328455204) (lf 3244331) (lf 3244331))) (node (node (lf 163831125229612) (lf 7896026197850478526480) (lf 163831125229612) (lf 163831125229612)) (node (lf 59928551661581) (lf 88520081588236) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 7453160223793056235534) (lf 130307900154029) (lf 130307900154029)) (node (lf 3244397) (lf 1071965570347876402) (lf 3244397) (lf 3244397)))) (node (node (node (lf 112711552835723) (lf 756694358065217564) (lf 112711552835723) (lf 112711552835723)) (node (lf 34638307680295) (lf 7527091322972686172188) (lf 34638307680295) (lf 34638307680295)) (node (lf 14631469202) (lf 1071984265468428392) (lf 14631469202) (lf 14631469202)) (node (lf 17114833131) (lf 81371779596308) (lf 17114833131) (lf 17114833131))) (node (node (lf 954862087250813074) (lf 918829992434565166) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228341791) (lf 8043618172535514284062) (lf 4228341791) (lf 4228341791)) (node (lf 1827035) (lf 882780298319020040) (lf 1827035) (lf 1827035)) (node (lf 3244303) (lf 8781559988681230073878) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550798350) (lf 1117009266760155220) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 48933166964805) (lf 7896026217641687826484) (lf 48933166964805) (lf 48933166964805)) (node (lf 1712289) (lf 1044912086343516172) (lf 1712289) (lf 1712289)) (node (lf 3473729) (lf 909835981346619428) (lf 3473729) (lf 3473729))) (node (node (lf 129754989985965) (lf 6198817661073102192664) (lf 129754989985965) (lf 129754989985965)) (node (lf 8707854109071898132676) (lf 882794047180668942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648379043718479918) (lf 1044913185855143950) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3473779) (lf 8781560013969997512772) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 10872832138) (lf 3383707) (lf 1062977063327989864) (lf 10872832138)) (node (lf 1071961176731410574) (lf 6715425574329711493144) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439695047) (lf 82472030093334) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856946281) (lf 7453367389375915655182) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938927759) (lf 837759151492251678) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825541145) (lf 8043735265026314502172) (lf 3825541145) (lf 3825541145)) (node (lf 14295802005) (lf 639585917232857096) (lf 14295802005) (lf 14295802005)) (node (lf 2072813) (lf 8560181044298291658772) (lf 2072813) (lf 2072813))) (node (node (lf 1253401) (lf 837769597188259894) (lf 1253401) (lf 1253401)) (node (lf 466993) (lf 7379481348182792060968) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 7453376393276635529224) (lf 16980353229) (lf 16980353229)) (node (lf 3162395) (lf 107756703334426) (lf 3162395) (lf 3162395))) (node (node (lf 24741763391493) (lf 6715317483540607893520) (lf 24741763391493) (lf 24741763391493)) (node (lf 114912455598217) (lf 8855392031758801862734) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 7453367388276404027404) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260747) (lf 7919255590) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40134926082057) (lf 918823943845543952) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686383) (lf 6641539521041959993372) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 129749620129825) (lf 1712209) (lf 1712209)) (node (lf 9445818464106941382832) (lf 1044913186795225102) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 114908697059469) (lf 900812295390167080) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228341811) (lf 8855193846986918133790) (lf 4228341811) (lf 4228341811)) (node (lf 5973401685) (lf 8707529810309797806088) (lf 5973401685) (lf 5973401685)) (node (lf 1056889) (lf 82465922514966) (lf 1056889) (lf 1056889))) (node (node (lf 50029859676187) (lf 981886984287633466) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445588753034933305504) (lf 9298239969427482083368) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587355) (lf 8559928838321111941132) (lf 17114587355) (lf 17114587355)) (node (lf 3260709) (lf 108859570569242) (lf 3260709) (lf 3260709))) (node (node (lf 26940786647049) (lf 7379454313390888255504) (lf 26940786647049) (lf 26940786647049)) (node (lf 181425459019851) (lf 882794046778015752) (lf 181425459019851) (lf 181425459019851)) (node (lf 16040943819) (lf 666610812592488462) (lf 16040943819) (lf 16040943819)) (node (lf 3375457) (lf 1071986461069115430) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155085) (lf 837759151089598488) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 9297915703657241051164) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948557) (lf 891820489163980868) (lf 16174948557) (lf 16174948557)) (node (lf 66528440148023) (lf 882786895388688404) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46731190542357) (lf 927836092177694764) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107373) (lf 6862999530218191224862) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 1062924286098096136) (lf 14564368537) (lf 14564368537)) (node (lf 3449251) (lf 1044917583901769750) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489035404) (lf 981896879892283468) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 179226167279687) (lf 7600896323561772761134) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056857) (lf 675616917838544908) (lf 1056857) (lf 1056857)) (node (lf 3506479) (lf 107756703334436) (lf 3506479) (lf 3506479))) (node (node (lf 1417261) (lf 8855337954478412857360) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 909815644810723340) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 78067741704206) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244399) (lf 1071967769371164722) (lf 3244399) (lf 3244399)))) (node (node (node (lf 112711552966797) (lf 819744752848519196) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258007) (lf 7379535384781250838556) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544200349672429617172) (lf 5239505895649074839560) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980467899) (lf 1044916484390043668) (lf 16980467899) (lf 16980467899))) (node (node (lf 30238650343447) (lf 1080959579020197934) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341879) (lf 9371783745845017919518) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 1062924286098194440) (lf 6241869901) (lf 6241869901)) (node (lf 3440913) (lf 1062931983351250966) (lf 3440913) (lf 3440913))) (node (node (lf 122608365592719) (lf 1080981569252753494) (lf 122608365592719) (lf 122608365592719)) (node (lf 57729796874309) (lf 8855392018564662329398) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 76969169698828) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 108859570569252) (lf 3178821) (lf 3178821))) (node (node (lf 1062952877965025420) (lf 7600770210677578252312) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707854107422429315212) (lf 1062938032275816462) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058063) (lf 78068681326606) (lf 132507192058063) (lf 132507192058063)) (node (lf 3408249) (lf 1071964471373447236) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 3288719401) (lf 9150404799263056248856) (lf 3288719401) (lf 3288719401)) (node (lf 122609439694991) (lf 10804936730) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192107241) (lf 882783600209592334) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 783713206245908618) (lf 954852741804097566) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639145) (lf 9150566931048665137180) (lf 12416639145) (lf 12416639145)) (node (lf 65426780905495) (lf 8559928836122088685576) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 8781559987581718446100) (lf 2089087) (lf 2089087))) (node (node (lf 84628054252200188107194376) (lf 954863187500105782) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 7896026211044618059816) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 8707773004689676255240) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 129749620244506) (lf 3326235) (lf 3326235))) (node (node (lf 1315079681179164676) (lf 8043483056850111528976) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 128107132035209) (lf 88520216551438) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803241) (lf 882782500697964556) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457357) (lf 1062957271447273510) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92919001391241) (lf 981874338628845584) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653521) (lf 7600770212876601507868) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 8658010148) (lf 5436465169) (lf 5436465169)) (node (lf 16980582613) (lf 675621310382129172) (lf 16980582613) (lf 16980582613))) (node (node (lf 114908697043081) (lf 963862690173468712) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548349) (lf 7527046288075924013086) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 675614713446580232) (lf 5973385289) (lf 5973385289)) (node (lf 2105593) (lf 909809593067274262) (lf 2105593) (lf 2105593))) (node (node (lf 1270064574955225115) (lf 1144016570873266234) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 11953868503918762827780) (lf 8043564137036567134252) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14967038111) (lf 666609713080860684) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 127551268519962) (lf 3211559) (lf 3211559))) (node (node (lf 128105521160329) (lf 6862963493724590800912) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053955576194228362) (lf 1071945231127920648) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 68727060930605) (lf 7453151216593801478158) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490145) (lf 909834881834975282) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42333143965709) (lf 954852741401444376) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363464596172608667668) (lf 8043555121041219354652) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948497) (lf 107762945015876) (lf 16174948497) (lf 16174948497)) (node (lf 2039929) (lf 81366410887188) (lf 2039929) (lf 2039929))) (node (node (lf 10182981059645284720644) (lf 1080958479508570156) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685058205) (lf 7822239229252087496734) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 74770146426888) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7305793441184017317910) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 1144026466477916236) (lf 1302559) (lf 1302559)) (node (lf 127008023060679) (lf 8855337970971087274030) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827033) (lf 882782497342177292) (lf 1827033) (lf 1827033)) (node (lf 3424565) (lf 129749620244516) (lf 3424565) (lf 3424565))) (node (node (lf 3020201997) (lf 8855391997673941401616) (lf 3020201997) (lf 3020201997)) (node (lf 130306960629963) (lf 88520082243596) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135037413930401964) (lf 1044913185855062030) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3375473) (lf 127551268519986) (lf 3375473) (lf 3375473)))) (node (node (node (lf 918828892453707914) (lf 927831143905607708) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12752191671) (lf 8855274910680699322396) (lf 12752191671) (lf 12752191671)) (node (lf 14564368581) (lf 630578717978099720) (lf 14564368581) (lf 14564368581)) (node (lf 15772377275) (lf 891794094777843732) (lf 15772377275) (lf 15772377275))) (node (node (lf 1252030385236410391) (lf 819754099167117364) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819325111) (lf 7600977379558972555294) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 891787497708077064) (lf 8389369941) (lf 8389369941)) (node (lf 3178773) (lf 107756703219738) (lf 3178773) (lf 3178773))) (node (node (lf 999903581619609742) (lf 1080983768276009050) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 99135164195684672269221896) (lf 9371909859828724056118) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 1044912086343532556) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 1062977062656868388) (lf 3342661) (lf 3342661))) (node (node (lf 4228243495) (lf 9371657641756916432920) (lf 4228243495) (lf 4228243495)) (node (lf 61028197556295) (lf 88520618442772) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773485263) (lf 1044913185855160334) (lf 140203773485263) (lf 140203773485263)) (node (lf 3506553) (lf 909835984299442246) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 2483200005) (lf 734173610343907344) (lf 2483200005) (lf 2483200005)) (node (lf 3288702993) (lf 9298059816646293913624) (lf 3288702993) (lf 3288702993)) (node (lf 131405532684431) (lf 111061479538714) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191877809) (lf 8781541969884674048014) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 927837191354310794) (lf 1116982328389730334) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416622745) (lf 9372026939125384740892) (lf 12416622745) (lf 12416622745)) (node (lf 14564384919) (lf 666607513386516488) (lf 14564384919) (lf 14564384919)) (node (lf 14093889002892771967038) (lf 1071938083094380564) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 119307280507017) (lf 1116992774085738550) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548473) (lf 7600959370658021179432) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 1044909888260341768) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 909834881834975258) (lf 3490077) (lf 3490077))) (node (node (lf 161631833489447) (lf 6346391609265000529936) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560262138234951729288) (lf 725157614459142152) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621465768) (lf 891789699952721932) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3424597) (lf 1062958370958917670) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109961364504713) (lf 1144003925214478352) (lf 109961364504713) (lf 109961364504713)) (node (lf 3691421747) (lf 8855148809891132719132) (lf 3691421747) (lf 3691421747)) (node (lf 7583965257) (lf 130852689133606) (lf 7583965257) (lf 7583965257)) (node (lf 16913465556) (lf 7305586274501646270484) (lf 16913465556) (lf 16913465556))) (node (node (lf 7674638256168252850312) (lf 1134999476013858856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107771) (lf 7379481342685233922078) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 7453160220494521352200) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 882787994900414486) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 981894680869027912) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 7527091331768779194412) (lf 117111747322053) (lf 117111747322053)) (node (lf 9371950412022486253726) (lf 7305577262904345001996) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326247) (lf 3355754532) (lf 3326247) (lf 3326247))) (node (node (lf 127555698237576) (lf 7527055287578597376016) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132458688581) (lf 666609719321985036) (lf 51132458688581) (lf 51132458688581)) (node (lf 1639378441600868396) (lf 666610818095415310) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3211625) (lf 107760058925106) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9887652997286160605188) (lf 1116982327987077144) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1499191) (lf 7822203199355556839452) (lf 1499191) (lf 1499191)) (node (lf 14698586259) (lf 108862456643654) (lf 14698586259) (lf 14698586259)) (node (lf 16712016089) (lf 909808493555646484) (lf 16712016089) (lf 16712016089))) (node (node (lf 117110136316053) (lf 810743601377476654) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091037) (lf 7379535385880762466334) (lf 16980091037) (lf 16980091037)) (node (lf 14832853195) (lf 1044909887320260616) (lf 14832853195) (lf 14832853195)) (node (lf 3244301) (lf 8707754997987748134934) (lf 3244301) (lf 3244301))) (node (node (lf 34636696870927) (lf 1135020366734786638) (lf 34636696870927) (lf 34636696870927)) (node (lf 126458200129735) (lf 9298086850338686091310) (lf 126458200129735) (lf 126458200129735)) (node (lf 1810641) (lf 76969169682444) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 909834881834975268) (lf 3350935) (lf 3350935))) (node (node (lf 59926403915789) (lf 6862891440528599253016) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 88520215707662) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 78068681310222) (lf 69826572574767) (lf 69826572574767)) (node (lf 3482023) (lf 7453376426261984362564) (lf 3482023) (lf 3482023)))) (node (node (node (lf 43432789811215) (lf 1080953531236483100) (lf 43432789811215) (lf 43432789811215)) (node (lf 12752183446) (lf 7896107269240841109532) (lf 12752183446) (lf 12752183446)) (node (lf 1810645) (lf 8559919828922833928200) (lf 1810645) (lf 1810645)) (node (lf 138554170359994) (lf 1071938082557018132) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 100615985504407) (lf 927840490224205876) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292335) (lf 8855392005370522796062) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 1071931485487251464) (lf 8389369885) (lf 8389369885)) (node (lf 3293463) (lf 130849265975322) (lf 3293463) (lf 3293463))) (node (node (lf 270365) (lf 1144050655733727352) (lf 270365) (lf 270365)) (node (lf 128106595147973) (lf 9150566947541339553850) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 882782497342373900) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 129750291808292) (lf 3293511) (lf 3293511))) (node (node (lf 7449468943) (lf 7895963151853741735960) (lf 7449468943) (lf 7449468943)) (node (lf 100949364644900102929465358) (lf 891801246838079508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773255855) (lf 882783596854001678) (lf 140203773255855) (lf 140203773255855)) (node (lf 3375485) (lf 8781713137456840015942) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 1204363) (lf 3506557) (lf 8781713139655863271498) (lf 1204363)) (node (lf 104465417232526) (lf 7600842268271616311320) (lf 104465417232526) (lf 104465417232526)) (node (lf 131405666967751) (lf 909815645481811990) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762097385646) (lf 1071934784022134798) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1216014783430656015) (lf 783715955963707422) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639543) (lf 9298077833243826683932) (lf 8120639543) (lf 8120639543)) (node (lf 14564368581) (lf 5534662808028219293704) (lf 14564368581) (lf 14564368581)) (node (lf 1711438235534327868) (lf 8781532965983954173972) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 963857191877664914) (lf 1116991674574110772) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 17114325151) (lf 9298140884738121613342) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 8707745983091911983112) (lf 14832804045) (lf 14832804045)) (node (lf 3473689) (lf 129749620146202) (lf 3473689) (lf 3473689))) (node (node (lf 1319065) (lf 7895891089861657165840) (lf 1319065) (lf 1319065)) (node (lf 119310502125705) (lf 9298122893429356281928) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361843598065704) (lf 1071933684510507020) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3162443) (lf 127550328553510) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541666230281) (lf 819744752043212816) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702701) (lf 9372062965723380514840) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297806) (lf 108862456250404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107210014928) (lf 909805197973864462) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 82209907429036952849072136) (lf 810740302842593320) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9150418326558640242840) (lf 7822176178857304195102) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122609976533143) (lf 7305577260705321746440) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061708313116862) (lf 1062931982679490582) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 7969822190145161576584) (lf 927843788759089210) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515681) (lf 9298086847040151207976) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 639588116256112652) (lf 8523603999) (lf 8523603999)) (node (lf 3178789) (lf 1044943972181000218) (lf 3178789) (lf 3178789))) (node (node (lf 22542605918217) (lf 7895918111459421437968) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360290627659) (lf 88519813152776) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1941739) (lf 1062926485793112076) (lf 1941739) (lf 1941739)) (node (lf 3424599) (lf 1062977062656868390) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624254603) (lf 783715955561054232) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 7600815248872875294748) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948559) (lf 130852689133618) (lf 16174948559) (lf 16174948559)) (node (lf 8121147447) (lf 81366276587540) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 837764099630121004) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 8855220868584682405918) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 882780298318921736) (lf 14564384921) (lf 14564384921)) (node (lf 3318163) (lf 882787994900512790) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280076) (lf 927853684363739212) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 7822239238048180518958) (lf 1630279) (lf 1630279)) (node (lf 778273) (lf 675616912335618060) (lf 778273) (lf 778273)) (node (lf 3260715) (lf 129749620146212) (lf 3260715) (lf 3260715))) (node (node (lf 19998818348) (lf 8043618164838932889616) (lf 19998818348) (lf 19998818348)) (node (lf 100344827939109294114897932) (lf 88520081686540) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091597) (lf 8559964868217642598414) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309933) (lf 108859570569266) (lf 3309933) (lf 3309933)))) (node (node (node (lf 95118293082253) (lf 774708756574732316) (lf 95118293082253) (lf 95118293082253)) (node (lf 65425170161715) (lf 7896026204447548293148) (lf 65425170161715) (lf 65425170161715)) (node (lf 14631485586) (lf 127551268519969) (lf 14631485586) (lf 14631485586)) (node (lf 17114833115) (lf 81367216209940) (lf 17114833115) (lf 17114833115))) (node (node (lf 954862087519248530) (lf 927837191689322542) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8523341883) (lf 8855274911780210950174) (lf 8523341883) (lf 8523341883)) (node (lf 14967070923) (lf 891787497707978760) (lf 14967070923) (lf 14967070923)) (node (lf 3293455) (lf 909809596020375574) (lf 3293455) (lf 3293455))) (node (node (lf 86441664369572614550765582) (lf 1135023665269669972) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259987013) (lf 8043618184630142189620) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445732885817342951584) (lf 1062926485121433612) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506497) (lf 1044943972181000228) (lf 3506497) (lf 3506497))) (node (node (lf 129754184654988) (lf 6420178589958019465240) (lf 129754184654988) (lf 129754184654988)) (node (lf 8117504253868195217548) (lf 891801246435426318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648386740299874350) (lf 1062927584633061390) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3539315) (lf 909834884787814468) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 872488965) (lf 3408255) (lf 1071984262582747240) (lf 872488965)) (node (lf 130854635823246) (lf 7896017195049270280216) (lf 130854635823246) (lf 130854635823246)) (node (lf 131405532717255) (lf 10804822042) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225898279995991998988336) (lf 8560172033800502018062) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 113810124972175) (lf 900809546275553310) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639529) (lf 8855392004271011168284) (lf 8120639529) (lf 8120639529)) (node (lf 1761367) (lf 7231763262812585050120) (lf 1761367) (lf 1761367)) (node (lf 2072797) (lf 8781541973183208931348) (lf 2072797) (lf 2072797))) (node (node (lf 13745439023113) (lf 900819991971561526) (lf 13745439023113) (lf 13745439023113)) (node (lf 1056825) (lf 7600842277067709333544) (lf 1056825) (lf 1056825)) (node (lf 14832738461) (lf 8560181037701221892104) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 108856349179930) (lf 3244315) (lf 3244315))) (node (node (lf 29140078338053) (lf 6862891436130552741904) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107668906181) (lf 9298239990318203011150) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915945) (lf 8560172032700990390284) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293515) (lf 891820483057057830) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740061028098951421956) (lf 927831143100301328) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11879686313) (lf 6715326497336932417564) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 130852689133604) (lf 5436465229) (lf 5436465229)) (node (lf 9445818463007429755056) (lf 8781713106670514438158) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 97316511015049) (lf 918826693899681832) (lf 97316511015049) (lf 97316511015049)) (node (lf 3959840795) (lf 9297915704756752678942) (lf 3959840795) (lf 3959840795)) (node (lf 5973401673) (lf 8781316786604770230280) (lf 5973401673) (lf 5973401673)) (node (lf 1056881) (lf 82466727821334) (lf 1056881) (lf 1056881))) (node (node (lf 50031738724379) (lf 1080966176089964602) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 9372080988917983051816) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 8707502790911056789516) (lf 14967070879) (lf 14967070879)) (node (lf 3309861) (lf 1062960569982205978) (lf 3309861) (lf 3309861))) (node (node (lf 57727112224777) (lf 7600815242275805528080) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 891801246032773128) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925323) (lf 666610813532012558) (lf 1925323) (lf 1925323)) (node (lf 3408225) (lf 129750291808294) (lf 3408225) (lf 3408225)))) (node (node (node (lf 15944059559941) (lf 900809545872900120) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538661720085) (lf 6420241642551826022428) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432081) (lf 909834887673495620) (lf 14027432081) (lf 14027432081)) (node (lf 8523800631) (lf 891794094777647124) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 954857689941966892) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107357) (lf 7896017198347805163550) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 1071931485487054856) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 1062931982679687190) (lf 3482023) (lf 3482023))) (node (node (lf 990895282853224596) (lf 1080976071694614604) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 179226167328839) (lf 8043618181331607306286) (lf 179226167328839) (lf 179226167328839)) (node (lf 729121) (lf 76968230076428) (lf 729121) (lf 729121)) (node (lf 3277107) (lf 108856349179940) (lf 3277107) (lf 3277107))) (node (node (lf 3288703013) (lf 9298059812248247402512) (lf 3288703013) (lf 3288703013)) (node (lf 121509793849541) (lf 1044923633632083980) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135039063399416012) (lf 78068681228302) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3285391) (lf 111058593857586) (lf 3285391) (lf 3285391)))) (node (node (node (lf 774704907479523466) (lf 837759151358033948) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65424633159703) (lf 7527109337371195686940) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531274456747122708) (lf 5460866824533992112136) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 16980336827) (lf 1071938082556919828) (lf 16980336827) (lf 16980336827))) (node (node (lf 47830836387863) (lf 1116988376039227438) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243487) (lf 7600959365160463040542) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 1071931485487153160) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 1071939182606008342) (lf 3457297) (lf 3457297))) (node (node (lf 855771900802154638) (lf 1117010366271782998) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 57730333745221) (lf 9298113876334496874550) (lf 57730333745221) (lf 57730333745221)) (node (lf 15705358498) (lf 882782497342275596) (lf 15705358498) (lf 15705358498)) (node (lf 3195205) (lf 1062960569982205988) (lf 3195205) (lf 3195205))) (node (node (lf 1433647) (lf 7895918115857467949080) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1071934784021995534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735759) (lf 882783596853903374) (lf 140203907735759) (lf 140203907735759)) (node (lf 3424633) (lf 8560199086184591867974) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 3288719377) (lf 9371765728147973521432) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717199) (lf 8657453082) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107217) (lf 7453376396575170412558) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 927828394321764490) (lf 963859941058854942) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416639129) (lf 9298140883638609985564) (lf 12416639129) (lf 12416639129)) (node (lf 12617996333166656798742) (lf 8707502788712033533960) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 14093889002893308969054) (lf 909808496508747796) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 84122774184073) (lf 963870386754863158) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564857) (lf 8855256902879259574312) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 909801899438981128) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 130849266090010) (lf 3391773) (lf 3391773))) (node (node (lf 1315079681447600132) (lf 8855139796094808195088) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8560262142083443769540) (lf 88520619204628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 7453376395475658784780) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359055) (lf 1071964470836232230) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110512261177481) (lf 1080953530431176720) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686377) (lf 7822131141761518780444) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 107762944606246) (lf 5436448841) (lf 5436448841)) (node (lf 16980582581) (lf 675621310516346900) (lf 16980582581) (lf 16980582581))) (node (node (lf 114910844559497) (lf 981877088682983464) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094124085) (lf 8043555122140730982430) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 675614714251886600) (lf 8120901717) (lf 8120901717)) (node (lf 2105585) (lf 1044917583901655062) (lf 2105585) (lf 2105585))) (node (node (lf 1270064576834273307) (lf 918844286085726280) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1459208065542299652) (lf 8855220876281263800364) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 17114587343) (lf 666609713215078412) (lf 17114587343) (lf 17114587343)) (node (lf 3227943) (lf 1071986461069115418) (lf 3227943) (lf 3227943))) (node (node (lf 101166882300040) (lf 7600833256674315042832) (lf 101166882300040) (lf 101166882300040)) (node (lf 1053962173263995018) (lf 88519813808136) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 62129722466349) (lf 8559955861018387841038) (lf 62129722466349) (lf 62129722466349)) (node (lf 3514795) (lf 1044942872669356082) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217707533) (lf 963859940656201752) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622741) (lf 6862972507520915324956) (lf 12416622741) (lf 12416622741)) (node (lf 8855378520966094717072) (lf 909835987185123398) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13872528070710259286072) (lf 81367216193556) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10182981059645553156100) (lf 1116987276527599660) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091061) (lf 8855256897381701435422) (lf 16980091061) (lf 16980091061)) (node (lf 51133398212635) (lf 882780298319003656) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 7453367393773962166294) (lf 3178761) (lf 3178761))) (node (node (lf 17044242358287) (lf 963883580894396494) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023109831) (lf 9298059828740921819182) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827025) (lf 1062926485121351692) (lf 1827025) (lf 1827025)) (node (lf 3359031) (lf 130849266090020) (lf 3359031) (lf 3359031))) (node (node (lf 7315234853) (lf 9298113855443775946768) (lf 7315234853) (lf 7315234853)) (node (lf 121509793849485) (lf 675618011645919246) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399170220) (lf 1071934784021938190) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3408241) (lf 1071986461069115442) (lf 3408241) (lf 3408241)))) (node (node (node (lf 918828892453732493) (lf 954852741669879836) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 104465954168982) (lf 9150422815860589019164) (lf 104465954168982) (lf 104465954168982)) (node (lf 1777877) (lf 7231754255613330292744) (lf 1777877) (lf 1777877)) (node (lf 139654890078426) (lf 909808493555761172) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 1252047977422454807) (lf 837768497676632116) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325103) (lf 8043699237328807100446) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 909801896485994504) (lf 6241820701) (lf 6241820701)) (node (lf 3277077) (lf 108856349065242) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627843072142) (lf 1117024659922944112) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877768) (lf 8043699252721969889338) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 130857454854342) (lf 1062926485121449996) (lf 130857454854342) (lf 130857454854342)) (node (lf 3162439) (lf 1071984262045827108) (lf 3162439) (lf 3162439))) (node (node (lf 3154436111) (lf 6420223625954293252120) (lf 3154436111) (lf 3154436111)) (node (lf 43435743043599) (lf 141297176576020) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773485231) (lf 1062927584633077774) (lf 140203773485231) (lf 140203773485231)) (node (lf 3539321) (lf 8707908146763358076998) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 4630683653) (lf 756694357259911184) (lf 4630683653) (lf 4630683653)) (node (lf 7583703085) (lf 7896134288639582126104) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491791) (lf 129753177489434) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507057856721) (lf 891790799464349710) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187857) (lf 1134996726899245086) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 9372080982320913285148) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 666607514057605128) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457138711701987074490430) (lf 82465922433046) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 101715094446217) (lf 1135007172595253302) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548465) (lf 8855337967672552390696) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 5460875833932270125068) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 1044942872669356058) (lf 3359007) (lf 3359007))) (node (node (lf 161631833538599) (lf 6715326490739862650896) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262142083443769480) (lf 725160912994074632) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110232232) (lf 8707773006888699510796) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473749) (lf 1071965570347876390) (lf 3473749) (lf 3473749)))) (node (node (node (lf 109962438246537) (lf 734172511369134104) (lf 109962438246537) (lf 109962438246537)) (node (lf 3959857203) (lf 9150296715071022415900) (lf 3959857203) (lf 3959857203)) (node (lf 5436416017) (lf 107756703334433) (lf 5436416017) (lf 5436416017)) (node (lf 16913465524) (lf 7453160227091591118868) (lf 16913465524) (lf 16913465524))) (node (node (lf 7674638256168252833928) (lf 1144006675268616232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074925) (lf 7600842271570151194654) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 8559964864919107715080) (lf 8120901657) (lf 8120901657)) (node (lf 3252619) (lf 909809593067290646) (lf 3252619) (lf 3252619))) (node (node (lf 51129237069845) (lf 1080973872671359048) (lf 51129237069845) (lf 51129237069845)) (node (lf 116561924391109) (lf 7527109346167288709164) (lf 116561924391109) (lf 116561924391109)) (node (lf 778333) (lf 8559955859918876213260) (lf 778333) (lf 778333)) (node (lf 3522857) (lf 107756703236132) (lf 3522857) (lf 3522857))) (node (node (lf 1044936280432255112) (lf 7600842263873569800208) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 59928551710789) (lf 88520081489932) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639371844329504812) (lf 675618011176157198) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3309929) (lf 909835981346619442) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9887797121270329483268) (lf 1134996726496591896) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339772796967) (lf 9297942725255005323292) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698602643) (lf 1044946175029739594) (lf 14698602643) (lf 14698602643)) (node (lf 16712016057) (lf 1044916484390027284) (lf 16712016057) (lf 16712016057))) (node (node (lf 117110136348821) (lf 819750800632234030) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 7527109338470707314718) (lf 1564735) (lf 1564735)) (node (lf 1810651) (lf 1071931485487136776) (lf 1810651) (lf 1810651)) (node (lf 3293453) (lf 8781541974282720559126) (lf 3293453) (lf 3293453))) (node (node (lf 52228882915343) (lf 1144027565989544014) (lf 52228882915343) (lf 52228882915343)) (node (lf 126458200178887) (lf 9298113871936450363438) (lf 126458200178887) (lf 126458200178887)) (node (lf 1810593) (lf 882782497342259212) (lf 1810593) (lf 1810593)) (node (lf 3375425) (lf 1044942872669356068) (lf 3375425) (lf 3375425))) (node (node (lf 130304007577741) (lf 7895909108658213191704) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 88520215789582) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856700463) (lf 882783596853886990) (lf 62129856700463) (lf 62129856700463)) (node (lf 3506545) (lf 8560181070686570725444) (lf 3506545) (lf 3506545)))) (node (node (node (lf 43433863553039) (lf 1134996726765027356) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515577) (lf 8043681221830785957916) (lf 1515577) (lf 1515577)) (node (lf 14832803989) (lf 8707493781512778776584) (lf 14832803989) (lf 14832803989)) (node (lf 139653681987770) (lf 81371779710996) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 118208171548823) (lf 954862087988478004) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292319) (lf 8855401012569777553438) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 74774709944328) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 7919140890) (lf 3326231) (lf 3326231))) (node (node (lf 270361) (lf 1144052854756982908) (lf 270361) (lf 270361)) (node (lf 110514274869385) (lf 9298140900131284402234) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 891789696731332620) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342663) (lf 130849803452452) (lf 3342663) (lf 3342663))) (node (node (lf 61026049777679) (lf 8855193843688383250456) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 909815645347594260) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762366017742) (lf 891790796242960398) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3391869) (lf 1062958371630317638) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 1335435) (lf 3539325) (lf 1062960570653573194) (lf 1335435)) (node (lf 130854635831471) (lf 7822203197156533583896) (lf 130854635831471) (lf 130854635831471)) (node (lf 114912858267791) (lf 82471291199510) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372022478413690945710) (lf 78073244827662) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1216014783430770703) (lf 810737553727979550) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639449) (lf 7822347314543632957468) (lf 3825639449) (lf 3825639449)) (node (lf 14564368533) (lf 639585916293333000) (lf 14564368533) (lf 14564368533)) (node (lf 14020102025498287898684) (lf 882786898744475668) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 963870386017198226) (lf 1135006073083625524) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9371806279240076607646) (lf 9371927861033094037534) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353237) (lf 8781532959386884407304) (lf 16980353237) (lf 16980353237)) (node (lf 3490073) (lf 130849265991706) (lf 3490073) (lf 3490073))) (node (node (lf 1319057) (lf 5829873768000938803216) (lf 1319057) (lf 1319057)) (node (lf 128106595147913) (lf 9298239987019668127816) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 76973733199884) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195211) (lf 129749620244518) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40133852274697) (lf 837759150552727568) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702697) (lf 6346391615862070296604) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 111061479538724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445818464107210014896) (lf 8707908115977032499214) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 82209907429036952849055752) (lf 819747502097350696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 7895963155152276619294) (lf 1531963) (lf 1531963)) (node (lf 999917878962077846) (lf 7453151213295266594824) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1056895) (lf 1071939182068449302) (lf 1056895) (lf 1056895))) (node (node (lf 7969822190145161560200) (lf 954865386523361338) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2105529) (lf 8855392010868080934952) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 7231763265011608305676) (lf 14967070935) (lf 14967070935)) (node (lf 3195173) (lf 1062958370958917658) (lf 3195173) (lf 3195173))) (node (node (lf 57727112241189) (lf 8043492064049366286352) (lf 57727112241189) (lf 57727112241189)) (node (lf 181424653697099) (lf 74775448043528) (lf 181424653697099) (lf 181424653697099)) (node (lf 15906726091) (lf 1071933685047869452) (lf 15906726091) (lf 15906726091)) (node (lf 3539291) (lf 1071984262045827110) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13624270987) (lf 810737553325326360) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834789) (lf 7822176177757792567324) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448465) (lf 7919255585) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511255) (lf 81366410805268) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15944596496389) (lf 900814494413422636) (lf 15944596496389) (lf 15944596496389)) (node (lf 8389107741) (lf 9150368773764572102686) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 891787497707880456) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 891795194289471510) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736230924) (lf 954875282128011340) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 7896026214343152943150) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 675616913275142156) (lf 761945) (lf 761945)) (node (lf 3309867) (lf 130849265991716) (lf 3309867) (lf 3309867))) (node (node (lf 19998916652) (lf 7600959357463881646096) (lf 19998916652) (lf 19998916652)) (node (lf 114912724082885) (lf 882794047046451212) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091565) (lf 8707538820807587446798) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342701) (lf 1044946171204288562) (lf 3342701) (lf 3342701)))) (node (node (node (lf 112710479126669) (lf 783715955829489692) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 8855256896282189807644) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 127554154315880) (lf 1744981) (lf 1744981)) (node (lf 17114833083) (lf 882786895388786708) (lf 17114833083) (lf 17114833083))) (node (node (lf 954862087519273109) (lf 954858789453594670) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 4228309039) (lf 9150422816960100646942) (lf 4228309039) (lf 4228309039)) (node (lf 1794251) (lf 909801896485896200) (lf 1794251) (lf 1794251)) (node (lf 3375377) (lf 1044917584841736214) (lf 3375377) (lf 3375377))) (node (node (lf 105014031999119) (lf 1144030864524427348) (lf 105014031999119) (lf 105014031999119)) (node (lf 40136939708425) (lf 8043618185729653817398) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 1071933684510392332) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 1062958370958917668) (lf 3522881) (lf 3522881))) (node (node (lf 1062952877965025420) (lf 6641539518842936737816) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707800064226900869260) (lf 909815644944941070) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090799) (lf 1071934784022020110) (lf 132507192090799) (lf 132507192090799)) (node (lf 3252619) (lf 1044942873609175108) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1409359877) (lf 3441023) (lf 1071986461606002796) (lf 1409359877)) (node (lf 1450033) (lf 7896026202248525037592) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 10804838426) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991730552880) (lf 8707745986390446866446) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113811198713999) (lf 918823944785068062) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639513) (lf 9298113862040845713436) (lf 8120639513) (lf 8120639513)) (node (lf 48934106488855) (lf 7305550239107557474312) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072765) (lf 891794097999233044) (lf 2072765) (lf 2072765))) (node (node (lf 84628054252200188107210772) (lf 918834390481076278) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1056817) (lf 7822203205952626606120) (lf 1056817) (lf 1056817)) (node (lf 16980353181) (lf 891787500929466376) (lf 16980353181) (lf 16980353181)) (node (lf 3277083) (lf 111055640870938) (lf 3277083) (lf 3277083))) (node (node (lf 1315079681447624741) (lf 7600761199080276983824) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119310502109321) (lf 9298239993616737894484) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608430249) (lf 8707745985290935238668) (lf 128108608430249) (lf 128108608430249)) (node (lf 3342667) (lf 909834881834975270) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205152083120300036) (lf 954852740864573456) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11879686289) (lf 6862900449926877265948) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 7919140897) (lf 5436465225) (lf 5436465225)) (node (lf 974899) (lf 1062927585304739854) (lf 974899) (lf 974899))) (node (node (lf 114908697059465) (lf 927833893154439208) (lf 114908697059465) (lf 114908697059465)) (node (lf 11584834534455804051482) (lf 6420241643651337650206) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8120901719) (lf 666607519560531976) (lf 8120901719) (lf 8120901719)) (node (lf 2105599) (lf 882787994900398102) (lf 2105599) (lf 2105599))) (node (node (lf 50031738740763) (lf 1116994973108994106) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 7527055302971760164908) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 8781289767206029213708) (lf 14967038159) (lf 14967038159)) (node (lf 3326245) (lf 111058593857562) (lf 3326245) (lf 3326245))) (node (node (lf 89464347826477860678582280) (lf 8855193839290336739344) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1053962173398221003) (lf 909815644542287880) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1941613) (lf 7231790287708884205582) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 130849803452454) (lf 3440993) (lf 3440993)))) (node (node (node (lf 42332338626565) (lf 918823944382414872) (lf 42332338626565) (lf 42332338626565)) (node (lf 11363464596172608782372) (lf 6862963500321660567580) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16174948553) (lf 1062957275004371012) (lf 16174948553) (lf 16174948553)) (node (lf 7986667575) (lf 1071938082556821524) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509573) (lf 963864889196724268) (lf 46731190509573) (lf 46731190509573)) (node (lf 16980091067) (lf 8043591150937750011934) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 74774709747720) (lf 14564270233) (lf 14564270233)) (node (lf 3514795) (lf 1071939182068645910) (lf 3514795) (lf 3514795))) (node (node (lf 990895282853224588) (lf 1117004868713644108) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 118211393167559) (lf 7600959373956556062766) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 76968364294156) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309875) (lf 111055640870948) (lf 3309875) (lf 3309875))) (node (node (lf 7315267629) (lf 7600977371862391160848) (lf 7315267629) (lf 7315267629)) (node (lf 130305886871749) (lf 1062926485121409036) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399415980) (lf 882783596853805070) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3309935) (lf 1062977062656868402) (lf 3309935) (lf 3309935)))) (node (node (node (lf 918820095555379338) (lf 900809546141335580) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93696104730989123407757334) (lf 7822257242551085383708) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1531274456545656852) (lf 630578717038575624) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 17114685659) (lf 81371779612692) (lf 17114685659) (lf 17114685659))) (node (node (lf 47832447000599) (lf 1135002774548742190) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341871) (lf 8043681222930297585694) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 74774709846024) (lf 6241869853) (lf 6241869853)) (node (lf 3490065) (lf 2550431770) (lf 3490065) (lf 3490065))) (node (node (lf 999887088878010510) (lf 1135024764781297750) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 57729259970569) (lf 8855401025763917086774) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 891789696731234316) (lf 16040927463) (lf 16040927463)) (node (lf 3227973) (lf 1071967769371164708) (lf 3227973) (lf 3227973))) (node (node (lf 3288719399) (lf 8043492068447412797464) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 1071945231530573838) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 891790796242862094) (lf 140203907735727) (lf 140203907735727)) (node (lf 3449251) (lf 8707773038774536716358) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 2483134469) (lf 734170311808974864) (lf 2483134469) (lf 2483134469)) (node (lf 7583703087) (lf 8043618169236979400728) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491847) (lf 107762944606234) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192107185) (lf 8560181040999756775438) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 927837190414786698) (lf 981874339568369694) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622839) (lf 9371927859933582409756) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856315822102) (lf 8781289765007005958152) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 14093889002893308969022) (lf 8781695095570539806740) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 119307280507029) (lf 981884785264377910) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564849) (lf 9297978760649094119464) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 8707908112678497615880) (lf 8523604059) (lf 8523604059)) (node (lf 3440925) (lf 7919255578) (lf 3440925) (lf 3440925))) (node (node (lf 30239724216359) (lf 9297861653864642740240) (lf 30239724216359) (lf 30239724216359)) (node (lf 7969930299079227113608) (lf 725156514947497992) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835670185) (lf 8707754992490189996044) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457359) (lf 107760058925094) (lf 3457359) (lf 3457359)))) (node (node (node (lf 110512261243017) (lf 1116982327450206224) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686353) (lf 7895918118056491204636) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 111061479538726) (lf 7583965261) (lf 7583965261)) (node (lf 16711852213) (lf 675621311321653268) (lf 16711852213) (lf 16711852213))) (node (node (lf 7674566190327676371080) (lf 1080956280485314600) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124077) (lf 6715398556030482104350) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 7231799291609604079624) (lf 5973385241) (lf 5973385241)) (node (lf 3162371) (lf 82471291224086) (lf 3162371) (lf 3162371))) (node (node (lf 1270064576834289691) (lf 927851485340483656) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1459212463588810756) (lf 9371729710346070769708) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14966972575) (lf 666609714020384780) (lf 14966972575) (lf 14966972575)) (node (lf 3260711) (lf 129750291808282) (lf 3260711) (lf 3260711))) (node (node (lf 127555698294953) (lf 6715398548333900709904) (lf 127555698294953) (lf 127555698294953)) (node (lf 1053962173398212746) (lf 725157614727577612) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 68726792233005) (lf 8707529813608332689422) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539297) (lf 1062957271447273522) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42333143932933) (lf 981874339165716504) (lf 42333143932933) (lf 42333143932933)) (node (lf 12685058197) (lf 7527055294175667142684) (lf 12685058197) (lf 12685058197)) (node (lf 14698602709) (lf 1044943976006484038) (lf 14698602709) (lf 14698602709)) (node (lf 113643749955258445145505848) (lf 882786895388770324) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 99516339658901) (lf 1135001675037114412) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992669) (lf 9150404802561591132190) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 891787497707962376) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 882787998256103446) (lf 3211529) (lf 3211529))) (node (node (lf 34636696870935) (lf 1080977171206242382) (lf 34636696870935) (lf 34636696870935)) (node (lf 117661570236615) (lf 8855364992568851546158) (lf 117661570236615) (lf 117661570236615)) (node (lf 1826977) (lf 76973733003276) (lf 1826977) (lf 1826977)) (node (lf 3359035) (lf 7919255588) (lf 3359035) (lf 3359035))) (node (node (lf 7315365933) (lf 9298239956233342550032) (lf 7315365933) (lf 7315365933)) (node (lf 130305886871693) (lf 725162012908371982) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 78073244631054) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 129750291808306) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1171471) (lf 963859940924637212) (lf 1171471) (lf 1171471)) (node (lf 12349530262) (lf 9297996768450533867548) (lf 12349530262) (lf 12349530262)) (node (lf 14564368533) (lf 7305541231908302716936) (lf 14564368533) (lf 14564368533)) (node (lf 139654890078394) (lf 1044916484390141972) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 1252047979033067543) (lf 900818892459933748) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325087) (lf 8043708244528061857822) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 1044909887320375304) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 111055640756250) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 1135039058432458864) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 8043735281518988918842) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1071933684510408716) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 127551268519972) (lf 3211591) (lf 3211591))) (node (node (lf 7449468967) (lf 6715371531134182948888) (lf 7449468967) (lf 7449468967)) (node (lf 61028197556239) (lf 88520618459156) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452495) (lf 1071934784022036494) (lf 140203773452495) (lf 140203773452495)) (node (lf 3187075) (lf 8781695123058330501190) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 4630814725) (lf 774708755769425936) (lf 4630814725) (lf 4630814725)) (node (lf 3288670225) (lf 8855401009271242670104) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297862) (lf 10805493786) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057856689) (lf 8560199055398266290190) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9346855575561) (lf 1144003926154002462) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416524441) (lf 6420223629252828135454) (lf 12416524441) (lf 12416524441)) (node (lf 14967038151) (lf 666607514191822856) (lf 14967038151) (lf 14967038151)) (node (lf 17114718431) (lf 82466727739414) (lf 17114718431) (lf 17114718431))) (node (node (lf 6789122479188201341064) (lf 1144014371850010678) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548449) (lf 9298059825442386935848) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 639588114645499916) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 1062957271447273498) (lf 3440927) (lf 3440927))) (node (node (lf 1384489) (lf 6862900443329807499280) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 666607520298729480) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117020816129196200) (lf 8707908114877520871436) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3490133) (lf 108859570569254) (lf 3490133) (lf 3490133)))) (node (node (node (lf 109962438312073) (lf 734173610880778264) (lf 109962438312073) (lf 109962438312073)) (node (lf 3959873587) (lf 9297870667660967264284) (lf 3959873587) (lf 3959873587)) (node (lf 7583965201) (lf 107762944606258) (lf 7583965201) (lf 7583965201)) (node (lf 16644735156) (lf 8559964871516177481748) (lf 16644735156) (lf 16644735156))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 10134659219) (lf 10134659219)) (node (lf 4094074909) (lf 7822203200455068467230) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 8707538817509052563464) (lf 14564384981) (lf 14564384981)) (node (lf 3260675) (lf 1044917583901671446) (lf 3260675) (lf 3260675))) (node (node (lf 33537051025421) (lf 1117002669690388552) (lf 33537051025421) (lf 33537051025421)) (node (lf 13691846853) (lf 8043618180232095678508) (lf 13691846853) (lf 13691846853)) (node (lf 778329) (lf 8707529812508821061644) (lf 778329) (lf 778329)) (node (lf 3162411) (lf 108856349081636) (lf 3162411) (lf 3162411))) (node (node (lf 1044936280432255112) (lf 7822203192758487072784) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 42336231399437) (lf 76968230133772) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441399271468) (lf 675618012786769934) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3342697) (lf 1044943972181000242) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9887797121271134789636) (lf 1144003925751349272) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 31339772698647) (lf 6862999529118679597084) (lf 31339772698647) (lf 31339772698647)) (node (lf 14631485652) (lf 1062960573539254346) (lf 14631485652) (lf 14631485652)) (node (lf 16711884985) (lf 1062930883167944724) (lf 16711884985) (lf 16711884985))) (node (node (lf 810733705035423890) (lf 837765199141748782) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228341815) (lf 7600896314765679738910) (lf 4228341815) (lf 4228341815)) (node (lf 14832853195) (lf 74774709829640) (lf 14832853195) (lf 14832853195)) (node (lf 3326221) (lf 891795197510860822) (lf 3326221) (lf 3326221))) (node (node (lf 52231030431771) (lf 963886879429279828) (lf 52231030431771) (lf 52231030431771)) (node (lf 1646665) (lf 9298239972726016966702) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 891789696731217932) (lf 1777873) (lf 1777873)) (node (lf 3408193) (lf 1062957271447273508) (lf 3408193) (lf 3408193))) (node (node (lf 130304812884109) (lf 8043483061248158040088) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 88520215805966) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 891790796242845710) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539313) (lf 8781541999571487998020) (lf 3539313) (lf 3539313)))) (node (node (node (lf 43433863667727) (lf 1144003926019784732) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655861) (lf 8855337961075482624028) (lf 3825655861) (lf 3825655861)) (node (lf 1745093) (lf 8781280757807751200776) (lf 1745093) (lf 1745093)) (node (lf 2072701) (lf 7305793440084505690132) (lf 2072701) (lf 2072701))) (node (node (lf 118209782161559) (lf 963869287243235380) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325175) (lf 9371909846634584522782) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 7305793433487435923464) (lf 14832853197) (lf 14832853197)) (node (lf 3375385) (lf 3355754522) (lf 3375385) (lf 3375385))) (node (node (lf 270353) (lf 5829855753602429288464) (lf 270353) (lf 270353)) (node (lf 128107132035271) (lf 9371927876426256826426) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 909804095509250060) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424585) (lf 107756703334438) (lf 3424585) (lf 3424585))) (node (node (lf 91277957943850287122137102) (lf 9297915701458217795608) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 88520619114516) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762366017710) (lf 909805195020877838) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3416479) (lf 1071965570885075014) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1335443) (lf 3359103) (lf 1071967769908330570) (lf 1335443)) (node (lf 130853696299150) (lf 7895990173451506008088) (lf 130853696299150) (lf 130853696299150)) (node (lf 131405666967695) (lf 88520753332246) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 7305793436785970806798) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365067) (lf 819744752982736926) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639541) (lf 8855364982673246896156) (lf 8120639541) (lf 8120639541)) (node (lf 14832804037) (lf 639585916427550728) (lf 14832804037) (lf 14832804037)) (node (lf 14020102025498287898684) (lf 7453376399873705295892) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 963870386419851410) (lf 1144013272338382900) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516145) (lf 9298239963929923944478) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 882780301674709000) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 7919157274) (lf 3522841) (lf 3522841))) (node (node (lf 29140078370853) (lf 6420169578360718196752) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035269) (lf 9298113888429124780108) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 7305793435686459179020) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244363) (lf 130849266090022) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40134926016521) (lf 900809545336029200) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702673) (lf 6420178592157042720796) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092016033906830) (lf 127554154201124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107209818288) (lf 8781695092272004923406) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 79724190736521) (lf 837761900606865448) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124059) (lf 8043537107742221467678) (lf 4094124059) (lf 4094124059)) (node (lf 1777753) (lf 8559955857719852957704) (lf 1777753) (lf 1777753)) (node (lf 1056893) (lf 82471291142166) (lf 1056893) (lf 1056893))) (node (node (lf 32437673631771) (lf 963872585778118714) (lf 32437673631771) (lf 32437673631771)) (node (lf 1450145) (lf 9298113868637915480104) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 7305550241306580729868) (lf 14967070927) (lf 14967070927)) (node (lf 3227941) (lf 1071965570347876378) (lf 3227941) (lf 3227941))) (node (node (lf 57727112241161) (lf 6420223621556246741008) (lf 57727112241161) (lf 57727112241161)) (node (lf 181425459003467) (lf 88519813251080) (lf 181425459003467) (lf 181425459003467)) (node (lf 1958123) (lf 5534689832924518449166) (lf 1958123) (lf 1958123)) (node (lf 3318163) (lf 127551268519974) (lf 3318163) (lf 3318163)))) (node (node (node (lf 111060205011083) (lf 819744752580083736) (lf 111060205011083) (lf 111060205011083)) (node (lf 29140480991253) (lf 8043537106642709839900) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 10805493810) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511223) (lf 81367216111636) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 29139004497941) (lf 918828892922937388) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107381) (lf 6715425577628246376478) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 1044909887320178696) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 909809593067388950) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 963882481382768716) (lf 103914386137229) (lf 103914386137229)) (node (lf 179225630408775) (lf 9371765740242601426990) (lf 179225630408775) (lf 179225630408775)) (node (lf 729169) (lf 7231799293808627335180) (lf 729169) (lf 729169)) (node (lf 3326251) (lf 7919157284) (lf 3326251) (lf 3326251))) (node (node (lf 19998916654) (lf 7822320286348798918672) (lf 19998916654) (lf 19998916654)) (node (lf 130306155323595) (lf 891801246301208588) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 675618017350172686) (lf 132507057627309) (lf 132507057627309)) (node (lf 3211631) (lf 1062960569982206002) (lf 3211631) (lf 3211631)))) (node (node (node (lf 112711552868493) (lf 810737553593761820) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258023) (lf 9297978754052024352796) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972254741) (lf 130852689199214) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980467931) (lf 891794094777745428) (lf 16980467931) (lf 16980467931))) (node (node (lf 1237015) (lf 963865988708352046) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 9297996769550045495326) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 1044909887320277000) (lf 6241869909) (lf 6241869909)) (node (lf 3408145) (lf 8781713111068560949270) (lf 3408145) (lf 3408145))) (node (node (lf 122608365592727) (lf 981902377450422358) (lf 122608365592727) (lf 122608365592727)) (node (lf 57729259986953) (lf 9298086854736732602422) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892515) (lf 76973733085196) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 1071965570347876388) (lf 3547567) (lf 3547567))) (node (node (lf 129754989961356) (lf 6862900447727854010392) (lf 129754989961356) (lf 129754989961356)) (node (lf 8707854109071898132620) (lf 1044923633766301710) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735783) (lf 78073244712974) (lf 140203907735783) (lf 140203907735783)) (node (lf 3375481) (lf 1062957272118689860) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 3288719405) (lf 8855256894083166552088) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491851) (lf 3355713562) (lf 131406606491851) (lf 131406606491851)) (node (lf 111225898279994892218925104) (lf 8781532962685419290638) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113811198828687) (lf 927831144039825438) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639157) (lf 8855419025868775440412) (lf 12416639157) (lf 12416639157)) (node (lf 52232641372183) (lf 7453124191697502322696) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980484285) (lf 8560199058696801173524) (lf 16980484285) (lf 16980484285))) (node (node (lf 84628054252200188107210760) (lf 927841589735833654) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 9297942731852075089960) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9298154428528259072156) (lf 8560199052099731406856) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3293467) (lf 127550328553498) (lf 3293467) (lf 3293467))) (node (node (lf 1315075283132653572) (lf 7822122127965194256400) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 128106595131529) (lf 9372081028500401651824) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 8781532961585907662860) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391821) (lf 1044942872669356070) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205152083657170948) (lf 963859940119330832) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16174686381) (lf 7526983236581629083676) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 10805493796) (lf 7583965263) (lf 7583965263)) (node (lf 24831246386) (lf 1071934784559497230) (lf 24831246386) (lf 24831246386))) (node (node (lf 114910844559503) (lf 954855490918711336) (lf 114910844559503) (lf 114910844559503)) (node (lf 12752224443) (lf 6862963501421172195358) (lf 12752224443) (lf 12752224443)) (node (lf 5973401625) (lf 675614713312362504) (lf 5973401625) (lf 5973401625)) (node (lf 2105597) (lf 891795194289356822) (lf 2105597) (lf 2105597))) (node (node (lf 1270046982769180699) (lf 1135009371618508858) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 42336097181701) (lf 7600842279266732589100) (lf 42336097181701) (lf 42336097181701)) (node (lf 17114587351) (lf 639588120819515404) (lf 17114587351) (lf 17114587351)) (node (lf 3162407) (lf 1062977062656868378) (lf 3162407) (lf 3162407))) (node (node (lf 128104984289417) (lf 6420241635954756255760) (lf 128104984289417) (lf 128104984289417)) (node (lf 981897982156300426) (lf 1044923633363648520) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68727060930637) (lf 7305577264003856629774) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473761) (lf 891820483057057842) (lf 3473761) (lf 3473761)))) (node (node (node (lf 24740957921293) (lf 927831143637172248) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363464596172608782356) (lf 7527046286976412385308) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027399313) (lf 107760058925089) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 81371779514388) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801187861) (lf 981879287706239020) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 7527091324072197799966) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 74769341120520) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 82471291338774) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615890572) (lf 1135019267223158860) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127007486189767) (lf 7822320302841473335342) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827037) (lf 76969169600524) (lf 1827037) (lf 1827037)) (node (lf 3391797) (lf 127550328553508) (lf 3391797) (lf 3391797))) (node (node (lf 4094009381) (lf 9298086833846011674640) (lf 4094009381) (lf 4094009381)) (node (lf 112713566560397) (lf 1062938032141598732) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218401956012) (lf 909805195020681230) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3342703) (lf 1071984262045827122) (lf 3342703) (lf 3342703)))) (node (node (node (lf 918828891648401546) (lf 918823944650850332) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 104465954168982) (lf 8043618171436002656284) (lf 104465954168982) (lf 104465954168982)) (node (lf 12544200349672429617172) (lf 630578717172793352) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 17114554555) (lf 882786895388885012) (lf 17114554555) (lf 17114554555))) (node (node (lf 47832447049751) (lf 1144009973803499566) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 8855337962174994251806) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 882780298319118344) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 3355738138) (lf 3522833) (lf 3522833))) (node (node (lf 999903581619609750) (lf 1144031964036055126) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 57729796874249) (lf 9150548930943806783542) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 909804095509151756) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 111058593857572) (lf 3293509) (lf 3293509))) (node (node (lf 3288719375) (lf 8855148807692109463576) (lf 3288719375) (lf 3288719375)) (node (lf 44535523139655) (lf 88520216461326) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507191861423) (lf 909805195020779534) (lf 132507191861423) (lf 132507191861423)) (node (lf 3473785) (lf 8781560015069509140550) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 4630618117) (lf 734172510832263184) (lf 4630618117) (lf 4630618117)) (node (lf 3288703017) (lf 7822320290746845429784) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 108862456250394) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192074449) (lf 8707754993589701623822) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 927837191354318991) (lf 1080953531370700830) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622761) (lf 9298239962830412316700) (lf 12416622761) (lf 12416622761)) (node (lf 14564384967) (lf 639585921796259848) (lf 14564384967) (lf 14564384967)) (node (lf 14093889002893308837950) (lf 1044916485330108436) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 101715094462601) (lf 1080963977066709046) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564833) (lf 8043618178033072422952) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 8781695088973470040072) (lf 6376087583) (lf 6376087583)) (node (lf 3473693) (lf 891820483057057818) (lf 3473693) (lf 3473693))) (node (node (lf 161631296618535) (lf 6198817656675055681552) (lf 161631296618535) (lf 161631296618535)) (node (lf 8560226109437932765320) (lf 630578723279699976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621465800) (lf 8781541968785162420236) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391829) (lf 1044943972181000230) (lf 3391829) (lf 3391829)))) (node (node (node (lf 92369178460297) (lf 1134996725959720976) (lf 92369178460297) (lf 92369178460297)) (node (lf 32439284441139) (lf 8043492070646436053020) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 127554154201126) (lf 5436448785) (lf 5436448785)) (node (lf 16980287669) (lf 7231799298206673846292) (lf 16980287669) (lf 16980287669))) (node (node (lf 7674638256168252850316) (lf 1116985077504344104) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124061) (lf 6862972508620426952734) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 7305586267904576503816) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 82466727837718) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 963880282359513160) (lf 1286173) (lf 1286173)) (node (lf 1459212463857246212) (lf 6862999537914772619308) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 17114587295) (lf 7231790286609372577804) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 130849803452442) (lf 3309863) (lf 3309863))) (node (node (lf 127555161366664) (lf 7379481334988652527632) (lf 127555161366664) (lf 127555161366664)) (node (lf 1679437) (lf 725160913262510092) (lf 1679437) (lf 1679437)) (node (lf 1639378441600868428) (lf 8781316789903305113614) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3178857) (lf 1071964470836232242) (lf 3178857) (lf 3178857)))) (node (node (node (lf 42334217805837) (lf 1080953530968047640) (lf 42334217805837) (lf 42334217805837)) (node (lf 103366442524820) (lf 7600842270470639566876) (lf 103366442524820) (lf 103366442524820)) (node (lf 14430150803) (lf 1071965573770756166) (lf 14430150803) (lf 14430150803)) (node (lf 13872528070709319761976) (lf 891794094777729044) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 117108525703317) (lf 1144008874291871788) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091053) (lf 9371765731446508404766) (lf 16980091053) (lf 16980091053)) (node (lf 1558297154291458074) (lf 909801896485879816) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3178765) (lf 7453376400973216923670) (lf 3178765) (lf 3178765))) (node (node (lf 52228882915351) (lf 1117005968225271886) (lf 52228882915351) (lf 52228882915351)) (node (lf 126457663258823) (lf 9150512897748741242926) (lf 126457663258823) (lf 126457663258823)) (node (lf 1810649) (lf 76968364376076) (lf 1810649) (lf 1810649)) (node (lf 3391803) (lf 891820483057057828) (lf 3391803) (lf 3391803))) (node (node (lf 7315234829) (lf 5829873772398985314328) (lf 7315234829) (lf 7315234829)) (node (lf 114912724033677) (lf 675618018088370190) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574799) (lf 78067876003854) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457393) (lf 130849803452466) (lf 3457393) (lf 3457393)))) (node (node (node (lf 25840603766799) (lf 981874339434151964) (lf 25840603766799) (lf 25840603766799)) (node (lf 104465954168982) (lf 9371783744745506291740) (lf 104465954168982) (lf 104465954168982)) (node (lf 14832804037) (lf 7453115184498247565320) (lf 14832804037) (lf 14832804037)) (node (lf 139654889947322) (lf 1062930883168059412) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 1252047979033116695) (lf 918833290969448500) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325179) (lf 8043735266125826129950) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 1062924286098292744) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 129749620129818) (lf 3277079) (lf 3277079))) (node (node (lf 270367) (lf 1144046257687216240) (lf 270367) (lf 270367)) (node (lf 119310502125765) (lf 8855419042361449857082) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 76973733101580) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227975) (lf 1071986461069115428) (lf 3227975) (lf 3227975))) (node (node (lf 7449600047) (lf 7822176175558769311768) (lf 7449600047) (lf 7449600047)) (node (lf 61028197523471) (lf 88520618557460) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773452463) (lf 78073244729358) (lf 140203773452463) (lf 140203773452463)) (node (lf 3219847) (lf 1044943973120802886) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1122313) (lf 783715955024183312) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 9371909843336049639448) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 10804838436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057660081) (lf 8707773007988211138574) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 82209907356971112272592904) (lf 774711505823563816) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622825) (lf 6862945487022662680606) (lf 16711622825) (lf 16711622825)) (node (lf 14967038103) (lf 666607514997129224) (lf 14967038103) (lf 14967038103)) (node (lf 17114718399) (lf 882787994900316182) (lf 17114718399) (lf 17114718399))) (node (node (lf 7969714099905612644488) (lf 900822190994817082) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2105533) (lf 7822347321140702724136) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 639588115316588556) (lf 8523604047) (lf 8523604047)) (node (lf 3490079) (lf 1071964470836232218) (lf 3490079) (lf 3490079))) (node (node (lf 26940786663461) (lf 7379409277394614468624) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 88519813054472) (lf 1663051) (lf 1663051)) (node (lf 1117024664621220008) (lf 1044912087283597324) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3539285) (lf 1071967769371164710) (lf 3539285) (lf 3539285)))) (node (node (node (lf 900812294652559497) (lf 756694357796782104) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1378133375436881971) (lf 9371657643955939688476) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448525) (lf 108862456250418) (lf 14027448525) (lf 14027448525)) (node (lf 16913170612) (lf 8781325800401094754324) (lf 16913170612) (lf 16913170612))) (node (node (lf 1220755) (lf 810742501865848876) (lf 1220755) (lf 1220755)) (node (lf 8389107765) (lf 7895990176750040891422) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 675614718815289352) (lf 14564384969) (lf 14564384969)) (node (lf 3285391) (lf 1062931982679588886) (lf 3285391) (lf 3285391))) (node (node (lf 51129237069837) (lf 1135017068199903304) (lf 51129237069837) (lf 51129237069837)) (node (lf 14228717765) (lf 9150503889449974857772) (lf 14228717765) (lf 14228717765)) (node (lf 778321) (lf 8781316788803793485836) (lf 778321) (lf 778321)) (node (lf 3195179) (lf 111055640772644) (lf 3195179) (lf 3195179))) (node (node (lf 3959808045) (lf 8855220860888101011472) (lf 3959808045) (lf 3959808045)) (node (lf 59928551710733) (lf 88520081571852) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 7231799294908138962958) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178861) (lf 1062958370958917682) (lf 3178861) (lf 3178861)))) (node (node (node (lf 112710479093899) (lf 734173611149213724) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508519) (lf 8043591149838238384156) (lf 65424767508519) (lf 65424767508519)) (node (lf 14363033746) (lf 111061479899210) (lf 14363033746) (lf 14363033746)) (node (lf 1153058409375531192) (lf 1071938082556903444) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 954848893111279762) (lf 900815593925050414) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228341807) (lf 7822257243650597011486) (lf 4228341807) (lf 4228341807)) (node (lf 14967070923) (lf 74770146443272) (lf 14967070923) (lf 14967070923)) (node (lf 3211535) (lf 8707773012386257649686) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550798358) (lf 1080980469741125716) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 44535120453701) (lf 9372026949020989390894) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777825) (lf 909804095509135372) (lf 1777825) (lf 1777825)) (node (lf 3440961) (lf 107760058925092) (lf 3440961) (lf 3440961))) (node (node (lf 103365905588364) (lf 8855139800492854706200) (lf 103365905588364) (lf 103365905588364)) (node (lf 130306960629901) (lf 88520215904270) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648386740367253582) (lf 909805195020763150) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3391859) (lf 891820486278299716) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1215997190170869775) (lf 756694358199435294) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825655849) (lf 7822338307344378200092) (lf 3825655849) (lf 3825655849)) (node (lf 14295802005) (lf 630578722541502472) (lf 14295802005) (lf 14295802005)) (node (lf 1711438235534458972) (lf 7453367392674450538516) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 118209782210711) (lf 981883685752750132) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226783) (lf 8855419026968287068190) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 7453367386077380771848) (lf 16980353243) (lf 16980353243)) (node (lf 3408153) (lf 107756703236122) (lf 3408153) (lf 3408153))) (node (node (lf 1319071) (lf 6420151563962208682000) (lf 1319071) (lf 1319071)) (node (lf 114912455614601) (lf 9298086864632337252424) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361844068098088) (lf 1044912086343630860) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457353) (lf 108856349179942) (lf 3457353) (lf 3457353))) (node (node (lf 131403519221903) (lf 7895981166252251250712) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967755) (lf 88520752775190) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855513644349823500462) (lf 1044913185855258638) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3441021) (lf 8781695125257353756746) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p31228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7419a46e38f4e1b8a8a6c4910695452e0d38198a293007419b51478696407c39f51458f921dda8a1d065033544ee89d87768f931f943e451418e621daa89fc19b0d8300043608736a27b00540c7513b8fca1f242f1508389222cce1a5877580021dd43fb86b68f8f1fdc3e34b2fa0da066a561c3b7074d26fe2eb89bf00f22b0a526cb330bae2cba4d8ca4d00a226c24dcc3bf03ae26e24e6c259033526e684181c4934326e44e6807d134144e603c807b1581271655c89c4a0a3054c370c08500024144370513782f203241448110a26b1aac10f857b0c1d44ce2f083a50f161f32898c5290d4544be08d80e08733114411a80b8872f0e5c2ae8398a25b111c27e85628c1b1aac306512b842a182a0a7c181029d44a61628684a23714dc18186a281fb03f4149911aa24f153c2a983e6a24b12fc29684410ac5448e2d08604a1f7163c2c8803a8f4b0cb421983c28e43153487d816286e312c4196837089af057c26b87a50e41448625780eb0219447e0be805109ee051288ec1790582013c0a246878d4e13c43435093817e424a375c54d0dd6043288dc4c3024144660f8908ca22f1ce40cc50eda1da0cd288ac56d0b31444e1e78781808601b2377c6ef0ece1e02888c7db0ddb1ecc3764b7d844210f40504a7789f243fc53b8686960b0dec19e4ae988ca18e254ac17b051a12ec08691030cad29de40187198f661c6251fcae9152a29dc0968a3e95d32c14574812916f9443e19c83eaa21b030480d46cf8d9e1c82885c5790516422e845860e960b04ac0938b04a2130dec01c510788fa0faa3afc30f021e1d7c380c7ed0e0144163af830e901305ec08880a50f3b1c043f686e88d9b1b343ce475390121d4a881c7f10e0b1ecc3825101842a183a87fc2c5028943f605f845ea1f71c6c3d446eb8e021fb43d646cb8d961baa3d2c6cf0f491d463e8871b90121c6a383c7070f31093e3a8824ea1f3044c05e8104a1ef036c31c50f5871e0cf286dd0db032143ce36786eea1e3098484650ef866643b686d818e8faf1b2c3eb477f8fde1f643bf473b8d9e1cea875c34921d30cd4873c7690ee54396110843d0c1d438e15f8686a1c30b1427c86570d0e437e3f487fb8ffa1fea86ed0770331436e395876f8f4e1dba3a8c7510e0f1fb43ff46038d9e1c1a300c6030aca1802835c57106b51b4e3fa86d28e731ce48358348a1b312841ad50d78d5a14cc2b150d5845606ca389c7130289434e2a6869b216a1ea25f9c1810a022fca868c2cb029706040a550cf86260aba866c07b00f2278a865c2c7055d2fce2938562969b11042938bf3169a158c1d584c50681432619c850307c5431e2c6856a8c571acc3154bf389f613f41a04bf197e62fc419449e993d201dc501475d8eba0c3a862c6090bc142f61128202969b110485e856295d712fc22f4ab995d601ec03c8ab895d72bac03b8b4ca187130c264845ea16f42dc18750c1864242fe189820282db05fc0b650bd86ee107a85dc2651cd9288e35286a914451fae36787b48d931b243f547138a9a1c4c3fe87aa900f06042858069029911a62a684690f561e5e3fe87968f631b343d8854c8da315343d486d1100e1a5a85cc551083d42de3ad90b59012201a37ac7f70de91d3e3fe874ea167132c32f470b8fca1c2a858c5a30ba142be24480dea15b08ac16781dea157120406f50a9859e08ac194411d83060472853c44706720e72852c5a30ad5428e2b2867aa1430fcc1a349e182fe060c4f0509f8b4e42623a1c47d08c11afe09a870d0d7e1d0c0e3509d874a411e82381c48247060c091416b82fe0bd40b546df8dbe1fdc3c2509b810a42543bb50998ae215aa84bc0850e6642563f286e0a1271204230475590121d52848c5a70ad5422605f90888d371a9434d508f8ffa1c4a846c6ab0c1a422e18787d70fb21d82844c47f08c11e2609a870d0d7e1e241d447a190121e82843c7d10f2720243c950858e7a1efe3fa87bea107411c1d3508183e6413439f81c2a0ff1cd437bc7cb0ded419683283468ef31e9c3bc507da0a60ea283dd075038d1ae635c8000a0f307cc0e35077864a1cba82cc01320b20004828870a8e8f054409a46c78d8e1d1a83ac7450d870004360c6c30d8141ce1d49047038d41c681f8346a0df1b1c39c506d8e720d2c835c6c70ef541a63fb86dea0cf128408350658ef21e9c39b47878fca1e1a3a0c01d03251aee3a0818f0d761c9a396c6c70e59418e1578674a0c30f3c1a0505f83264176192873ca0b704e4009805ca05b000481681928de31fd43785059827204ca82bc1f50385415605e80088e4707ec0cd46af8272004c06943258fea1c8a18fc6b10d5e0c9418f863b20aa095a36bc7f50dad415635886af090218e23a5c7cb0e95414e000878720a31f9435c504f814e010404a504d8e62065a825c01d031d41263c583a8a07740ec19950478e8a1e2e3d3878aa08b0fc4821c3a920830d2c81fd01f0f0940f61d3833720771e0c3b4c7f50ed140e623e8340a06f115431c503586720f82819c26b033140c60c8902f800240b639187f50d6940ae00c81d9077e40a609c805ca04f0104004502587760cda811c19b204340540e3501f8fee1dd280ec7e50e81406e2508462a03307d480890178336405639f87318fee1cc2809c3f1069540460fa81c6a01f10e410f857b0c19) (ReplayFast.packedGroup 6 0x13e40a1871910061a0a935c60d2222028a934c3bb2321499e0f59190a4cb1244135911696f72dec0938a92a4c7052c03952618f7e1e0a92fc1d3077643ba377c6ef06e5497600e8332a4b71b243d45259803a41d292bd19b0109495602183cf0761494e0128808a4a30784035524f83f24642926c3f320e341c41d2524ba26a1d8a924c7e7216a1a5a923c267165d49160d28196a1df00748775243a0de1ef28c8d191074949060a98084a47f0674825523d834a066291dc1fb032d48e645a88bb0bb2228291bc8ef0bae23a291ac7fb0ec54126864911116f92b4e8248744941f283c0758ad2966b1b040cc46818ece20143404a4d949a2cd2919c363066648c68738346a45f17e4351430982fa1eac3d486cb0e02028c1848110a45b05240a682d101c148ae28382cb029948a617f8170a44f0ddc19f52258eea0d1a911c35d0b35488617c829304e1487e11380baa43b0fc41d2521b8d0648663fd875ca42f0eec19b83a7242b11942688460a42741d40e2521182720174907c6d90d71483603d80a2a4170304766520985ea0aba903c48b240b119422f52038ada15aa900c46508b947fe157867aa3fb1af43868130a3f705bc04c51f9859e088c19451f78ae20d5a843c3fb210e18328facdf9187a080419451f38c6e19e28f8d075038547be224862aa3db0efc1dd8d78a3d70efc1dd8d6aa04b00043b49024a3d3132409051e78d92195a8f2c44306ad478e85b8698a3c31e1c1d351df8bfe08d404a51dd83ae016a8c8d1910f19476e1d285b30bc1476636387cea3af15bc1ab51d1894243641ac844123a1475619b846508c1474e00886b8a3a30d6423183812355473e35c91a30f0e43828e6c46108be125c8d551cb880646328e4d02f031d471e33c867505fa42ca8e2c40306fa0d5a866c3f32199470e1db833aa3831174245833f06ba0d2213cc91304eb09e41898274a19b43341a351bf8036394a8dec1eb03352b0e2688ac2a37704b404246918cfa1a4433951b988fa0cfa8dbc37d070246ac2318461093a11e42b144d78a2e135a8dad173066d11ee05f847b08c146ce05f847f21fa118419d849706ea46aa870c35d21c146c61338cb2a35f13442458462a35b068484651ab89b613842b151a9803239928d3c32522414696129863ca34745cc19951a18886189a8cfc6090b01467616c8678a3371b8c3a25199871e0cfa8cbc6dd0ee140ee1ad835907da0d7481d83a4a32b089c102519384d6066a8c8c6c70385463e1bd833ea31b0dd41ab518b8ade0de41ab5121834644828c4c1f9038545ee2b7917aa30f003c36151858e3e0c3a8c1c3ed02a202628c0c4d1075145fe0f9819aa02f405c0e1517d8f2a1eaa8bdc37906b145e619f833d097a140c2b15177a0ba070a8bac113007945ce3b48000a2e3078446b516f8526040a8b6c0130d8545ae26883a6a2d307cc0e1516786ce0d228b2c3f320820e928b1c10b001a03d607a86f70d79458600686c4a2bf1f5c306515d8b4e19ec33c869f0d1a0ca28adc4cf01c144de3f491358ff61a0a1edc3db068144c60e99128a257090431e50e1a1c20d5a894c1ab2243003c0c7511b83d6070a885c19d0079440604e800b0d721b6402d50ff8226037a871c7b1102143861f683a4a19b0e94854c35d076e0cf254ac6b714ef407c1a449e987e60d2a4dfc7d70f55135e0bb84d68ffb087c885471382f21c4a3fbc5dd137d1fd60bc8a768fdb1a9c87046ad8d5a446a3f2d0cd13d11f8e25a91368fc31aac89547df8d522a521b8c43306e11f660bd91208f4b13bc3d247cb8d4e44a23e0c6a921c51ece35591008f4f05e487f4759852e42a232bc6a90cad19563548654828705e40a1414182f205020a2c17902891a5e35286968d331a9434c46938d4a1a4a34ac6a50d29027e0be809e8ca71aa432946818d4e1a02052c17d014902860be80a08c1f1aac307411182f60442086c17b0219043e0bd810e8d071a9c341467f8d4e19fa342c6a70d09182e355860a8e3f1ecc38f46c58eb21b12388c7590e211bee3ac86fa8dbb1d6436e470f8f4e1c3a37cc7a70df11b6e3d386da8f2b1f643ca47918fb21e423d1c7ed0f451e663f687988efb1fb43be47ad8ffa1eb23c7c7fd0f1d1d5e3fe87568e1b1f2c38646f38f961bca3dcc7e50f811b663f286d88f6f1fdc3dc46d58fee1b523dac7f50f6d18be3f0862e8f5f1f8c31747ad8fbe18ba2a6c7b50a991eae3d7854c8f531eb42a647638f5615323b0c7a90a990c3e3b1830e8d6b1d8418740018d6a0002362c6c500011ade35b800082bf05dc0af416182ee0582051c17d0145058e0bb8162a1cb10e489a50b38d5a44c2358c6b121651a1e15f868696fb05f45be50c98d564392807c29721a91ace22390c88177061405d40b5830a02d205cc185017102de0c280b6829306040a4414d830205320b9c17f02e505be0bf816e8c531acc31446278d66189a312c6b30c49188e3598622900f1aac80741258306049208fc183023d04860c181208d471ab4351465f8d62197a0b8c17f02e10e660c2839881fb060c07e47eb85aa201a3b2c30f0a9a1fac3b2475b8eb60c3a3b3c30f0ece1d928acc57108320d6a8abc041014e01ba213c0a70125108605380908417109c2a98420840f081c18a820aa2ab11948a75153a03e1c9235ec6bd000145468748346a29f)) (q (ReplayFast.packedGroup 6 0x10f434c8aff0baa189a2c6c17f01ca049c4ee858d051a0a145808acd02fe049c44a8a8f0c6619da547c55f0aaa0c8c18b89eda64e197a2c6c0e5024e05fc44a81810b1a0b8c51f8877a67e4d022dfc561064e17b4313458d81ca049c0c2817f134a06042b083270b1a08641098221155e2b0457f85bf0c4e17b433d458d81ca049c0bf858d159a27740c289a502ea21dc15b91050e020c3c3768a470e321d9c3cf880513da18dc57b84f3151116360ba80e5024e21dc15b91050e022774063858d02212a260648111223e11bc01091a293db039415b812702fe27b4540c683160529ee2b083270b2618aa523c025087628de0888139014921de0bf86ab0d522bfc99b8b008b1b05fc0728127112a06144d289dd0ac20c9c0128aed0b1a1aac93d8afe8b1b03940bf812713ba06144d2802515da007c0638895056e157c0ba81810ac2156c3b3830f0f3e1c6488f8a8110ee2bdc19c839d07c216344c8c5ab0ad521de2b0855b09e6051402483eb065611ba072c9dd064606140bf817503020c9c0c18a3713220b8499e8a9310ee18cc3188a5f01ca2a241598285019612d45c98a91148e4cdc5478221220a1c04088801f004a4aec53d4a9180460874528d2f5022121de0c0817f146e0b844ee8561064e2a4414684bb10ee18ac5479343056a4d145285347809202929a2c31d064e07829a1c181030a264411084bb051a1aa40ba87670fe6195c2bc8181148e4d061918327036921de0c08a910d520c740bf8a3705c206144c8887702ea158419385752436195c31387f3151e08843b382b503c2294299fc555062e4c9a99ec67d0cee19f42aa83170d46169c33c47a98f524cee3d1849495cb05d499d4a73830a05fc4ce822115c5279e0bf818115ca04a453949d982fe06040c189d90252279a99dc7b10fe2194a99ccb7d027204324f6c12709f22c0a4eec17f0302060c4f6812713b94cde2b083270b2218aa99ac0a326671b2c35a518581d20a048c28162a4a30c9c18e8181030a4942998c50102954a3e280928ea65f07440c7532d85320364995c4c902494ca60fc85e0a64f486c35140ff81fe14c40b75325807a02e2991c22d0175120e24184870ac54c86835912d23ed4ace1fa81fb25654c7e1ac844106b5417e82f81c4823f047c26184c908b94c76167825681e3054c078531b85ae088c0ef5257a4ae071a98cc3b3087e0ed298bc5a30d1219e298ac4fd07cd44a61b681ab22521604989c7b70e494c462f484430c514c3e1bd8358a57f004495f530d87ea41f2985c1e3118d4c261e783aea53710fc8fc846325361182983c471067d4c162d483b48d5f074435781930e531bcc3944b718ade0de42cd4b6d830a06040364afd864605fc18b818304e2040257dc185030600e250ec17f03062db457d80e91439287e0bf818316e22bf40748a1ea60706140bf8092a60306140bf840d01254bfe1ae8038a5fb41dc0c752fb86ca4be60d190eea5ef06140bf8090a5eb1c0488252f38a460bbc0b052f1858a1a0a977c6d30001314661e862d18a14bb6232824101c94bae1b683631755300e1c283569347268c074898283cf30d41358c0283c7078c18d81e6a5d30fcc59952e7807a00dc25f844f0ac54b96110843d0c194b8e17f85370bda1a8a970c28d0976043c3cec79d01454b7e03b82eb02c54b7621b84ef0f514b6e148822503754b661468652a5af05ac17a8171093e14ac23152d5879e0cf2969c4c5097a0d62968c3bb22654b3e960862908a200ea965d2cb259e0fd41fb8fbaa59f3f241f98fc0a59b0c0c29b8170a597380c6fd83f11bf948be180922ea59317ec30292c7845218aa896c52522594b1630485baa58714c491447118e221e32960c44d0c5115667de83651f650fa621f842287cb0fa42ac83e4a57f0d94199522f8a6648ba95ec10b005d4a969528582a57716540de52b98a4e14b423152b789ca118a896c4bf22594ad61fa83a8a5670ea436f8084a56308ac1648328a55f303409c8bf4a55b04e45cd52ab830a05fc0c18a1b130601e44f552a9830a060c01b52a786c616041a392a58ef21eea951c5650ba217342248628a54302fc23f8341067e117c230838d0a4a44b294fc53102d94a7607b834b0df71bec3bd529b897a4a662968562a52f13941d9529587760e92949c731203e0d243248198a1db0074876529184ca2cd28abc041014e455c036928f85aa052a946c5fb011a17f2945c4c10cbd4a262408120a437169c901454b8a8a15242a582e324354a1e16e827d0eb94a161438652a507086c3055281899e0a84092527f846a02ea93ec4bf099a04122f2c4cf024116fe2df85e50c4d49ee31586270b0e424293cc5670b3149de27283b30006118293ac3dd067949ce2b686110bfd49c6280850708c147e627e850308c10c7e18f91f8a3eb0c7c8fa51b3863e46ca8dbc31f236d474618f91d0a2bb0c7c8ae5179863e45e28e6c31f239946ae18f91aaa25b0c7c8965125863e44925a6c31f16992fce18f8bf28eb30c7c3ac4563863e158a194c31f065149be396904aa1b7007486d8334a4db10341da509d917222d42d8889e96e7148c17786d095e70bbc34c4a358a460bbc3b249db946a03a44ed4a8195022bcc0938b7296772cec527812715612ace0eb909c955f2894559812b155d418e2b490628e2f1b2c38b4143858a) (ReplayFast.packedGroup 6 0x5762aa83170d46428c0ae818101ca04ec096818502fe04ac4c28155147210f411086ab0306275c42f817503ca28f427582b90d06200c3d884b5097628cc51d8635151e28a451f82850a9507960ae818101ca04ec096818502fe04ac4c28155147210f411086ab0306275c42f817503ca18cc31b8a3b146615ac14684bb09ce19843d88a3f05c60a9c18741e58ab60c740ae818101ca04ec096818502fe04ac4c2815514720884355818313ae05d42b08327062e28a4159828503d228fc33d82e30b560c3c3b386ed10261a642ec8a27041201d45be804907ce07945178053155d0576072818102fe155418b8515147e1a8c09d80e5025a04ac0bf81810a2a28fc2898a310bea17c40acc85f0ad5055609d817f01ca04b4095818110be055209dc18502fe1584193813b133a22240ac843d08762b8c93d8ad882b305fc09d80e513b20604516815913ce12ec2a484ed02ea057451f85150f621fc432092d882bb155418b86a30a9203944ec815913ce12ec0bf8181027628b427681750a7e1ec43f8828d0ac20c9c0ae862b060f15d432b415d82fe04ec1838add0baa152407289d902b2279c25d8181145a13b40ba853f0a9a180c87987610f260a344448185133a157c2b08a7302ba291c2c68ad9003e0e6c1a1857107f601ec55b85f30ad50c1e0bf813b11120c1a2c6c60321e628da29fc0e502fe04ec444851315ba07a4183c5f10bea15aa0aec13b02fe222490d41598a9205fc09d888901ca0604183815d02b2145429f454982fe04ec44481810ac20c9c35586a515c628fc99f862a82bb05fc09d8889030203944ec855f064612d425c8adf15b22a3c51f85490cbe0574539817f15c60c1c0c2899d064e0c5c2ba8595153e008c05286ed0fb618342ea85d9040a2ada2a4c17f030a26740c08a2d0ac2156c0248051221e2b6a0aec561064e0572183c17f030a26742b08327087a10ec5718ad902bb163c315415981ca05fc0c0813b145a13b40c2899d13b205d42b083270f621d8c2a68803211e1e5c879860302b22b8c31593370b1e2a7c56c821d0512291a0acc0e502fe060409d8a2d09da06144ce89d9044205fc0c2899d030228b49788ae70c6218cc56f8ac9050a0af45238a88827703944ec818502fe05d40c081290a2e262c09d8a3f0d4a0564538843d060e05744f386310c6629b452e84e7096a032c3b1879708d505762ad813b0cf616ac2b2818503020394094898b02b229c421e817f147e1a9428b89d90ac20a3425d858d0b7e15dc534854903020394094815914e205fc09d8a3f0c8205722dfc17518b6195c269925a8b1b19440c28181131629c421e81750ac2156c2ba85970cae1fc43d8854989d2139c535903514d90c1e09d867683fb169c33d415983020394094886b02ab1584193815a82770604072812910d61584193813b02b629c209dc13b03020394094886b0abe1554191831702b207a40aa89ed13cd05562ea8185030204a44c58a5300ee10f411086ab0a2e27640ba84bb02aa1ec43b0854d0e921f6c38d90f303fa183496f80a30af203a40cc80210d8105560c0886b0abe06140bf856109d6139c53a8a6d243619840aa85710bea025c5f3857708fa0e4c53441e98aaa0c5c351415981ca155418b81590d45057607289d909760a340c281810252262c21e86ab0a2e2b920acc1290be617dc0aac18110d615aa09dc18503020394094898b10d627640bf830705de05640aa82eb147e294c2df8a8f14e2279c21e92e1004621dc52040e581ca24a42b0832702762ddc0adc627243618aa0abc52315e504fe89b86568277060c0728a1503d22de425d828d0a9206045378185138605fc5708175063a0c9c110843d027e04ec16081e1167904fe4948183142a06144e1817f15c20604177815902aa0bac1738a3f25c22d2c5b2933f003e008c96d8b168277055c21e82210eca0c3c09d813f0dda1c145be81530219055e110815d02b6055c18786ed0e0a4ce20f4c54901ca24a40c18a15030206144e1817f15c226940f48289050a2c5c5b19337151e2ddc51f843d0a46060c50a818114de05fc57081750c6a18cc5ba8b7b09e612d4925454981ca24a40bf8ae10302158419386ab0d4a1a9c5bb8a3f16f6198431385e70ad507a607289dd134a07a40c18a15030229bc0c289c302fe2b840ba830f0eba1c143fd858d162e008c3f1854916e9163607289dd134a07a40c289c3266e163421e8b7693bb24a40bf8ae103020bbc29f49a583020394537817f15c20af41628b630c662dea2c6c183142a0604537817f15c205d4187875d0e0a1fec2a48b7509e612d4064876502ae04322a4c63116f613e434141e9830a270c10e8221162e4cdc5bb40e5830a05fc0ba89dd01ca049c15b89a503d215242a284b5097212ec57b8aed160216345408a930ece08741108aa714f62bfa549c17f050a18d45664a8182fe20143188a808b1b05fc44a818105c614fe5478a3e83d305fc0728127112a06144d282b713ba06042c68aa700460874144853f147e2a4c57f843d151e2c042bc81e9014a479c37441e982fe060418e83270092013c0f48aae952706140bf89a502ea158419386270bd616fc57a8097158210c489c82df17224cd229fc9dd051206140bf8127134a087401182b702ea158419386a505c62a443b3830f0272204c37680a50a7e))) (q (q (ReplayFast.packedGroup 6 0x19543bf8372a72718b46f35085a10a16ea9c8c1530556495a1efc3d907bd4e3e0e981c2a71b0fb49c5c1f920a14e263168faaa70f18b47165313a626467a9c2c563235611e422e538383564712233c3bb08cd4e063168fa09bef18b46fb537f8c5a38ba9bec62d1b714dee0fc81c6a6f31b0491d5377882e10142b14b61a6a6074c5b0873ca6eb0fb486253739dfa18b47835371847a417a9b7c72b08cf1dbc3c590e124b90dae1b5846706694db6785936b8c5a3ca2388c3a70e2204d29b4c31503c14d9e0f99244a6cb076400d83c126c704e48cb83369b771b0c6dd536187ea44ca5b0c76924ba1efc1928b60a6bf3e1c0e991c8a6bb07e48f8535b8e1a04d29acc3ed01094d5e155901095bb0ed456e83b2a6ab0994391535383a62de2017c3670216069c0175351834e065a9a7c0bf1ce54d360608eaaa6970304761534981823b2a9a2c0bf1ced4d0e0608ec8a67f0304763533d87e641f299cc0bf1ce947260d291c8a66f030474e5335818202fc71a504387e6410a723c0bf1c8d4cbe24589e8a64318b47af5309818202fc71b4e3d818202fc71e530781823a7a881c2ab047d1b461f990508bbf1b442ef458d8b1a440c0874e31817e030471853058d8a0fcc3c683a4a6031e3490e52fd84ca38ea97ac01d002e357a978c0bf1cb14b763168efaa5b749fc6ad5277802e49da96cc1d700b94aee0eb81c4a463054c9185197a32e017294cc01503a240b211dc1d10d8640b43a2823b03894a5e0608d44a52714d40b7528996f60694397832523894a1e0d28a2ea4ff00540098e54a4f7069497e9244a4ef006c6985273878246d2847c6c30556423a301c60310091f760d6873b0fb90636192818ca49f02fc9274e499de20064724509ba1360d1a92dc49104d24a72927cf49003239ba925c3f703f641428dfc01d237d48c624880f6a3cf007400d8e50a3c30fdc0fc815324ad47463168fe8a38b00641238190a30b091c8aec1d30556417a89cc3b7234544de0e9905ea11727b4272908aa23f006c730510f9e9e44163168f74a1b70064742508f8e8a0712845c3b7076a46d41f684651666122c22e503588e611726ddc74522d130461fb8b32980742540424b9383a645a25c8c3ed16652df61f687b881a704ac0694b7b84ca48f25bcc2ab03892dde1b18cd896eb3d3c0d38f3896e737ec3168e1a96cb00e401b8b6386ba06748774b618b7615ec8254b4b9bf22cf63168e10965f37fc58bc62d1c511ca639480d096070d941a3487790ee00ea08ec11d006d2c061b192310fc51d762f0875d24892bfe113832895ef003c00c8ca095eb074c2dd47b983d6413a3b6c1f523e11a468b9898a8b6f0cdc3b5876d0f8e1ee42ef86910b6d2bce17f816e95db47843b64ae786c60c943b487b520961f8c2d98580823b047409084cd00752b96035806f0a16052a1efc3df0ac52b8e0d281a319212b861dd91ce95bf08bc11a806e95bb102452e4adb859e078256cc36315292b360e9902c959306040c2806a946b05dc51a4727832616f43dc872694d70bc41944a5d879229aa514c3650691145652e8515145204ac5664515825a145252eca5d16c604a45644acb862605ca563c3b526324a62560c2fd0c092ade3b8833494132d8456380eb14112abe295816c941713d43d849e593ca2b2c0748a0a954f36f41558dba93cb03bc07689e4953f0fc470f4a93844e02e2548c1dd03b60ca2547c4c30079102e20583b526420ec2544c1f524892a0627d8503076529ee1b1834894eb126422f4a7389ca27b494d83b494e30e141ac4a6f876e4522536c3650346436a535c3d30ac529a6114820294bf0edc1ae91a2946b1a9451a4a5382f6461229fc6ab0a7d152e0bd854a8a9305f42a4413b82fa04ea357c0130d5d291e2619288948305dc5b94a3f8ade47423fec6a90ff91c5e16e871684db09fc136454d82fa153251ec17d25b928ee1599286946f00848ae47f5858a1fd23eac43f0fa91d8611087608c8308543204a2f802a4cba2c6c4bb0b19079621e81e4945b13e497841b989120cfa0dbc1b9064206da1c5c38b260d289e0219308942b168493949ed8b564a5a4f3c1d7038527762d5927693b315c48e247cb89f21f2a3d3c4f90f4d03fe17d80fe93af011498049c38ade300a4dfc45124fd179615085e4934b0d8c4ced2930b05262e008836d066921de14e81208fc70d8c92e47d588820cf23cbc3f703f62cba3b0c43d014244440f2475f89220d223aec7c90e651d4e25b85770ca91d2611182028e2f0acc13e86b48c83176c30645f386420c6c12b426d85da12bc076864f032a043c13687530df917c62b283c5067a11041d845bf8aaa0c5c2b686a28b2b18348f387d48b1b0a3432a454d856a08643b3446f822211bc3cb86fe8a9712ec146875e8a93088421e908a8a7f10f44df90c88a2b049c52f44ed80860eca010d31700410c3e2d0920283fb104c98241e9864e0c5c10141e58442182a0bac5a500860f541d9415d8e2e029209dc28915210086010813a82b30fcc0aac1f3232104ee60e862d182103961fa924e804305740fe80e5027604b4095815d030205fc0aa8a390b4e00840c0817f02b100860c0818502fe261421e82210306275c2af83230ada15c42fb85f50cbe289c04b8a31147601ec5f78be317ce2f742bb85792526499435b802125c1) (ReplayFast.packedGroup 6 0x53aa39c3bd207951c62b7859aa8df1344849546d808a0262a35c65f251651a6263845e8a0b141433940d989920362a33cdef1bea0fc46f65465897a14142b1546386260c4412b546185f604140b6545f820a05baa2ec29901aa0482377c4b7004e15f437780a287f70d141fd4c298d1218ea5e6d45b28ba002239dc5650b9506b60d6873b0fe503e617d80f8977b2ef461481d1179903e614980f8a8bb21040df8842a8b721240044aff85f22bfaa2cc22d03bd2ef60e981d71779515e4448008a89b089c101544985960aba86fc06528991f063e090df0cad03e607c8272a54f1144a244b0186f606e23f7c2d1029d1ed623c84608967069400e836316024a9ca2b834722a210d43b9877b0f6a41bc2c18199032e0a0c25987e10fde190c32947e18fae07d43f05457960216cc953545585d60582535c28f14d5456e0fa8196a10b42140e14a098902118422f852522b612924f2c9e5141141de00781a3032241dc0cb40d981b20482a21ca812885514e30286010ada18aaa28c55709494a4e04892930129513e22886288a0f141c0a5544d8a160532a25c0d50295512611a80b6a88f18fc31c84cb0536197aa22c47d08bd510e25e8ac6a8830d9c912543f87e21d82a1ec4fb097a14942b142d38c720b4c12b542da85a0cfa8add15b0c7950ee1de83a6a87316742cb8233036550de32e84cf020a50d6081943385f609c2a18d12d079644941da542f8a5e19eaa16c341225a1182a15c52908c550a62938562a84f159c14b829b0b3950962b7856aa84707446dd54218086352aa0fc56f1ee9294e1738a52805f00340174add80862b7229fc17d0a7d1526355854894831a9452052bd801a4af2539c5ab14e51fd635387f4a4ff005c93f4641885e1902538c56f14e15076053803aa837029c02091590832024c827853115e5506616482aea82f1a243395141a282262a02dc02700b55056206835aa1631a2485854138c22165aa08c2970c7945168629145068d503e2e585e70ce5503634485cca447407c39883472446065aa05c1c924f55026135917ea80f0d8c0d29116a80b08cc3135403802e1b12a00c0171ab92ade3628ab6a7ff1cdc91d53fd8d12172a826d04d0d6d4fee0d290eca7f31a2c33b53f78b4616ac7e352a38d124c5c33a92a327eb0c548595223833a488a9f9c62d27c94fc61488270a7df0c0c35153eb807a00e411881b4a6eb11949ba53e78d821c8a9e6c689279a4c5a9dfc6c122fd4ee6344863ea76b099c391535f877a35ca900c4d1262d45ce00886c295eb054c09a45b7800e429222bcaf508ae16dc001801d22e648028c2cec10c5a3ada81dd0dd031d2bd69df845688cf08b456d44578b6e007406080bf08ae2bd4233856f20764cfc7e58fc5166b09ac0d28b34a07718b47718e9325124002233caf508ae16dc233801d03a61db49f38fc89e5b4e047c04af588ae3e04233c457017e16dc00e862d08ce461474944678c5a3cb422bc5b708ce2bd422b85710ade00740e9876d26bd2bd62db84570ae215bc57a4b61814e32fa57ac62d077602fc00e93b922ba2d841238e9688cf0eec2db84570ae215bc2338f871f06182457a93eb0f89119e31684571e0e0eec2db856f16c23e9a22bc3bb0b6e00740e9846720761cac3e1845727691ca63948190a7db1b1c9a953eb803a1b129f4c1f5271d48062b284e513da0ed41db9200a1c31dc43c690e0a78309a49e053e7800e42429afd35f1f9d4f9605f80c11c814f8e0a993dda7ba1af29adc15326b61af29dac193276a16f29f0c0170d854f7e328912aa7bb1bdc07b53db8b560ed29ebc69b02c61b3e3678812a4e7005c93953d3862e0c8c13953a7993e18b46564ae1817e2b822dbc5b7274d2b863168e968b6f001c57085b727a64f5c4c853d98c5a3dea9ebc5710ade4f567e7862d201543861dd90e0a7a72b842db93d527a64efa9eac5b727aa15bc7a7856f018218b477290191f4d4f569df8ae0a7a715bc9e8cf0f279f18b47984f0d9e1a18b479653cd8ce64f2e17b86a2a79314241f553c78c7e18e49e2c29b2515480619b83532401102e2d4840aa787001c2b550e1a1c20cca9e0cea704ca3c1a9dac67d26eb090431f45b78b6e4ed400380bf26ea16ac2b585711cf218b474c5375818202fc2db93b500064efc2b293c1266a39ec73181f52326139439983b50f924dd29e0c62d1c9e390480c8e6c98870d748cf45b7a7864ed400193c50aca15c42db8c4327814f169df93b4a7874ed43168003277e15942b885b718ce4f022dbc01b000618244f683b70aca13941da83ed06a6117423285b6a78313941da931906a6102422e847327094efe0038990a76b2b849da80bf1ca54ed6570862d27694066155826520314ed605f8e6095c34ed400d934d15c215c47a98f39277a3d52570cae1276a3d329dec1f527771b048c953b98c5a030479b8f071d4e4ede0fa913f84ca44fa9c5c3f527152b8600d8ae0a76b18b477d939700360eec9ce862d239e15c47bd93b3855641d48084e39818202fc71c53b1877640f29d7c1a526f14eb615593aba0ea41e29d4c62d1dc54e9e05f93a0a5bb4b747774085a0d202129d2c26b1cf5153613f854ca74707cc828539b80224e6a9d0ce530c5a39829cfcf39273b18b47a3539b86da468a9cccf4d272f18b47b753959e961dfe3168f6886e7)) (q (ReplayFast.packedGroup 6 0x295c9a0803683870994515804b1335056655f80e9140d01360c2818102b2266402687811789013618e8317156225fc0ac8c1503862f840a98985064605fc18b8c3d136230cc1378265009a2b3a4d8c159038630541558afc8387070c4ccc061133101564bf86bd0e1a01524ccc159066e2f1461e818502fe060418e83171332305415782ab13622cea4ccc15903ae42c4626415982b2007400b89e3177e0cde0c28181138905664f18158838701144f64159830a06045128159138a2eea0acc159077a0f0462e806121610566512818502fe056403086c50d721e3480e8c19074a42c41f68c1b1766025a0acc15900c242c403086b9203a000436b833718ba075c0e191dd00ee266219bc0610d8a1e341d283a707da134419b802103d60a9483d4bb383ae446a0accbe500c21b143c683a7216213445f4802103ae0a94909405582a604bc0ac8054949f161432f4a25944a01848588a4f28061e345d9946f28752ece0c0818318ba309493992ed2531293e030818117662fec62e81390782075c5274bb3a8061e3418e831728762ac626892f8944b06140c08a2500c201cc5e486b9203a071c0f586c50f1a06140c0807302fe2ac45da809707da4a548588bce956341e45e04a25830a0604155806100e62f0a4ccc18502fe06045588a2500a226625d8c07d20f526260fc907a8b43168484c405582a647f2026c185030201540268988974f16942e84b6d855647825abc1f311792d560e881c2968f0014564420980c20c9c18b85a7041201045644b2d817e26ea585c2ab0381284650880eb16dd2bf64c28c1517c24d6c6004af1864606141938183007206ea52bc185189525fe4c2897e94ab18b461f4a31974e18b45d949f3a55e2f0239cc739033526864d08c1f186d269e58489a7004a27ca4d0c1a3034e309a0f3c18502fe079a19bc18502fe060419b89a114622cb40278a54946301dc03d8af08b7f16fc83c4a13803a0642501c3b7207903960c281811592039403649e3863a0c5c27292f8938b018403949bb8302060c85749b387e241c24d7c379067d19c6338856a931b06741ae9116930f122c54a498581822bf219bc18502fe0cdc4c6898500ae266403e89ae930b06140bf8181130e01f44c2498d82fe0604029807900a2289219bc98d00a20cda4c6c185030226cc02b898c936b28445068645142525fe5ff862d180d1fde132826b188d17068b485bfa02a45fa2c3c029004e25fa1cac0ed01de278a19bc17f0302295c03b8a3083d345843c641e7968226d403c8ab4837b2f745ef8bd920322f52030c1c90aaa0c8c0c2817f03020c742b08327062e060c0f081df00c20e540de927500da001402085a30ad607a419b81b30b0e0de41a88571069e040c31486a30b7e17040fc855f0646197c0f389bb16aa2c2c5ab8579175d079e191831704ee06140bf83f50fee317c0f38b468b8330ac5d88c611872003c5d445878b4615ac2af85610736161c2e049bb830a060c50189bb00462c2a19bc18524ea0c8c1938183071e0cda1cac1850302000c03641bd96da0184193831d03be01240f081c9064606140c0818300da001402085a30ad60e540de8337836a00da0dec1e90b5a157c2aa8323030a158419381bd073a31244e2841f066e2f6c5cc8be517ce2f8c89481ab135250fc58c4c498ac20c9c2b886290b831a2439d45bfa8f22f6a1cac327063a077c0308185030201b402081e10b4600142b581e916da0724629830f189216fc26886890cea0a942b783950b82315482383a898ab0fc41fa8be298a706140c0806d0b460014625c1830072431c01b439598a62f942aa8561083e157c1938317072a2eb41b2833724360822569cad303853126193831d03c20c3c2aa8c218b464f325d4c1f324f52db60308327063a077c0f081c916da00140208be10b4630841918185064e060c624800f175200e401b90c7036931266dd8c3280c32ba4193831d03c2077c1ee8061076e31545d48c4b064606141938183007200dc1ae81b5070a3124926907117c20fb49814c5595d20c9c18e81df03c20f746108061039206140bf800f186636ec3618be10e8a446c0484c1f8356069c60f4ae9863a0c9c07281de930300a44c04337830a05fc19b4ab983e6065a4e2d2eb175e0d9462a47838022006c5cd45c18ac21554212832b0abe0e540c2817f18ae2ec45f68365066f2ae419b89b700fa267a19bc18502fe2712072c0e5076e0c7419381e107aa171c62d415989a20a940104155863a0c5c97c40e58ab61584195839f07c601841f085c70b9217040e483b7062e0394829874902b20fb419b8c1f02aa2f6a19bc1c9003a0e943c183250ed2064c9ba833682b3157c1918a150bfe15c432f8159003a44ac0e282a500421344574903ca25700743a2873d0ede0c9419b819308ca44aa0accc1f17b6056461150538ab61584195839f07c601840c2817f01260edc2b0855b06560e7c1f1806103920fb493392f696cb414c1d240e5830a05fc1938317040a02440e480e516ca51ea072cc2b01ca2f6aa3dd47901ca2ec461c912120ba45a2a3ccbed17322f748bbc1f522ee44825b2c1c916c951c60fa83f12321316e0e48c2516ca316a97cc2af00412d960c2818316c9316e5d68c2506460c9c0d98c3525f20d741b6836518b651c46295477822a121406f54758a1a) (ReplayFast.packedGroup 6 0x267e05e81130205143628682d90295266e21f83870679261623e80208d771aec0e2497f870a00ea2b1c5630766019406f40218042117a4bec00301291fde83681968f0724cc2b5478189ba05fa010c02128591d660108afe8deb00848bc46d9804251922b1c021288515860108ac68abf0084a1e455b804229aa2aac02128610f7e01083de890700849c2441f80424dda205c02115b90e960108a72872b008452e434f8042102a19bc02115210ca60108482864f00849734323804244b218fc02125350c7601092a0862f0084958427780420c7a139c0212365082601091b683fb008451f41e7804247320dec021235506ee0109124830b00845a641838042435a0c0c0210eb105fe010856282b30084194415586ea0f1419e40c5808a07f2030c0672645016e149812480ab0084060837b09420d541ac8055067e44348fc843f08e250a202ac34f06790136362878d17620ea2010c9e300aa0134010897f00b60cdc1db8061018a2f8c5f7849101cb2a54066c35d2371031602a804d0d8a1e340628c5f18b20fcc1d240c5809a015406286b70dea1b143bd85550ac2107c2af8985094a29544bf804d030a05fc0c1923109221d7c4d192e925560d7401280391759031602a897f183a305c60c8bd909224592030c04100c22b2202dc0cd02aa01542af89850aaa12942ad802108be016c2b083230cbe03141f386890c71016e2af89850aaa0154252855b0042117c00384d1009a25fc2b080c507ce1b0c35c830f0e6e1e1c20e81bd0fee016a02ac31d062e4be402a86d902b24264010805501ca11540ac856b06a20cfa0acc02109ca2cb418b8985064609cc0c18185221225fc1938005030206cc0308ac9072a27cc3fb88a481cb0c5c4c2832304e6060c010818522120c9c072856b03660e5413b88a481cb0c9c19181830042061488485670376056202ac5ab004215842d1805500c2169c18b8985064609cc4bf85550ac22b2402082090846016c07287f703e6079a36cc02122f611544d7427784ee25fa1cac9a1175e2e840d28ba284ef09dc07780ed13c109de4bf817f030627e40748aa482b30c8c18b898504ee00842aa83270d4608143c18b71072a25f43c086d90bb205624bec55f0646197c18b85550d4625fc4be8a1f168a2dbc58885d90af231824bec55f0646197c18b85550d4605fc4be8ab515ae2b542ec864518cd25f62af83230cbe25fc0c180eb142226d44fa857918c90e564bf817f03060e545078a1c8f07158419386270c52070e2b790a482b325fc0bf81830386056236cc97f0db230e23c0c97f02fe060c50f80ef01da27c236cc26b18cd0e564bf817f0306287407780ed13dd070e4bf817f03060e520dec18502fe0c9c18b8205012e016c0cd81f317ca2fb462a83a880b706140bf8327062e081404b805b17b906064bf817f0302060c434883b01d2217a072c985037a2fb2062c4590681015698a9038809b01340108181030a444c19b83dd00aa000c9284055809a00840c0818522260cdc4c2855f0aaa060c07280c522120152072c9bb004103160628ba100322e6a062c323063a0c9c18b800f001a2fc202dc97f02fe30d46068c3907ea054c0fc8aba80ab129401c833908bd013601089850abe15540c2818300b60154009800b009a2e6c88484a50026002c5cd8183004206148848bf912fe0314072849117f903964c28323062e09dc0c2818114c6012c4e040c592fe06140bf8181030603bc4ed804b134501560628bc7030600840c29109172a003402a40c5804201545e0834312fe26142af85550646060418b818304ee2f44252849104d6298c0628a0c80b7039402d80cd88fa008202dc97f130a0c8c0bf8181062e016c5e08bc304de099451580cd15a10396010897f030a05fc0c0801301ca2cb45fb81c317e903964c293d280b7008402acb2d176d013659680218db2016c02a856f01ca013418e8317055e0d5c1d580208db3039402686d907aa266c52f8c5080ab039402686d907aa314402a8bcb002e1e0c3c0835d15f51e0e4bf89b101ca016c4eb805517ce013436c83d51796054c2af818502fe15840c1839d175e02744cf897d00522bc44cb40559362039402686d907aa016c4eb8c51076e4e6c3c1835d15f62e545cc801700aa4ab43c1835d15f6314402683b72736039436c83d50302060c5ca8017236a119405f80de8f07039402686d907aa31441db8783234526c60c2818313622e7c01c8c5101ca013436c83d51776005c52f49b181ca016c4eb8bd9009a1b641ea8bbb076e4404072804d0db20f545dd81d118151b66072804d18a22ba42b0855b0db1016e072804d18a22ba42b0855b00b61b661f580431591016e4d88c2301ca01341ea89c5033a31445e38017076e07449548bab23a6468c36c805a938b31445e3804d076e06140c18a2f03a21cac877917306ba00e45d549b181ca01341ea81850306266c362877b0ee226c497f897f18a201341db925d0ebe30ba4d8c0e5009a0f544cd8c510f020d94518499b98a21e0e00e8017177d1e0662891390099039607284650ac2156c02683e10b46314457483e3168e157c19186890ad618e452785cc81cb03943c08c510f06266402640e5809a31442ad856107c606040c180e5000642aa4ccc3b723691e062ad8561009a0f8c628818503062ba45a383e10b46)))) (q (q (q (ReplayFast.packedGroup 6 0x1d925d6c2671a3115662ac836706da3eba548ccd11e960d9c7a748f399ba099c66747bf99be069467a47658cba196c5b08ad509fe0a7c14d82950632052c3b2886d10ce2184434886b10c600a411b818719a11d960bd865d0cb62d8456a829f05360a54150827b0f7e2a4406380c911e2228c47c88f311ea22fc47d821705ba12e42168631120a1a9c27c876495ab13fc2278ad507352a468dc8a91175a228c47988f5005232641558c9e975b001c5d78bad218202240808bb5030e22944538bb310fd2ed646088c311022ece11b80e91763049c74e4baf975e061c46088c3118a065411b802919bd2ebe44f81bf114d2eb6450818711792eae13282671c812e8e452802912152e864648345119903ae075891301d2224a5cfc0070202159c1ab833d108e212c426885110a6213c41e832d068a03bc76840eb81d603b44434b9b90da21d41a2887096e3032c063887296c3196c32e829f054200dc01e844f16c22dc423e8392973313fc02481df029e210402b883a972b02348604b7189fe00f401b844f15ab2b540bf4b6f89fe05fc56a839296c3197427f82a1053e00f401b844f169b2bac0bf4b479f2a18b47be4b45907e06544214b37848e3df2563c8bd00c621923dfc2b705820af459b42a98552148c3df42fd85220bf23dfc2ab0d9f057c36786968d371474291896e8b73129c26792851231035606a825682cf001c95c81670a9b15442a98007094706f4231416782ce00142b485670a4a14c429780930132089c0f584a30a9a3d5434d82a505e6071c10286730e7e1cf42fd867d0e621efc30392451fa218447ea81d30b711a6e2b4867a8a9b15a41329023054a19ea251c1670a62127c56341678ad2159c0b385250a5e128c34d82068947059c297854d0ad2159c3028b471c3638147178357094607d45a24b478ace15a40b3852f0c0a15340f988e307ea3ff47eb835709462d1655b827504ca236a0b3c54d000e15a42b3835b1c3607cc0b388e307ea3ff4a15860482cf15342b3835b1c363f0c0b382751dba099457f852b110e054c7944aff800e118a2a6c007168a07ac10385d515fe059c5a3854d1c0a379c6e38e11003a44fa57fc2070ad2159c292852f0d3717ec114820305e619ea2a6c54d08c5059e10385690ace2bfc29b816714d217ea2a6c3f303d6144426885290a5641cc1d4895b159e223c17087850f1a1a9434d827520d21cc43638813121e020c0cb854d22d12d1e23e8aea968b001c2b48567168e07cc0fa8b44968f001c2b4856711c60fcc1f88b459c5e1814297942a9677068c9484b2d8902117a588c5f328c6081257fc0070ad2159c0818acf020e181457ec29305fb0bf41384afb893205ba578c47308bd2ba627f856706b247dc2968add880605fa560c007000a15a42b38103020e2b3c149809904e22b047174acf800e040c9108106958f3b0475a80050132024c0f586e715922d846a44ab7958e2b3c27f8ae902fe2bac56e8acf09fe2b1c574817f15d6119475a835d156d2bae003845f0a4a118255bc01d156d2ba67608eb506ba001c2a9844f088e129422f846515ae2ba465f838907223b549fd8ee495d3113c2238ad708ca3b0475a835d034643b456ec47d1da92b5e75a8005039207440378d48958f2b3c7608eb509fe00142b38ad502fe11048c6844f089a111c1bf837d1daa32fc77281b70022068c40d88b511560ef41dd8d49158e502c0374ad5800e159c24e835b15a3149c2314acf800e13145754ac98346003c82646e783a200548f84437886e13d405086850ff61b9a563c1f303ea1d8255fc01f034606dc45140cf819e032c41d4abb800a15a41e483b1088a01b251fca3f117d2ac614c82d2954b001c00289290252515a548ce511caa326c72d836d034e22a2539c39714d62a446698cd506c629ca548ca6b034e3cec1b68a73927a15e449d4a6b916a22dc2bb88a894c72b6c0f082d70c75297ea30817094bb3d347a883bb1e91295e72e81d71a611c3e00281e305921c3a243c487068129562d681d9077e4c2a51fc8cb019e218a26ec4dd07651c3e036822d03c104ce3a2870f02651fb625a828d0fd928c61158a2b8592077a512c29d000a01c4036822b143f00c40d94a1d819604423e0c2870f81171616b85c5142308bc0f04a0f88560e841fc4a0d84460812503c1d11ae513fe00391f909fd27be0e98d5b0776357a4f1c9f51a95143e1558d8089ff13fc4f789e309b6143a4f1c9ef0a02281a0a0c719028113fe27f89e2940f001c23049f990e60cb443749f583a2074c6a94945928a03244264051809e014446349f38b36197a393c01d0e4d27c62b481e30b9608bc0ef4467800a01b4233807093df13ec4f1c0070f6927860e88f5d077a3daa43dc87b0b6a21ba4edc2f52195275e2b385570aa24b4c4ed84c1097e130c24d88d3118a210413a88c113ae0c9c01c8231282206d24edc56725a6489c00388cd06b2132c1c184cd11a606dc420889f0c7a278493e88c113b6192407685791daa32fc8948eb493c3159c1ac84cd000e0a3ca1a827493b7133442084cb11a62334003927d118219240768ee493af06dc44f857d005227166738d1904ce33d24e0c28b0af219524ddc221014526d605f847f004126c6293817e935f001484f49a3a32626860a9909680b7040c08384c900b5066e0cd907f01ed) (ReplayFast.packedGroup 6 0x10a4222844108860aec5da88f315aa1742479cbb50f7e208c4858917043a12e42bd8cd9030e091c46088090092077a42ac26904ca33b220bc4ff000e05fc29a852d0202105c423883d10a603bc273441789fe05fc296853501d6139c38180231746208c1cd841701711c0e3818cba89cf139c4e28703995e069465844e7873a139c754854383563af2273c1a309cd094627f800711e22114128817f0a6a14b408089e511fa193c7608eb5157e32fa128c4450882110c5da88f50a8624020d4c02116c2196c32e829f05360a54150827b062606a438184450882110c15d8251176a23d4480854311e11c0e27f80070dff4ae40bf4251862609ec150829505360a7c32e865b16c200840d48553088a110422182bb176a094457486a3128225dc48e85438af62712128c65b16c20c4c13d82a1052a0a6c14f865d004206a4222844105762ed43df843f067a150c1228251128224745e289c48a8733746678b7704ce242a15dc021087e111421482a105762132128c3130aa61a8c2ea8021245e110421f833d088611145b0865b052a09ec5da854304a2030c2e88bc31215150e0108441088a12e45df4251976a044437f87030e9e1f5c12885431216201c48b4543976a27145e281a5104e237c5d282e5027506a627f88a5107e228c45d817b030614cc91786a3088a11042018443087e228440d88a9116a0cf41728213097200945bb86ab138a2f24123824514a1008614f829b004206a4456851f0a32144c45d88b110aa22ca0d4c021053606a447c851f0a32144c48388fd10aa23fa0d4c31304f60a8414a829b053e196c5b080210352197427f851102fe0c642a189230a3e23ca491c7bf121e08dc157892291e700842898519052a0a7c32d865d09fe14440bf827b05420a6c5b081a90a8623cc5db85d091e7245448e891310ab198c3b2c4550c7d150e0148023073a150428f85130a86113c5d18941127208dc337891e8a87208c41c8831046e19bc4124541926a113c41544e7834e099c7ba439d96ea068c0d58f828353150c2a0853b000e00144238845107e213c28f851310ba2154337866328b6216c11b82dd05661efc3418b75100a06a43b3402196c2196c32e8007053e0a6c14a82a106320c843b28021108e211441f8815109e10c415d884d09ce21040f081df00d20f741ec80dd073a1744389c0271095139e15080210eca213c40a84310576213414f883f0536211414a884716c2196c32e8567030e139c31f90a706ae212c01388f31521139e14f82a1004220fc14d88450eca213c40a84310576213414a884716c2196c32e80070c62038427385d1978e1efa273c4ff004e212c2238b4c885739440d38e5a85770a8414f883f0536211414a884709fe001c002831906420edc15d863101c221445cc83c3108201bc0c3814f019e34c21e1c68903c10aee40a821d02fa09ec18c832110b61a9c15f84f5057621040f081df0b5a01243428801100a1b2c3b380a105ca01d4860884285770edc00285690392061c02985b500de17446b140218eca2d8432d865d053e0a6c14a82a104f60c641908bad0856229445188ad103610c401081df113e0aec10c84e71156014c389863111720f0c2da8d731b02099c6d14713914613fc00380e1115e053c25a80cb09de21845dc871289cf13fc2b3844702fe0e741cd833906b622bc19185310a5e12d4459887f1176139c51a4021853e10ac4568765103610c45d68b610cb619740038b6f004222aa5b7c049053e0a6c4518b610cb61974002831906420edc03781e10d120f0e2d683b70ad2172c1e188b888572dbc5d6876516c2196c32e80050ad20a6c14a831906420c4c0118823104220ac5dd8049179620a4037842b03c216b49dc8631106e172c1e1c2bf09ea1134342839d10020cac3c883c29797001c010c447073a0ce40104bbb9042077c40e818716ea08dc157882496df2eb43b2800705360a8456a8b610cb6197414f829b052a09ec18c832116de18c45dd88a5114622bc5e380cb193d2eee3df8bbb178e2f2c48880cb194e069464d4bbb8f7e13fc478882111f22eec47d8431043a33b464e84b504d2032408788670e06053c365934696df13fc00285690c7e11f45b78447089a0ec42e581e100de053c5d987bf179e2eec47b8ce523d633a25e7cbc7121a208c48d8869122e014406385af0fe92ece2b485cb114622e445588b5113e21842d789e117652f1e5e58267178e33725e5cccf048e32725d6d1b917592eee47888a3138a099c0d28cdc975b159c1ab876516c2196c14f829b052a2eec5df8bad1786229440d802516ee27145e48247178e32725e4ccef06c633c25e3c24704ce32b25d6c8f111462ed42acc55916ee2f145d68ce6978b0694670836319c52f0e5da855916ee091c6538bc1834a32725bbccd516ee334a5dfcb610cb60a7c14d8295121622a447a8bb5177e247c11b87bf8f7e33425dfc319219d2eee003829b05422b525dbc00715a92ed60118029104d1d96003829b05421d9456ac48101c11d965b0865b0cba001c0028567053e0a6c14a82a106320c4c56a835723721d944258847108a20fc2ac8237055e516a5d7c52f0ce5156654885590f7d1d9632e865b06320c843b281e103be019c5d74bb3818e1fd25d7c4ff0ad21a242e584510c5205fc0de869d0ce51d9618c8313055e)) (q (ReplayFast.packedGroup 6 0x168c34485cd0c720a6c62f931705ee056430a86a29b2b42c42d186890b9a112431c93b90536154484b8c5f0d42365430e8158a12f15442d186890b9a18e49dc829b0a4a421c527ca4f0ad5421e4ae896d119a0b0c383c4f10e0d41e610d84390c1d414e0149047968634040d28ce0a08307ec4d150158b5613941d64f6b9a3e075c6f14f2387ea46ec95a40d98532036275ec1bd08b93a961b283f124493a8600e8ea89cd3479c8d48f3a9cbb010405392929cb70d8c8cf4e4ba2b6405482b4c5184ce0662345c6890d160f9a3cbc49104d61e5a3e4c3f7247607ec39987c90bc10de61bc8c509c67044c01c4e1b93da16ac27283b7076a0fb49194af381262bcc04a4b8780062612546c1f9231247648624a83834606ac734468788761d8a301c34500f2386a142c2850c061a1a53fca8d14fe13c42798a8294ff2a3453f84f9170d2a3627784f509ee2a326cdc0892585357e2848d5e9b2b1a7432f83210c511b4600e86d09abf170c1f04d49830e2f02698cbb51579105e06380c911f506a608484170351345e11981b499772eac71a4cb78ad2159c96486228f2310b4352851f0f212f065a18b7706da0d947b14285896a0a125a7c211004648325a1ccd31eb6069c79d4abd994e2f0464d4a17865a13bc2374a0598da31e40d28c6e88d310cc277846893ef1a948f149c7896212e44fb42a1899e0a8432f479189de12c43d587910f4926065028981138d28160138023142d26f601f8b4f161a28145a18abd137a009c0748cb719760d8c65a48f599ca23d46754ce58346069468b4c15982a1252671cd9b03a6357a627c51b0d4a0ba43278c4f21a51a5e177869699ab08e49b84cb1897e1304a094caf8a5e317a641c44902fd0e8e82083a298cf16ac1d64c65880a0dd41aa4c61878a05fa194c5ab24aa4b5483084410651317e2d1941698bb01141d24c5b893a11dc0bf4c5980da4a3c03747658cd61d9262bc36321d229ea237c4b508dd3156220844f0125314e20083b098a30d641ab899b183d301e6038348989b044c0804add882a2b72625c50302fd2a4e2228a92989309941559022988f31fc3168c70987f4a7c2314ba787aa2e9a61ec3f7228930e6135819a986f006c00893a6986b30d400d8017002231aa61acc351942002c69b4c35802600346394c338aba42e2617c04524d930ae23184fb88be0d6c98f852709f64b4c0bf4c2786ca468a3abc2b3046e28ec3ab82ac821b0a04076810c8e0f1a0c383846a82bb086427c815c984b0bcc18b455b858e156a611c527087e05fa60fc52d0de92c165389199160a270c25e85030a5a266c0bf433980860e92194c5ab06520ce427183b2983b0f7487a4c1b86220c6c10145bd8782075c2de4c1988ae409a32ec65d090a469223ac47514e92a4e0468a92982f089485f81b297e32fc40cb4c158f4620321c9c1130725303651490e7257d302e86e8190872700f401b844f0725301e24592050669300626891d497ff0eec9264bfd834a284a5fdc0a900d92fe677184a11fe12fde91680de97eb130c06f4bf180f600b25f7c0ad01252f2e27284608cef0c0c5e545018a1a052c2808676979f146c5e7460b8a36182a5f6c233052205620aed11d009e057226ec5ab09b92fa63fd8a2c97cf10ec51e43fb885a0fea375c17b09e6032437541ad8af206b44e047dda1ca009c2bd87dc8ea30a740d946418c8201f4175875097cb10bc8434be385ce14840b14be1804a0a0425c810e96eb2eac5ba8e328f3b172c98d85ce869f392c7508ef31e463c2c9448f00861b26bc1a7430ba5ca44444dd430986120c2c186879d02212f7e24090fc8b2708cc2c992c088d312c4196846897bb163c3584287850e195a5edc5750cbd2f6618886a297ab19640bf4bd18b86189a5e7c6450d2d2f36295817093eb27d46a581d71ded28f603b821301451c8629087208efb0a84267812286e328f43be8370979714dc0b74bc7888e05fa5e1c44b00c1182e3278696886b10d430543fb8a320fea4ddc43d13752efe50e8f6503ae357250ec1d303a23652142c28514392eee065843b050a494a2e9c3b70b6a0cb42e9833b1b192ee679b8ea504d63c125dbc2c705e605625d6c1ab262644c25d2c57121b12e66265844102fd1c4e5da871310292dd613490ba90ab21543df4b45968a46c465f4b6f843e085c4684b6191c625542ec895a969b001c0028bcc968b215455fc26b19f52a465a2884694a3204438f92f2946b17b410247518ea2058a4f2c3210626430410280750baa49aa49cc037089e00f2491c5670c2e166a47acfa503563d12479c07b28cd1bfe4238ba30046113c411465b83ea236a2e8c9172092208a14fc5690ace185c2ff42518ad2159c30b85fa8353206c01b88ad107e22940038005020221fc04980e900f2320a010c4ff000e0a7c150865d0042094441f81a90dfe1114220841790360a5601288a883530a7c1508251107e06a40108b610cba13fc14a85d102fe10a42228417088212e445445d1907e229400385350a5a040407588b10c9e32fa20bc251053e206c14d88a3054220fc0108b610ad209ec18c8321088610fc45a8221057607840ef85cb009218c440480cb115d0aee45588b5103600142b4806f113e173c02985b318f509460d4802116c2196c32e8007053e0a6c14a82a104f60c641908251082e) (ReplayFast.packedGroup 6 0x11ac2e385ad0ad6095c89181df09fe030c02480630e3229fc292852910da21cc432887110fa21a443a89f9085a12c42ee8c4e8a5305e43fa8963127e25644a7879112f513ce344863900c2163ca2341a988da4ee43448639053606a42798a82896b15ac25a81de89e74ee423682cf0d1218e414d8061045e056425482f718be171c2d685850b2219c40ef8997096b22ac45688af115222ec02487908953168c344867508621a7c17286590b0a186c2a2446b86020bcc33a41a988da4ee43448639053601840d4861115050c2664b862d191106a6344863927720a6c23682cf00c2171c1848567000a001c4f8835700da035408081a909822bac252445b978a2dda0d4c0070202067401d81a9173d0c26236806127721a2431c829b045e168c2b5858505cb18a40c0c55d0cbd018634493b90b4618e455e8181061e172c32c8061086219e433a90b3062a11b416783df03bd09de29582f502e101869dc86890c720a6c236806101864c720b4c2e505d22d7a034c52f2795018655e8181061e168c65f806118be14bc9e64061997e1a2431c93b9053611b416785a30b962af432c87b30ec609dc03081810ad60c3c84b8589284a01a437585750b5a1854292866f0fd610a4252845b01ce0c240b484a90a7613cc29480fb096a11ac3cf879b21e61f5c4c189d516ba2d3c51044b5896a12c450c4529812e14a229dcb81171a2dac4e987a716b514a60bc84f30a76087c2c587db0d9a11ac2588b530a52272a29dcb07170a27545ae8b8f05d601e425886a50e4105a607385ad09f21f2c3fc87ff10021c6c3cc87d70a3e260c0b4846b0a7a12c44e48b5125be2bba0b4cb8915f22da40b489d08a3f0bd4a0c430981ce14ec07d82f525ae056403a820d0c1e2a1c54b8a9914fa264c54589df0a3e12c401384f10611183e30787d10fb61f4c85a86ed0ff619fc53c8641095119fe4c789810145190654d8a6705d2147c2eb86988a77025c350853b0952265454b852914b514ee33f8a790a762a2c5428a590c8228ca350c7f910021c6c3eb86a11307087c30746a1950e299451c899302d301e45f14061889608b40308067016e05fc0ac919907c605a4a3645298bb601ec1858df503463792254cb7f16ce2d644e787a71715060634485a30b9618e455e86590f661d8c9dc846d00d21bac2ba82cf053616b42b380052132166c223817f0a2210c413b8a150952025484b818112b225d441b891b11da01ec0ca85db1be912a60339458886319e429486748303060440087d7086220ac86489548863060440087d70fd610c410f858a886321e44b4883312be05e421884a88b1710bc307418194f21f2c3f5887280d319642ba86890b46172c167829b0b5a162c0c0856b04ae42b4061804900ce0f7c03486a10cea09dc4d487f510ca205c438898310f126a64ac8975106e23b44c1c07b20911ece27f830f13d51d8e21f8c230306317a375c6890c722af432c85750b46172c9dc846d059e0a6c2d68cbf213215aca12830f0b12425c4f587b30cea317c13b87eb0c2a1494214844b094a039c3b180fb05ea0564106898313522c9c5958b1d162a29244fe86a509620a04591851f0dd526a653c87cb1489260e3ff88010e021f5c3078b1b13f626b45f08b128f6715d42d686ad130614bc0bf84a50852112c07387eb0ec71d8c29d87b30fa61fec33f8b230a422aaa3d9c7b30a4226ac8648b208f672aa43d98a9c8ec71d8c5218b1913562c8458f8b2309f212c429f476393521d8c5948b0f0c822aaa4d4caa3161a19045924763932e29e43b187f909621c6c5508b0925be26a284cc6890b46172c2b384ff0b36111c1918caf02fd265e0bb817d132d27ae2d189eaa12f471c843c2f104e109de17982769b2b31e409c8cc68d0f14643fd8686997f4ee423682cf0d1218e414d90fd04ad2af69dc86890c720a6c2368a83a78a43f498e47a784421e9a215cabd150610aa254c4a90ec52f5603b8e269707054424580eb01de211a53cc4f10cfd1d8e35384f10ec5293e11786289437148c9eb49ff8a4611a23b1c7630ff619fa343c17d09561a1a4f5c54f09fa4f324c1c30104ed1e9e13f81950fb91c665ea86288c2b13f4292817e8a8f2f045e28ce6835303ac0d48713196618b465f45458a8a05fa236c54708da122c2db845e8bcf4fd431445478b461a242e686390b0a151c33c90990ce9151e236848b21fa4ee43448639058e1852236d0b10b461a242e684490c724ee414d846d0a8e13f42f3817f0a5219d430ec2c704ad179e85885a30d12173422486392772129c32c84cf0982187418d82d1058e18a433a85e70ad625748438853019221d230ed3b90d1218e423686158536095a2a3c29b0b46317c98b82f7058e056430e86150cbe15449e6446d8b461a242e6863927720a6c12a8d95094e11b462f931705ee056430e865e8a8b13fc2b5446d9b2a129c9dc8255018642c42d186890b9a112431c829b0b5a13f40bf852508da2574527446d8892129c27e817f09c614942958c230a8e151414d84b1096a2e0c33f87ff1002200c3cc86cb0e3211b419583e300921e9c53c944b21be27fc4f58a1b130601e410c80a094f32f7453c4b8385362f745c14d95a77209540618d952162168c34485cd089218e484b84fd02fe130487e50998b461a242e6866f0bce4a8a84bd3b904aa))) (q (q (ReplayFast.packedGroup 6 0x2e643398631083e25a453884150c662574103812311fa239c42980e10bb203a40658e3e85933b141358f7e8587159c1ac84cb0b1d093e06186310c6a035c4b688fd10ea09f415f824f145909e64b7815f000e09e41648103022a13242678ab10c7909e617482c312de057c086869b11ce0cbc1778de903ea055c408871f02c6039c1358278865f043447384ff000e01f403b8953105e1114568817e85870b0c00282e917220262174c96f02be2b3c164c2750c96244a161c15f09fe001c161817f05922b444a942c989fe057c161817f07da06f429c42c392de00142b4856718aa24dc0b383ed0126112c228833d128e4a344b4832f0bae3eda0b3c00518aa24dc4a9834b087e11143bd833d128e0244837832f03d62b3c76191931ef9057e086869b09fe001c0af8f891eaa0b0c0838ecf01d60b24077825d10a625bc34b880d0d920ba42da8fc30842054c702848d095e3f2c0b3817f0a76254c599843f003a0cf47dc453b800a15a42b383ed07e2024c7eb84cd88a217ea257c4ff000a15a42578b3307da0ed41d8809309c6112c0bf44af9eaa007400a8fb925aa3612246cf891eaa13fc002835d18aa2a540bf801d002a059c7dc8d8506523f2a210c15f1e290ba62b384a7099213342678359067e24dc4b58fc31f720d8c32a42c982be3c54086815f0586001c0838ecf05921a6c48e8697101a1b244898b8302a63814174886902522454335824512363f0c27c848d148210a486181bc85d313fc00282cb2896053415788f106260bcc2dc842102450b264898b83000e15a433a890908be3c54093886901ae1432161c15f1f120434003856904ea039c56781030526421c13886750cf60b6c78a82c9024e2b3c0738f551f121a6c161869710221c7c0b181f31592219467d899f0a190b0e0038103159e3e24477887d03ea07cc2868fd71582381408a840717e509162b3824484b703bc155892682bf001c0af845e848b0d64266858e82bf043434d80070ad2096c122867502be041c48e89130d2e2034364890905522e0c06c88f10c622464256928482bf15a41228675021a001c13a80e7159e040c14982710c620b6c188831502be0b0c15582c9926223740fa81f314350b0e7a382ab0d123eac0f081d31185057e34d853b02be25bc4bc871d095a4cea122c007048a15640834245854a096c086869b04ea247434b88110e3e0b0c12292f30b7e3c1a122c25b04ea04344898b8301b223c426482451e8e091c2408e6c848b04340a98275123a0bbc34d8177000e001480c902303d607b41218de71ef6026420384a28487090c12289f685871a6c13a891d0d2e204438f82ef1d82058c03a81f305da236a12dc10d02ee001c12c82e7020e0ba44b780ef1d82096c25782c911ae3ad40e981cb1812156c4bd82c30d010b26760800505925064189831505e6077c477819503e622ec6e384210365156e75a82cd0d120abc774831503a645c2257c5690cea24c411b8637120d0ba634d85690d2e203436484af1d820ba412d82a90cea249c318892d095a194a257c0e901de214c06c823911f90ba6152869b0d2e204438f880d0e02204c35282e702ee3b0475a816304b601d40f982e905da2364123824516ea1d9c24481cb1daa49640e042ed85e6306c15742e9858e0364157831305e6095c473884301861f62086c893113a156c44882ed04ea221c174864f0c162034380858b0bba183c41e80eb095e0a04086810f1d823ad406181a3048e21fc44282970c39183e44e855b11220bb42c585dd112609d444382e90c16204c32786a501b222143078275110e09f46028ec11d6a09143b381ed0396067c441888110fe0a74612460f912609d4443864f04ca3d1c123848116e91776152889304ea221c174860b1022193c352851b000e311476780eb107a13242da8fc3091a4adc23181bd1e2a3f2c268866b08521c44505889a8b6b3e2427f8567263e0d6c0bf816708123f2a2c5c893113a0bb413a888705d2182c409864f0ab622443528007000a15a433a94570b1603ac41e80d9110a0acc13e8237188a3e247aa8767041a072c0cf888110fe17143a88031112e088440c458f89fe159c98f89b106b5162e003800528ae09d44438ecf046e18dc44242ed8ab6224444e88930a36001c2b480e7159e041c081888305260bb484386750c62226432284ad182a2f3a2c4c5c50bf9156e00392048ab345bc8434545854229c43be453d865a06a2071c63101c514ee34d82ef0d9d14ae2d985b512e914a645a893b11a23524480452796c248dc2ee85db12ed13ce40f807911c512a67158d2d0782383a236c40702fd10b61e089ef140a009c40e429b954a04ac093889484db1aac354897283532f040d481ab03463e3a0d4c45b1a0101862d686892772168c31c829b08da0b3c03085c7045e056416d846b09520bdc62f82f50ab606a42938443085a16dc2b5825703be0d0427f80490e3205fc5cc85d50c22133c2609437036a037c01e835900c609b448588a9126e212c07684e684db14ac294880b09e622bc4de895d122221444c0826c8a5722ec48e87130ab114a634c81570a36224a279c7fb0f1e29e43d2894e885b161498841a9a77211b403086890c720a6c0d48585150506a603093b908da08bc344863905360b3c0ac84a90ab60bd427981a908a20cfc17b8c5f0b46) (ReplayFast.packedGroup 6 0x7c159888711320a0c25684211106065410881ad1f4e225c2be844d111510861418301040e080c2f6820d112e15e40d6841384ca3f42159c01f02ce03bc48c84ad0566104c46d8301040e080c91785d50bda089c4878917104615e403c830a88270a2c00f855303d6084420982b1082a1a8c18a92cf122e15e40d681f31c5110562b485670d3e056430c80b30bfe110401d441384220bac14586a902ee10a435a87670d961fcc51e89c11046114448b42b382ee154c189832106320a6486086a311e20acc46d434b84ea0c1c0b3855d0aa6048c189832106320a6486086a3069605dc07788db123223c4159c2eb056623040c38f4703e6379a159c4290ad2077c0f085ad07b2184c2e589170cca1ff415989088697221c4418855032a3d1c0d58fa6865f057c083856704be4c7c2ae855301b20134002856918aa0b2418086a3080e07fc2f682750126165c07580ad089602a409181b7067a1e7418c81e1060e0d2c077888b111e0cbc440434b921e242c460832f868a28745e04307914a03bc43f415f820e058c12f8553009a00142b3815f18aa0b2418086a3080e17b40498597015a3b940f481b714d5057e083816304be01340af8301040e080c2fc8225044e3ad47608dc702ce3b940d2887f115a01e440d415f82be041c0b18ecf05c223741558ea685c33b040f98dc68593001404884450131057e0af804c820f01340038106858b12b4255893c82c7013400381070ace097c98f80d9009a001c13a846308be19bc0b180eb09220b1431682c91e16221c484812710d10b1606b9331063247a20b1c64d02c50b0e2b4843f0886172a0b1c275000a221c4848163121e48bc22288db1046024403b8aa682c7221c1708163154e01f41614163910e1474002807518aa058c485871d09560d143d18492858701e446d88230602513212fc00708c6117c23981bc84b72adc771424f800a081410382270125085e331846283d31c0c10b81e881d72e0c075883c842f068c2a141e98e063aa40d38eb281b3013400380d9020f041c57e810282cf159c2ce844d24f105060a081a70356375a0b0c1f303f23e920a0cde1034637c2086c141021a37a20a0c1f303f23e1a086c1f51c050366086892704ea244c11e810d01b225ac02681610cc60504493896d05721a9c1618275122607a444982e102ee15a47678eab1d6e3b1412f8e9d024e21d410b81670e361d6c10681cb033e233445887eb05aa07840da85910b95085e03a81f311ce0c049178203044e254c03c882e82cf3b3c13a8913112613fc0038dbd17c6254c599816728d2060a0a0c92712da0ae413a8913112603a442984cf0bca030c10b824f12ba18fc278945d0d0621d440181270281085e449827512260994134825b1e0d058613a8913124e224c4b38161060e085a06cc275122604344938893009a0b1406c866312ce0584183c12d27810366328863b112609d448980e910a6194406c8638858b19440f4810d124e224c02682170cc60b1418382b7176221d2183c6510c750b1613a8913124e224c11b88fd056e21d409381ee856f0b4487b8256842f09d448989271126259c0b0812d03df3a6c1338ea683d3224c086892705c205dc026856706260c8418c827b004225ac0f7885303d223f41478297122603ac4588245042e0adc15a82b910ea23344b681df00c6171401b859909cd0916108821f11ce28d44b4421789761aa43b3854b0fe6007c18384e683d309d41208021021a249c02681e9122507be010810d124e01341498299122623f40f4c23702c2198c31d4161924e224c4b3812d1e2a3a741358efc821b224c02682f70cde259c0f485170cca25b4275816112d60084137891305ce432c47e82bf04fa04320b0c2451126013417b866f12ce07a428b866512da13ac13a891301d60b9c1418853042e043415882bf058a23f406a8874821b1a9c0bb86830ff2201438d876702c2083403a81ef0219085e353817705320a7447e88b1057e1a0c3fc88050e361d9c0b08211042e01d4473874911990916449804d05ee19bc4b381e90cca25b4275827512260b9c26b41e982520abc165887482bf19bc57f410d82b2306c473404d82be18b402640cb91de1914475404d821a057c06581e9009a001c08181070526421c1388311062a09142b4867b0cea1a240f0832f000e040c00284131ea2074422f90c3037a2cb41a58d808827001c081800503a6075c6ac845f218606f4596834b95ca02c402d432f91ae191446942458ad219d4003863108bd013624884ff000e00142b482751d560ba495b846308be138413c8e9d1d8e134423284c7037a18c459694450cea38d48688ec3054a006482c9025009a35147658dbd07be2fea0f4c0cb02be043400381e904ea091417482790586118a174c6450c92247213cc9790c9e2462122c275000e3b141648b83123a191422f891901b228242f241e9800e15a4567810702060a4c84382710cea19ec188831509a209147a581e90d123efc0f081d3117907a67bf84ff0ad2159c0fa81f31f8237ec302841b080e0fb4209817f1f76045408c83a91ce207a467840cb82be043400385690ace09e40658acf020e040c4738293210e19d433d8927048a3dfc0df81f5119a16247e040cb92de13fc00385690ace09d44898647059225ac1ac835b058600842658bdd0d62)) (q (ReplayFast.packedGroup 6 0x342c01a8553085200c4174849105f64b8403a8170858b49e445d88b7103622c441f8a6b115219140128d188513336c6728cea848b00142b380950882165c122410f8512087405192e10dd225ac38082c5021d0d2e014834a813f214c425809f1081156e5d088c48a9706dc2b485cf00a2150c2a3842b0a96156643188bf018e21022a5c569000a0ec44fa853919c616cc1d089548a8f22d42d9889e8a87354c256850f114d0146257805110c514f670f8e0d077a34aa29dc8d11182218c461881d117e233c355822105ba05e409587568a73252449489710b66143a257c539009e12ba29cc81700a621ba295ca5703a2074c69e451d904608dc41245198416255448b892b120208dc96544f5868220a4413853d105913ce1b281a31f2d139e27f8007000a10fc04a82050636133e0a580d708bd131e2b483b70b96159c19e859b0076131c49d890b127e237c2d781951f4633a40d58f42898f15a41db85cb0352131c265883311d2245c01381950a8d132e2bd85af1fe60d9468a44c792ea20dc48d88ed0af6009c0ca8ce6895f014441442178a56085a256cd731ac6068c63d40578742233a028c05100ae20721fdc1e307f6256224acce307e23682249c81d004a2102246c231143d10d60528221042623a2210c86317362efa1fdc96d11aa027c49f41e5800a114422180950892113419e85690762159c98f8adf045e187c119862101b2057c15983f9118a1e0c49a81e511bd0fe601381a917822f1450288f51a1634546738d0f03b20f04a38434b8afa2f04170c1d31a290ace458889f115a027c45442b184520812147c0530b661d82126c29d048b00e40db421791a216bc46a41e580a601ec4f78d2a81b320bc40e882b104e027e1a28bbe806b001c10b8034809b01342d98921088e247a026c2b5044205f411b871714761f5c3a781e503a6093201ac0350042154c0188303000e18ec147829928bd00d62a9803127de1754181800704e2036430b82450cee4b34a2f8075080e03ac0ac80350d1a01342298391165a4a02026c5750ace4c7c21484ff088e166c0d9801f022601343f5814905a20b2c02482b10616027c4b4895512761b943c983fa856315a42e6882f104620cc41b882b104a209c40e8821068a16c411b8fbe809b01341588833102e20dc41588270d5605e427c8a2d0a3212ac91a42b1861621e44ba8955127613e451686a70d0d098e111822b053e1104491425b828628b4028880122be20ca122c5690ace111408380890bfd084616e875681b300c406c92cc82df15f47d341078ad2159c222944d0bfd03662ae865f01b200c418182710aa64fbc2ea8567263e10a40a88075080e03ac0da8159056203bc0f592e30112041c489896b116225a44178283048a15e4108817d04c5041e136810704b624644b988350c9a05ba131d08d0616098c1ce428b8d961e543eb80a107f20efc0f2416f92ae00142b4816f0af624f422383b1129a0a2c7c48fa11e0e0e8415586be851705f410f827f034a069c7aa89bb04bf0984999425b88520a2c12f890f04b62552145c28b104620cc3248579043e318c7d390f11fa1097e214825f088e0acc485825b12750ace10e83450ddd097e12f890d04b6252a12fc17d0a3212b4214815d04be198c1598649122e0d2c48d42b3895a1ea424a84f50f4225d43f389c084bf24544b8825b8c9208462bc816f9f4e3dd40b1c1a30615041e1368429114a22dc45688b5103612b4324851902fa041c22388ab069622e40ae86631165057650784e922f9041e4548a6b068a3fda077c407000a15a42b3809508a217fa075c407000a03aa06cc55300620c0c06c40eb83fe02bc04a40d981ce05ba026c969105e25b4972887517d21f4a01ac6170ace44542cb8391036500c62b3804d01b2097c2ae931f02c6041c01a802104ea197c12d80eb0efa179400f82b30722166c01881af01de0c04917841281df030c21480050ad20b24108869f053e056421f82b10d1a09542e5863f01ae01b40f180ef1032226c42f815d110103be0bb851d01de245c485890d123612ac1a5425b9dba096c1648dc705c2220c210844308a213ca210cec11d6a159c21083ed087e1104222899b24462b5c2cd8ed50e4a48fa210c5690ace17fc47183f71dd5096e2a980050ad20c0491786a30826248c22383b104b5104e002822503662fbc1014373844a08121a5c4f50d5616bc91a8684860f0c1c441807b10310cbe22383b0860f01f403c881e85671144010815f21f6345a108c2111106222c40c88970566223c2ed834500f63862159c2130852001c0028569087e082c44693190cc619bc44d945709ea16bc15c868510021b2c3eb80a303f210d2108c429000a15a40bb851d01de236c48b890b10461aac255807717ce1b9436587930f560844487843f0416243498c84f50cc6246a108c5db07f506b60028569110e220c0ca81ad089e11042238819111e0ec447941ad912e159c445859b0af605846f8415f88a2113401d4035865e057c08381630ace097c98f855d01b2013413a80eb035a0a74091801f006a00c410880ef1216208c15984430c06243a159c90b1232159c2cb8917036a15dc1128fa71c5207cc46d4211858a159c443889911160a0c1088597112e15dc2098fa6842310a42218d17111e15d41a28372835b09d40b383070696) (q (ReplayFast.packedGroup 6 0x31b463e814383a60eeca3840c780f60794228844d01c600e40d980d908920cf42b48005088600d42b3931f0062001c33a80cb05ea5124a0c825100da01442108b2d013e0fec1598c35176a050c2568d3118e231b4063915c81c7060403d844308a200d4018800701c6032c128845f1a2e2cb40af932a81c7060403d81e501b211442248035006200142e2868d01c601bc19741e58c3208a40f240e3889211445088051000a01bc2b484430c0e159c98f815905f60bfc30280950c4a038c0ce8591043e09146bb8d990f9234ba071c55d000e057c0b381250c66038a0c0c0d900f611342288449088600d42b3931f000a0c8418c802105260a740f0821f02ce01bc159832f00a2359c6bb81a51b3d058618c831320c5036603d844308a200d401886130d12032e2b4867505ea036203dc5670aa600c400380cb004201ec22781610b36123411881b3015a297a04fc09f109d058606580210301041647a82891e8a069c7b9407b819600842ae8bdb00f503e669f8373147d036600285690cea19cc13b9209012a0c6c102407b806200d42b4810500f650342b485c90a3e19d203dc105088e10fc1db8031006a032c07c80210ace4c7c002807b0792036403581c902d20a2c506859b0a4e02540b0428b8ad20c5c115867505ae05620b0ce271ffe3fd41f98161232105a6188936881b310fc2a9803109fe001c00280d9012a05c452f8311099d03660188035019603e427f800705fe081418d8b2d029501ee0828447006200d406580f90042159c2ae807b021e27ca03dc0310ace4c7c01a80cb01f2041421f844702d2078c06c855309fe001404a807b009e10840a6831102e101ee29388d7119a234446488c5117a146c1108ba100f62f920b4c1e302d2043c2938d9706e6156a0b4c1e30ace166c01d82b31ac231e40d18d70820b00c401a80cb01f200842ae81050cbe0a0c17481e3065e0144145816906e735940e98da082d3159c98f81e300a20a2c5df8429011e149c2208373095e25dc4b488331276252c48b816910f21a9428d817d0956182c27b90e2895f16cc4a885d911c10dce6d18d731b02099c32d408f800a15a4103808f00ea0ec467183f1105625544a185b320910a2e46b88cd11a223043278da50516175c04788c880a312bc02888c6865f13fc2b4814d0d1a0b2c33a42e98aa600142b3806f00da0b540f083150456088c0b8859b08820252141c56927f909e61f99224820b00c40658021286503e601085670aba15a42fe85fb080e0bfc2208203044a27ca065c0350ace154c0188569019617f42fd84072451032e01a8031019603e410f80050ad2041413c82830a4e0bfc1028a0d021e0c8493c82e9088e0ec403785cf06e60e241978f751b3e400452a9008865f15a42e7800500de0cbc30488331296234402989ee865f3de47d58da3034a0cba1b9c567263e157409289b5072d0ba60188035019603e410f810504f20a0c293810f24f20bfc5068207000a114c01d84e700d60ba41a28a6b0b1625e42eb8972868b3e9c7ba8d191b3e068c197c1d11c950ba6002806b10e220ac49a895712aa232402785771b3d0a0e2b380f9043e041413c931f07da10fc2208283011f023c10342838ace165c19e821f05063e9c7ca8f9d06c6250449d82c58bb2237a141c33d043e0a0c1628f5f1ed20d8c0fa88de8507159c2cb821f1fa207d447788e711d623a446d88df0a360a0c13092490ea50b162b38597067a00142b481a514d60a740da822b00de173c1458bbf09663f9c0eb8d908517235c46885d9117909e62b3931f1ef63ff47d68279048a0fb421f8441067a165c7f4900b003a0d8c25981a5068e454c0c742799f5a3dec17f8207141a043c03a92792016069440d88b514d6227c223828f1155091600280950ace4c7c00285691c5e3ff47d681f311ce238c1a283f311be0cbc803421f851609e44b54105888a087c2938105053a1232082c44f0ace165c082858f27a904162b385970489032e2b38035263e00c42b480cb089e112c2228597067a17ec0828939043e149c0b98245917622dc4588a6b0c8a402a10fc2ff232905ce47a8a731ee504162a98007043e08c40db8105036a02b456540cb8ace00d42a98031000e15a4065821f020a0b1401c8391088217ec087824502e60c4c18a81b4858b154c2b48567036e165c22085fb021e09140b98313062a06ca145c2e912de191c489421f85f64fc2087c2ff06e5032e2b38035263e10a400285691272032c22084470bf60ec4162810f1176206c45a88b1115a22ac28d82210c8a175c3498ffd200e203c1f9828a821f00d449c80cb08820b1493c810f12ee25a441988570c8a0874011858919ba0694676410f806a24e40658441058a15a42b385fb06ba49e410f85790b62162442e810f0b32213a2c4c0230b1116c641c882f0a8219142ccc5d720150b162b485670bf649e44bc8973106a216445b89570046175c14440cb927200d416280cb0b1f162c4b9857b1279162e2bc857d1275032e01a8939058a1c4c93c8d190196043e429885d0c8a2162065ccd919ce067c2b3931f1a1600d468c89c5085200c42c4897312d620d448c849105f609c408789e503e6032a2c4cd19006a162441c8645105d16266738d19138a10a4018858912d2244c17d827504e2039c4f292e103e6239a2c4c567263e) (ReplayFast.packedGroup 6 0x32646358c9f193632a4025915c8277218c00380dd0ab222fc6358c9d193e326c5ce82bd0096098411b813b0d7505f601884ff0ad21a2403090b10b9a12f4641410f809a00e401885310ad2078c08781df14560c4418c868f036619d433c80311852018426086a30abe248c32f404f809a00e40be80ff006214c4423884b102a20ec027884103c616b4087884504fa0af413f81df14560c6434788490366216c16e883f0d4e1f2c10e921884ff08341158223045e20fc54887dd10ad043e0f180310a6213fc00282cf2412077c18a82230be608bc0b88061262e0a0c04a84851845013e4258815087620ec01c817d009e0acc160883f0e2609fc08742c189fe001c14b8289036617cc31a8bf68567205441d804f04320724425843b007205f400380dd108a0acc389883f058206cc1898319004205c4904885900ea212435480a10d961c5a160c31b044a48245a6410f972e043a159c27b18da091c63542a3999e0744637427b99a20744638425f84ca099c2c6416784ca1f7a087c2c10432013c0528c6f04be31c207cc9190afa242a065c0390ace165c0db88a5115220fc40d8a6b116a00948648ce719ea1f6c132870517c1023e01c85670b2e06dc0f1808f115220fc44f881b14d62184012804f18f1023e0f185670b2e00e438987bf140a163c68a81d7118233640eb801519a9013608780f9019600c429884ff097e05fc226808f04da0f2417d80fb0ad200140dd8447076210a41ae80ff02ce482433c867b06064b3403a80950f3a4c6c028853b0c7a27d4671853908fa0acc9f785d503fe0ba4257815913de09ec486804d11ed059e00380dd0a6213fc25f817f088e11340dd80050ad20c4418d831902e20fec04a81b30f3a059c0f183170ab20a8c166863a854727d40f18051000e03742a5853910de04ac490410f81f2032c01882fb01f613fc2b4810f029a48ac8ce410f89fe001c91640f9811e0f2401884550c79032e1e4803105f603ec2b4800509fe14c425f817f088e1134003806d00de0b5406585cb01f2143490480e108aa19ea07cc005006214c427f84bf02fe111c03780cb03b611342b485cb0b5a01b416a8049011e09b41e482fb01f605f421481bb01fe0c0c3318159054605c403a8095021e175407c84af0ec225cc42b8955091a252a257c17d106a20544158829091b12ec289815c85d30acc3b0882b074220a2159c9550742252a07cc8310ec225c2065c005006214c427f84bf02fe111c037806d05aa06ec065408f800a13fc01881bb0a6212fc0bf8447089a023c036806f05aa0a0c065c16908420782047c03109fe14c425f817f088e11341418021079200c417d80fb0ad213fc0dd8531097e05fc223844d000e159c0f182b30bf6032c197863100a2037407c852721b2197c2ba82d9011e2efa16cc8c911a2175c46b40f983c603e2159c2b3062a00c42b484ff037614c425f817f089a159c35185ff01d648a2159c1e300420f2401882fb01f615a400284ff037614c425f817f088e0ec422683fb03660acc181865f02b20e1c34681810c7e12040a48051176612b41748c468567078c018853109fe12fc0bf8447089a06ec00285690ace17ec15980cb012a149c20b805105b2053220bc1e31a5a0dcc5ab8d7485d3008427f80310a620bec07d83fb0366078c2b48005037612fc0bf844707621134181865f02b20e1c34682e903010f2601882fb01f615a400284ff037614c425f817f088e0ec42268417004218cc2e5848d00de0f242f987ef04ae18d402882c706820fec0d98c470302150c174d09d042e0ba21fdc4bf02fe0c9c1c881b487930014018853109fe12fc0bf84470376105c22685690c66172c246806f05f603ec2b383c907f61a7c2fd4417806214c427f84bf02fe111c2268283006214c427f84bf02fe111c0dd8005082e01bc246c16915b6108610f8170882f00c42b484ff037614c425f817f089a159c1e485fb0606105c31c8455219647ca20bc0310a6213fc25f817f0ad206ec2b3844d079217ec0038637080b198c23043fb806213fc003856907f50f2601882fb01f615a400284ff0376001c1e4809502ca2c441fdcbf7051611548f943c980620bec07d84ff037614c40038171259a0c4418980cb029a095c1a2c63701bd06060f18841107e213417f881480f701ec0c08866862f10ac295889e85ff014c4f784ac85f700c429884ff0376001457982ca85d3008c41442cba53e00c2159c2ff040903fe07f8030852b0014225806b07c90a4e2b3840506ad0a2e00382af05960b1c06e42898ace06cc0db82330b2d09162e282828063153401884ff02fe001c578417d82fa05ec40a421f800a08b4111809483ff00142b4856703fe477a0f2c235289d060603d8417108904fe2b485670bf6081c2938e6b1b6e39e413385be81c71c4c40d8295107d03663168fde819f240c422890511f61fb443340c78a8e22aa04fc02104f621cc4b1896109f204fa03dc0cf16e2214201ac345201500c60188007000a154c01a807b08861124228844d01b2038c04f831306320084508806f065e01440638bed28bd031e01c8567263e059c15987131409027e03d8451089a038c01c81e501b2112419e8569000a110c1d880350ace4c7c01881b3018e1714346806f02b2027c19782b305fe2ed402884ad0c0a31dc6398c7518de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2382075c87f1036228445c88ab116a228c03b82bf0b5e10da06ec56907be172a05bc03509fe00142b4856703c602dc2e385c901fe03ac07780dd02fe0b0c04985ff08d61d22077c0dd01dd03ae05b81e30b9203ac01880fb02762f0c54780ee827703ec05b81e30b9203ac07f803109fe15a409f843f02760eac33993cb0cf104fe00280350126081c05b81e30b9203ac2e380310ace166c09f816180424a2a075c031097e03aa09fc04b007649e400280910116043c45088b50bb622b209dc6f507c5043e2c7804c81ff00c42b48525175d03ee0f180b70b9215a4518822b086219d45ec81de81df078c05b85c909fe15a4116844b145610c40bf40eb806213fc2b4844706462ebc0bf40dd83c604ec01840b783c602dc2e2822f145615a433c803108aa018205bc28303c502d6183888f105601dc47140af9112209403b88dc81170c1c0fc88e2809b0504648404b8ace166c01d804b0b1e23d47b9404b8ace166c002809110fe206c4508a6b17a900d605b804b006200d4026808b0ad213fc2988567254e001c94f8d9b02e24b3422a80fb0bfe0c441898527245a2fdc12b807b1c9a39e415580ae809b02dc01a808b04ee012c07f80310a6213fc00380050ad202d40bf844f08961144058833d01ba01c494f8d9b02e24b3422a80fb062219d402685010c66038206ec04b006214c427f80b502fe112c228803502e2036e1418168816b00c401a80b4816f00d402580310a6213fc222817f016b126494f404f809e05fa047c17f0986023a057c13f1d31023e05b80b504620c9a045c035006214c42b48171259a0bd433d4089845218f2027c4bd011d00d601880350a62013c1818afa809f012c0458567006200d425f83570a62157437a84c3098212f4044848b09fe001c2b48605009e0c9c05380af0b2e149c9f58319052e0584897947500f63a5474c8e791cd6397c7458e8304ce501a057c04b009e02ac0188035011615a404485670c0a157425e80610c4d013e025808b0ad202242b38605006200d425f85310aba1bd426184c1097a03fc0038005009a08d44df86290b3a08a414480e102c214342e28bd100e101362b385690c0a0d5c2cb8527036e05cc45288b714d622ec323900a806b012c044808b01fe00c429884ff000e15a42b3817f089e112c22880af015202b414980ef067a01342938035004206cc197859b009e056417a81650cea1df4319863101ba01ec61a8e791cd638fc2159290809f00c42b4868d0cea19cc1638764806b159c2cb81b702e622ec45288b714d6191c01a404d809600c429884ff02fe022407793ee809700c429884ff009a012c07d84c302fe013c018804b01f60b2a027c2930949012e018853109fe15a4025804f05a2036c0878021098218cc0bf89db0cea0c0c35192cd01d6056206dc2d109fe036c0a5410f809a00e40278229036e038c025824101fe001419f810f062a0c0c030832f02d201bc8f7825f114a29ac4e2425f8f7e163c10f410f809a00e4027822900960b4412080ff006214c427f856904c2276c0a681710cea01d40878afb02fd043e024833f007206dc071825f04fe09f445489c7021d09fe00284490b8a01ba13ec039036e038c035858f0b5a087a130c00708c2198c31c425f836e159c3df8cf5115229ac8f28bc88453159ca139438843f33646808d15003a4574663410f836e20fc45288b714d60a3412f8ce68197348469182671a5d01ae01c80cb0e26163c4e285d0809f013c003804b15aa1432027c04b009a00e4018853109fe15a431f84bd02fe18ec010804f0cea0c0c96686a301d6197c0d98922809f13fc17a828b21a1012e0268039006214c4002804b00da01ac027810f0c7e00c427f8567097a05fc224863b004243544f9410f809e0014025806b00da012402680ff006214c42e282d70b9205a40f0820d0456043c36c843f0841043e2b3859b000e037401c807b085620fc45288b51152206c4e382810872494a027c005009601ac0368007009e18cc2e48a63068a17ca027c0310a6213fc2b489db0cea19e4966804f02fe157c047c4c10c71013e1ec843f043e2b6a025c04f13b6013401c82c10096072407f80310a62001c00285690ace05f408786330c6e023c2ce833f01be17cc8f7862b00a2110c2958543076227bc4a2886e821f00c4298804b039205f402789db009a00e416080ff0ad219d433c8303259a043c81b84ff09821a8c0bf85ed01dd043e2b3859b278a023a027c0310a62043c027804b0392013401c80ff0ace05f404780210366166c945410f806214c427f80050ad2043c25e817f08861154114863b0d1a482433d92cd25c60252114c0310ad2001429884ff097a05fc2218455000e18c433c867305ea4b5c35185ed0129043e00380dd009601ec030852a809f00c429884ff000a0c540b8804f04520254221817f097a130431e404f863648240188531062a05c400380dd0096072402680ff09fe15a40be808f098205fc07586a30cea18c403d852a809700c4298804b03c6043c18a822f02e2087c027813b897a0182027c4ff02fe10fc141404b809e013401c80ff006214c427f80071182231440e886309260a0425c843b02fa04ec160889f043a012c0618bf7101212f4028817f089218d4047404b913e090446285670096032446586350b3a234c2be8d948097) (ReplayFast.packedGroup 6 0xcdc33980210abe18e203dc0b7004a02a40318067006213fc00385690ace4a34297817f097a130c06f842b00f60a0c23340cf81fa081a036c0b7004a019c19e822d039200d4018848b0ad2159c03683990172046c044859b088a0d5c2ff809f11be23a44508bc10af606a42798220813f07e408288ad00fa21fa036c0b7004a018c033822d009200d401884ff000e00142b382c9013214b40bf84bd0982130c06f813b00da167404f842b00f618e41228466813f001c06f833d10c222bc41f88a9115603241968e81194205141b384191cf901b600384c3097a037c26084a7067a06dc86a900f00da02242ba807b0b8a189c53f85ad019e051404f893d0f8224fa0a2c14b1cc9027e53f89f9057a051404f8715065a1b24143894c829707d4741413b80c6001c06f8067067a072456388e111be23944758843065a032472a8e65194239bc0078029114249ec86a81670522236a08dc067067a018c11681c90ad2159c1cc80b9088a2aec1ab85ff006e012c46f88e328ce0224450859b009a069c22d40898ace06dc86a80210b2d012e2b3835701ba012c035836503ea37aa035c1f51bd9012e49d85db126900de64a8de51bea383c70c81a32096454c5144025806a00c401b855d097a130426184bf007200940358089009503760fa8c86809700140f58091036e293c025810f03f203ba035c035000a00940f58091006200dc25f84c30072130425e856700da167407180dd023601ac087411b83e6324206ec031006e130c25f803900da038c26085670b3a339c0878031006e130425e806b8b8a18e2012c031006e12fc26180390aa2157437a84c1097a129c05b80490ace0374035822b036e435480785970626171431382b111da16b440f88df11ca210c46c8025050901ae01c81c90ace1674071813b19b2340400e811b04462834103862902d20be403a85ad00d504ee2b3859d01f6088c314810f8b1e29aa06ec031006e12fc2618039098200d4002806d021e04ec06e80fb0b1e17bc04980fc827700c401b84bf098600e403680e30982159c2ce8cf50c5a346208dc5670b3a038c01c8cd9103e237c4728843114208745dd902c821f00c401b84bf0982159c261803900da167401a800507da024c07e88a1060e03ec02640fd8ad2159c3a4846b0d3e17142fd40fb91be23ac2be88a081bb22b445085ef14d501b625f84c10ace06dc86a8cb10b2e0c64508403781ba171416b803700da04ec27f85690ace17fc2fe8183087e098c14181e081b707d46eb406d806203742e280370ace13fc06d81bb05ae01b42cd40db806e15d406e82d70b8a00d40028093040e02d406d85271bca37d470180fb02d20784190822b04e238bc1338823122e058c45240fb8d12037206dc0dd0b8a00c427f852f02fe036c22985c902d21a8a06dc4ff00620374297817f0b8a111c018852f01b61a8a01bc0dd05ae00dc036c22b078500de06e8165021e03ec06e82d70b8a02dc0e48035006215a45068173011600ec01b814b00da0c8c8ff406d821e283406e85c5039203ec0b980b705ae00d4045803b006e052c01884ff0ad201b40bf8525283219ea036c569000a0ec405b806d141a03742e282d7007600dc0a5852706ba007c01a8091009200c4214837f0236035c07e81ad050607841908a4701ce08bc3728435103e15044118195060e519a08dc03b06fe10a42b48005076201b4293835d006e007c01a8091009213fc0038461055e3164a25811b02260564137820d035a14640bb86ab04c210d437286cb216a055c48e89070e2e24c2130c8210a821474965422fa16a1c6c0ab891d12b60c1c5f1414b806213fc00380050a5e198c0bf844700da052c06b846082e700d40028091006213fc0dd852d007605fc082843f02e608bc0a081f9103e009c46f422f867a001404882210b1e18c411788971066252c49d897712be148c22d86a509620d0c1b8422f8af60b144a04221809a33646738d01003a36ea0b9c0310a5a1a8a087c0fb01ba0b5c2e280b7039200d401884ff000e00142b4856702e6077c3a485ff0bfa06ec3318183007610fc0368461029618c406b858f021e038c4e285c119cd077e049841b08d905ce06e81658d1205a209fc1570d2a2264323888681f7037416b85c5016e012440d80fb0277088c1e140fb916a10f4110803510fe228403b80a10dca42d438d80fb0cca198c45388b30a2e04b4a2a40fba472055c45d40ef9be207d471340eb992638941b68e0c81bb02dc024803509fe001407f817f01ba112456f8443089a01b404982d503c216b4309861b040e03ac189824d259e022c157887f1036228445c88ab114e084c03b82b9086d03ae06e80b7000a13fc07f817f089201b416a80eb006a110c0498adf03c2184c103861b0b5a012415b81b5259e022c43f881b114222e445588a3042601dc15f8436811700140498207020a022c0a0830881d713fc07f817f016e00142248adf03c2186c309802105c9037627f80ff02fe02dc01a80050ad2159c06e816901d610fc04987490bfe1a8ca0c867481d702dc07f80dd02d2001403680eb0d4615a4a24867481d700d400280b701fe037403682d503c2088c048822b064208340b484ff02fe012401880070ad2159c13185ff0bfa06ec201841504e24a2c25282b70202049406b80eb09ea043c263888d00ee)) (q (ReplayFast.packedGroup 6 0x5f40678031000a02dc0dd8445087e01bc19e80c900ee07e41b981d103ae3dda064c1eb00da05bc06481d1118e14f41df83c11c1102de05b8035014a07ac27f817f059200940be80cf006200140a7835d00ce111c05a806f00da05bc06485db11921504029894282df38ac7108a55082d053e05b8035014a07ac27f817f059200940be80cf0ace0d5c0a781b3035a16cc0b781eb016a01f4225888c836700d401280cf014a13fc0bf817d016e053c0f581b3016a07e422589430b6607cc7d441b3806a009406780a509fe05fc0be80b7029e07ac16481b30896250c2d98df303ea38aa0d9c0cf006a02940f584ff02fe0b24036802502fa02dc0a791b9042a181c214845310560f9402480a10dda1f6c0d989350aea074c83c41b3926a001c12680ef0aee51ac4ab414f8ace0d5c0f582c911022314464807d0bb638847158e19029e112c40e81b32372383a0d9c36506c60c2a0a7c33d118e0eec70740b7806a02940f584ff02fe0b24012817d019e067401880050ace02dc0d981dd0b26110c228833d06ae02d4037806d029e231c46484a903ea519a0a7c179128620ac0a784a883bb07ac164819d09fe001444b88d1129607740dd8445067a01bc419814f00a60dca0eec56712aa01f4036817906ae0df41bf81b6836707ac164856707d21124223844b12aa23441ab80b502df05e403640b7800e00141d240a5800e00141d28035016e220c01288bd019e00c40b785530a2214b4292852f11c6317c47782ef280a23a4293821b085e1a6440786cb0fae18342ba80a5250616cc47040a5836e007c06f80ff0aa61a2c02480a5103e08c40da831301b505be01280b7117a033c01a84ff0ace05fc0be82c902de113c2258451088a238447488e306ae16cc0d6c1ad03663fe41fa8fec83670fdc1f99002835b05e46f1416f859222f42b3816f07d2111c47180b506ae05e46f28ddf07e237720bcc17903a6385a0bcc1d3153e38aa0b7c81f117a0674002806f11c2014c1b9814f067a0e241c381b6829f014c4f78d2b1ac635cc6c6923b003a1b0205bc0cf033a009401a8031091613fc00285690ace081c11280b7040a0c44189830105e611ac0da80630cf61a240bf8c55052602b401c809307da46846118597094a01bc31886330226053c02881790fee049e6b4811b8c5a35da067c19d006a00c427f80050ad2159c067812707da14b408d817f0cea19ec0b78445088610fc1ff84d10bfa07ac11290c1182e06d40dd8025000a01bc346817d0062122c27f856715d20cf401c85970c6218cc2528113029e01440b981790fee39a499e8d6e82f70aac83d4179977e28fc69c41739a5e18b46914127819e00d427f812702fe03f607e8062824f15a42b385fb0c0a13fc002816f04a2430468b40cf806a00c427f8007000a14bc34f82fd02fe033c112922f0406104c62a8293053a040425240cf89fe00c4297817f0ad2159c06785ff053e1134228824d1a2d033e01a84ff006214bc0bf82c9004a05f417e869f0baa122c0038005037617ac222843f07fe100c037833d094a040414e81270ea20564089868d02e601440bd852b19c62efc0bc866f058e033c0c192e91a3e091c69141838032006c96d4179806a00940188a3708aa05e20bdc8c1117a01dc065417389fe0522093c025000a01bc27f831b029a0c6c1068007006a0bf40808025000a01bc27f80310a5e05fc214817d00a20abc0b984812126044c33181b70aea05e4440886311862354093825a82f3278c0bd850f02f2085c446417b923e249449785d3124105e6093887b0a1d05ce028831b053a00140378257024a06bc945863d08aa14ec4f1829b0a72217c096886a82d305dc0bd883c823713fc00285690ace05fc0b78169023505be20384cd03bd05a617990bc81fb00c42b485670a5a037c07e80da82cf12f45fa416583d22154074839d10b2212c134826502dd058e446895114a2055a0a5c885117e208448088f911ee01e414741458a5a14bc2fd413b8076057c0568106823717f4221860481fb0bcc30240df81fe0b3403140db855e018a046c08d040d033e44288bf10ce23fc09489e2819307e40fa8d20816f08940d98313040902260f98f4480ef220403b881c80f707d4707406d81b63792033c4bf089e05fa031c0310ad21494a17404f84ca16fa012c03109fe15a405b802500ce018c02784bf089e01ea027c025045a01b4027808901924fac01e8319052e30a40f040c9816e0094031806700da02c40278089014e00c427f85690ace130c512817f0a5a14bc07f80cf0b8a17fc293810f27a902260b08030809f02dc012806d0162019c031803109fe15a42b3804f0b2e130403dc17f0a4a14bc07f867b0d121c3a027c0b7004a01b4058803109fe171407f804e80db159c036807b036e43540448313063200841589413142101ee05b802500da2a4c06780a9006213fc2b3807b0b3616742e284c101fe05fa03dc06d0ad201ec50681690d1211aa03dc0b7004a01b454980cf0152019c19e8063006213fc00385690ace01ec43088a9115603f4946852f02fe12f426084c301be22bc087883f01920cb474040fd816e0094031806d00f621840bc8a93019e02a4033822d006215a42b385c50c5617b42d681dd0ce6157c25a407b804a2a4c0678201016e02a411680310ad201ec2e2862b0bda) (ReplayFast.packedGroup 6 0xabc2a190930cc6085c4638943177e0fcc671407793ea27bc14d886e80a7159c013855300960134223805323960094002802100ea15a42fd869f020e01bc1d88035014a43041388c1b02fa00cc5d28123030201b40288c47055e150c06381e900461bfc074881880db13fc0a64053a0720e5a026c0270aa6012c0108075006a029486085690ace17ec34f8271020e306c012817d006600c4003800506ae166c09d8453094a05841d291b902020a5409280d501ae18f2013c02100ea00dc01980250062122c27f8005037614b40bf817d088a110c21f806f0076009c10388a1117a2384474881f0b66014c2564027887e0cf42b384430b36111401d800500de0fb420183ff009a227c462881d11a2231c0d480270af610b468a404d8ace166c01d800500de2efc02685670b3600ec002806f1152206c15d87f7013a0d9c6b8404d977e0cf4026893305fe209a026c1a917820d941b181d118f1008601b8033004a00c427f80050ace00840dd852d02fe05f42228443087e01bc01d859b067a0134201840700ed01362b384430b36111401d806d040e228447488df0af60132036c43f067a159c221859b088a00ec002806f09fe100420f806d113e23141fc881c80db159c2cd803b000a01bc5df808b00da22d4454881b11560aec1b38053209101b619e84ad13c201b2045c33d0ace166c01d800500de031c03682ff0b6620ca036c33d0ad2159c3c183f91051008601b8025006a00c4002802100da012c292852f00c6317c045809905e6093a045c207117a149c6f281d31c55012e01b8033004a00d401884ff000a159c0bf817d0096111c225803b0b36024c04582071141012e0028567009602640498c550526093c05680a90b360c04057889f05b20412057c33d0ad200141d880af115a25544a185b313c212b2057c5670b360cf405788ab129625442eb8104815f2efc2b3859b015e151c2d989ef12760f040d440af93c21252025c569000a0ec427f8567040e22f447188e111d216cc0d6918d06ae0dfc033804a80db008401b8033004a00d427f80050ad201b40bf817d08a2057c226844901260cf41d88207009501b601080310aa602e2010c03109fe0084036844902fe14bc07e406d80420edc01980350062122c27f80050ad2159c0a285fb02fe1a7c223844b06ae04ec2cd81df02c246e40878c911c2a303470540218baa00cc0128035006213fc00285690ace0ec4858806d03fe077c05781450bf605fc0338429052602b4054833d0b3602dc0b080c90cc60084463888d1292248409689f4819300c42b490370cf100862b3859b0baa009401a80070ad228dc33c846121260084232863704da14a406585b30191032e44088c9118a233c46981770a4212dc0ae40b78ace166c19e8025216215a400283b1006a001c332866f08c2424c23280b7042e032444f88c511a2235426581a8819300945df89e1188e360418b8d631b1a35cc1238a6c816f159c2cd833d0ad2231c4558943129622343c18949129e2efc5de86ab100e14840d484eb0fb60d843d840af800a00d40368099040213fc0ef845102fe018c06f82ae80db00cc01884ff0ad2159c036817f00c60514044807d85e629a2036c025216215a400284ff0ace01f42fd85ff0d3e430460d944d04e201bc03688c101960534028406d80da3daa03ec0050ace057c22684510c2e0d5c19e806f00ef02bc02b806d83a2074c6954057913e2314026814108b5012e002806f114222f447082ff103d00de0198025006a00c427f80050ad2159c0f58077016e026401b80890bfe05fc0be815f089a1144224861706ae0cf403783b100f900de002803503d602dc04c8077004a00c427f856900da00dc0bf85250a5e158462f804b0192149c7108e2b03a6232402b88c6819300c405cc52f0a4a317c06f8627062a036a025cc5f09fe001c3a183e0806f001401a81eb016e026403b806d00660094018848b0ace154c0be80370892111c225859b06ae00ec045889f115a22d40e881790bb60e54696403780da00142b48567076202e403780b1089e11441ab833d009638ac0e98036817301b40f580c902de0cf41c4838701ba07d41ae80ef175a37ca05bc07703d600cc0128035006213fc0038005037614b40bf817d0592111421f806f067a02dc1d280c8816f13fc01881bb087e0cf42b384430b36111401d8025000a01bc01a82c90a5a05f42b4840307fe01f6057807d0a7a03ac3c1407d804a074c03e889f191e068c6f740af9bb63dac6ee8c8506ca231203ec02503a6295444f8d210346311a03bc1eb0066009401a803109fe00142b4856700fa02240bf80a503761114221843f124601bc2fe8035004a01dc01d81eb03e606fc15180af01c619941508639265a18ea052c5690ace17fc22880b4811314b4297860480fb07e4012803109fe00142b4807d0a5a1494297856118be12740a7407d83e602240fc8025006a13fc0bf817d1f52074c440807700fa11144644033804a00d401884ff000a15a42b3819d019e02940f580b70aa6144429685250a5e018c04c856118be0a94a028527021a02d411880b900660d5c0a7c08903e63ea47cf8f9b03a60fcc464410d821a01b47158df517d6074c0f881ed038a235c39e8243031902de0038005074a02da044c1f9011102de01a80a503d613fc0bf82c9004a))) (q (q (ReplayFast.packedGroup 6 0x140f58025162217cca3182d30bde080c14b8b95284e043c20c832701c634646738cf5248e342a012c005006600c401084c1097a18f4012855102fa12fc2ae86f5098619740148a930512038c01340298ace00e49f5808d0bde165a013c24104520a240134005806600c401084c1097a18e4346863d004a15440be84bf0aba1bd426184a709fe001c0028569006a22f4475884311be0a3401b88e107c20fac1d580490052095c0618563103e10ec10c92528053237c42184ff052e509c19388a101f600a403140378062008425f803511be130c42184bd11ca130431e85510aba1bd427f832d006e0b4c14b9427064e414c45040378062008425e803511ca13bc25f88df065a130c42184c111d60a34061865d08de007c0148289114100d601980310042130425e86390d1a00d426181690c7a00942a8817d097e157437a84a709fe001c2b38037052e095c14480c302ce007c01c93eb046215d42cb91a102b217542f582db00a2014c02682f100ae231c446894d12a2248410781570d5201b202bc057128225e4032896480af1a9402b888b118a24f448f8157041e01b614682b5216d015e02b8899112201961468a1680af1a94291815708d220344b086c9051a195a029c169107a212c4288a2310ba27fc426405180ca0faa026c04d02221bf438290b50fe204fc32b8978809b0a041468918806f00d40188021098605a425f84c1094e154401284ff0ace1674193804d0936275c13a820f00a209b40878053006e21fc45b883f114a0bac146865701d21fcc75981cf0ecd00de01280210aa205f4031820f006212fc26184c1006a041402b8029006d018e1708cd880af09d441e8165108d014e02880210062126c261855109fe0c9c26084bd0c7a090431c802502fa12fc2ae86f5094e00d42b485670baa17f43328b4d00a6043c45488b7116a0a3421c859480a709d42b3859d04be00a45d18165111501460108031093609d401284c1097e159c2ce89d70986154427f8327097a18f4120817d0aba1bd400286230c560c3411a83e101c601bc13d82a3043e2d1407c88a4809b00c401084c1097e159c2ce8033004a15440be855d006a001c002804d00a218ac11a8091074a30ca028c0310042130425e8639000e15a42b384050bf901360038005004215742a88033074a107201bc031004213041368035098605a425e8639097e129c445893b127a212c17585d9051a195c4a087f30cca1d9c15a891e806700c401084c1097a18f4012855102fa12fc2ae86f5098600d427f85690ace0d5c019803700ea0134028859d064e0e6402985ff013d014e2b3859d117a23ac42188df06962282028c04d006200d401280210aa205f426084bd0c7a18e43468033097e15742b48567052e08c40da81590b2e501434f9452809b13fc01880210aba00d4012855102fa130425e863d0c721a34019803700ea023c25f856706ae090437a84c30916001c002856903d6081c8608227289a1d645db8257264a1a7c080867b02ce06741d284d1026e0194028804d00c6015c0e9805311923c5c1f98f1880af3bcc77a80571dd9018e7928f2b1e06015e1f987f680a301447848f1100a63bba028c05100ae018c7da8fbf1d961b447e3406383a6014c44081531d85015e52e8f551d5609ac4864053a71e417450940519efe3adc7c08f7d0da23ce201bc031006a0094010855102fa130425e863d0c7219f43468033097e159c120855d0dea130c27f8007000a15a401b85970b3a509c119940504ae05642ea81670d3e04dc3028bb7040219ec04783a509a20194025805102b208040f5804d23ea376400e8acc80a337346e783bb02c501361558133038d012e9c38e00806f090437a848b09fe00dc193829727d500de2b38357000a06dc01b809903d64b1c136810f009634547d190771ee1012e0db856706ae012c44f88c5119606a45e0832d0e4d012e2b3835703a63d8c66c8f411eb607540e68365111624d442587390a42294a01bc1b70732015c0878e2503a63782019c4bf0ace0d5c2a8855d0dea130c2608005012600e411481b701c600cc05a80571926074c6424033897e130411481b7048215442ae86f5004f4b1c087821f19e900860128035000a15a42b380330042009c01b804b076242c4026845102be11340378357067a014c5df805100c6278467184ad07e622b2031c943111a01e4414405183ae0142029c881119201e440e40518ad200141d88bbf13de338c1f98942809b009402590b1006e009c0108075006a00c427f85690ace05fc031807d011202d411a8626809700dc013802100ea00cc01a803109fe00142b48567089218540bf85610a5e03fc0318c5f1abe32dc025839900fa02d2025d199071e18c42ce4037804e008403a80370066009401a803109fe15a42b3804b02fe14bc0a282071142220c47188e90a4e23bc5b7842f02ae203c3eb860d0aea15e40b088ea8097009c01080750066009401a8031000a15a42b3855302fa012c2ea80a50bf6430460d869f0406041c138804d088e0ec4037805312720dfc1c4839105421294036811300a217cc157863d0296115429d80770a56358c1238d8080a7009400280270aa6012c01080750ad2159c2fd869f020e0134223806f076200d405290c104e2306c0be80330062001c02989d9094a01b40808051024a) (ReplayFast.packedGroup 6 0x497a075c27d1e1a03ac126814284ff372c8138d4e8287001490d862d1e163c440a18f1284f7074ca3841fd83fa09ec77d8f071e423cc400e81a51e2a09849488ea684c31284130427b84f609f63168f0884f707f412680eb04de0074786862d1e1e3c440d2845703a649bc07f426f8c5a3bf20fec00524360934786826f03fa09de79b82718c5a3c4a0fec2711e423bc477f8f1d03a607d401890571d3e07f439f427193860fb478682711df63c1c79a81d303ea49a2138c9c307da09c413b92950c5a1e143c687310d8e3bf400281f50e46415c9c789f51832372213bcf031dee07d400e803127763a8a138c271252a18b432587850f8e178c0fa8efc84e33c0c13580311d4509be002921b049a09bc7828f1f1df23ccc66581a3003a074c0188bb9207509be126826f0c5a333477d8f071e423cd400881d303ea335480b426f9e1209347888efd1dde330422b81a322b6007483780fe81c300140899055017a12241a090ff01c20b4402f426d9c6645d41188291036902ce1b2914e80cb02cc9ef806481bf1194875402783fe40e406f802706b507a624e849708fa07a40e1817e84c745048a5426181820982113c22706ad098627d910c84bf12848ac425ba0260fc489d425589b61ed2129c17f15ba0dfc8fb425186c62ffa0d9c38d0365093e23e9039067e0edc1ae89b2849b0014852421987e207d410c424583a2005482f424387664c649e44241848e1ca211ac877007108ce26484c50071053621f8c4a80bf142c02f814c845f091c736422d98f6340c1de8d108457074400a921284532eac9d28cba844f125c20f422583ea401a111d06d033103d613280f484432abc61f421f89022fda10ec1d303a2360210dc3dd22ad040e52f810284330d9c832935082570efc0eb913d002a1cac35d86db0f16017409583a6842f317c2998c20841f0dfc0bf420d8086316206bc5a9075a0ffc06b40e9880203a20bcc1f903ea37ba0aac17902a901ae02281f900d5080e060906683df001490d417988e20ddc19d4155840605540f7840902f1080e0c68565068211c423b820306ea05fc204835a840715941ac42019a26042c749415d8c1205720b4c47102d107fe23e845c83fb1cc48c9418d83fa127424b818d07fa0d3462d833a83fb127424b818d03de15948c6849d092e063462d834083df05540b483ac81770df40228169075e0e5405d409782a2025a033c04515e6019c1ab41e9a78e142481c41e188fa40e40ea8bc7067d077618d822b24c5075623b83da839b074c840415da6a2490c0ae41c386ea0cec21f918c83670e240bf41ad85ee50620d4cb87207215548dc40bb95e602ec90f831523f5052e135814a833705fc30a93f883230014a12418d879631820c1c00503850606292852d075905f60228c5282f3121c0bf417788fa01820b8c17f037a127c231416fa43a40fc80940ff8f1a03fa0abc56f263e055c1ac4161a08e2d0c0b081ab1f1d05b60eb8b7882d3137c3c0416787a20f1c0bf416584d64f8a0b1c017232e0cca005c163002a002c66941639ab6003c639415984aa05620b0c1a31685057e6fc81f31ef905760d3858082af0e040bf414f83e64d420a5c15303e6066a032c06522a6459a059c1ab06ce4a948b3403d807200f405981b4828b122c95b4087822638cc01e8231010e06d41898170827f099c09f41418ebe09ac37d9230827f0aac2df413b84720662099c3f7228e4dea092c1531871048ea2287430223122c2689042821f07ec4d09354821b00dc1c94073813601ca083c3bd26de28ba01fc109007d0416938814882031ae4362878701ff1dc490b40fd84ca4efa07dc1f3209903e61fa81f920e503960eb908481c70efc09c801325b1022e1f8914c800f038c2b28007000603949a680bf1ca63d247a78f4b0be215b47a98f551e721e5c248826b1bb203bc6ac916d00262a5407a91630e6e0d74084808b19a103be001906125aa495454084c501d310440bf40e581c603a479d85650006039483083cf08b20eca072c00701d23cf406080bf1e8e39447548d570922004c07240e98c5a4b747ba856d018203a47bd40e381c64b72075c62d1ddd038e003910f0ada038c7bd8f4701823d54074d0191d69038e2b28003017e18b49a68f4b1ca6006c27283b507da420a003c0e9000e038c07585a501de115c3168f5081df18b47a440eb8ade4f0a003c0e9283e001c2b585a51ebe115c7bc40e980423dd401080e38c5a3d3a06fc377092e0d6206ec00d199d036e13282691e8d035e207817e81ab4e3c8cd9240819f003c00a8c7081974a7c0b6853506b503260fc9390818f18b479a40b9833a507205bc26927c502d60d28019205e4712057c2ab15e902963168f20813f07448e4409d8c5a3f8a048c0151a49023e0e98a8c811b074c7da408ba21640ca011c9a70b0e26dc0118a0080f7022c03d8dea811707cc0fc8f92811300142d0407d801e068c60540798446089c57240778c26172a037d30f06f601bc60f835680df1f548c6406d84a644ba032c1ab001e0642029c05303dd018e021832880af0044613405381ce4f02028c0bd28ed01360618182806f02fc23a40358ae2472a019c01b06d500c606081fc805310648fb402789fa308a012c0110d2100862b78378800b13fc018848b0042154425e84c1098612fc31e803307da)) (q (ReplayFast.packedGroup 6 0x3642172c4e503510b861e28503079a441a16ec1ef1c1d0b6e00e81a316060d945f842d589220592094c2d5003a01ac272832b068616ac1698003278604a41da42d988ca315a16bc6c50d6e1ef44ce42d5803a01ac272832b0b560b4c00193c3020a27b2169d2b71796122c2328b33236a0fb41db901485a311940308fcc8233126c08c8102859b4df46d542cb8ade0a2a0b9c17302fb4dfc7014173852207440b940ef879e05f407742c9834a0732027c2ab009d0b1e7df81d31b7637ea162c56d1ff90b0e0f986e6853f3ef40cb8dfa852f15b41674289a5aa0f3c92a818509d90a0e6fd81e919e1095e1328ed0842f18b468641db803a493a0cbc1a501f5058634490b10e76076c988406b851601ac272910d0b5630bc2b78571212606a410b840b0486000c95b8bcb04aa0d4424e846502fe0d4c1d683b7089608d461a86c50d6e1dc4398914900f605840cb424389ca085c2d583b526320d4c2048482842f125c81a406b89ca16ac84981a900d60ce406082170506090c7e08e8b1db64a247fa42438b5613940d4806b09da010c1da90930bea103c33d8673072a0b34239845d098218f48678256842f16ac27281a900d613b41e983b700864c641da8339018205d4849856d02b60e542b0821708ba3a2c7ee8465003246d20add09308e6196422e86390c7a06ec346825706420a5c0ad859e842f0fb4208852d08ba119410b801d2369085e7d78ed1021e381a0d4c1a903fd01ae27285ab00d6000c4f683b5020a04a62b985f50ce6317c12141058b564c641da856d042e090c1f586790ce6153c17b828880d7139484985ab18ba4adc5e58255020a119425e806b05060a7c16482c7063e05fc0b3844905860b1496685f703e604a2162c2c50cf501ae2729093020a0e9462e85ab0ada081c167806b0596405410b81290d5a4b5c33d42cf9f823ff409f8e188597139418f8c5d040e4adc5e584bd2126041412a83a500d60b2c24f81711842112409481e3177e1ab452642cba53e12946578128859313942d5901501ae17d428242c78b56153c2a98181081e1a741f5867b0ce6170c162c2ed0c0105360a684a51d790b0e6938e071b5e4d9470b429f853e3fd2094c1e302510b0613393e683d3068c8c393fe832700540e881e903250ac60d2929082532efc5258b3102522ab214fce191b2e0a6e00a81d117510a0e2ea857284ff3c5c2b88f1e844f1344886414389020182075c05f01d63c3496e814327a2089c9b94237a60e08dc790422785063c24113827f03a60a7c72342838c5a3c844da80b51c9d09fe4c28f0884e303041364171818205c20a1d37304e24f441b18343034a007409d8f150506050c3b5915500c109c69e89373003a09c405f80c1069e15c4149827684e309c42b8936c84e3007413b829103a24ebc13f862d056109be23e918e844f05dc78840bda12602f45ef405f844e03ac78689b50ada15bc96e829b00be3c1c79b8e4f07e207d400c8f15227e0ad40608ea680bf09bc2b6856f25ba0a6c13881f50c5a0b0c0bb805f202d0a6e780817708fa0a6c79291990e7a074c8d38cc4844f3c34075856d0ade0b0411342c38c9a192c12d42c1817e03041608eff1e3e3a7c7848e49276d0b0696e801d04ee03049b683f105823c1c75393b71e290b06060862d21063a72113c2270ada4b7413b82c107e2007415a42c18ade4db20dcc73b09a2280a0a3d01f265d04561ae83b720e102f624584d12089017e0e98f1080a306e424480bd001203841a084470736155c08a805117ee051c02f42bf8922458a01ac03518b6079a15ec1c922350aee8a8834708ca1ddc230878723010ade1f882b5966646bc83e42b3a35e0ea2158cd5504da3752151c4db08f508de7249082842308dc6098c0f04210a860bf837d03f906ae00781ab20610a7e00c91c8853b074c148429b9e4e4fa479242958d8a4c02149c6c115110a460fa90570e7e1cc49224005800a30620adc00502b50a3e0029202851b0014338428b800a2642144c005264d0a1e002830e8503001482a426d800a409a004c005001108e6002856a8433069409dc6c320621cdc09d407d84ca01f2075c0eb26e5021e1368c4d21f214c4043419b8e6e464a075c0eb25ba0a1c0cd8f31000a0694848824d1e6e3cd430481f503a64e3c842873f076e1edc621833c8337001414392dd01d63c342b58027043226d45c3847d2072002419f83b7088e0304140835d071a511c75e834f04724934334868b0cc2122c0cd8531222e1ce40d281eb1ba20c1472e4219800a009c1269091051208646638cc5199618241f881f50eb908660028027212218b47878f0b04323c4a144cf2f1e66332410c8f24850f4b740758f0d050e093479a800521223cdc0e990570e7a0c948908ccd160a43d479483b728e10a1e075828725b90a160d18284850f001431690a5212211f48cc8f1103a633048bb8f1283d3417482b41c388fa070c0f3402783d2009a142c6c122b509fe002827e85071edc7878f0b034a2692140c0c104e909f60e487408473099c1358e9c844f09f479041fd844e0d62075cf0d03fa03ac7948efb1e0e3c841408f31034a3c541268f3507762b9c3f1872f0ee248f4396823917f90a060028efb214a3cd41dd921b04f63cda075c1fd04de09f478680eb25ba09340a1c62d1e1e3c2c78881a506c6) (ReplayFast.packedGroup 6 0x49147e743419d9250247e842c38d6e1cc4161433ba21a1284089833b09c2297a19dc4a1133d0cde0b2829e865f11f48cc431587ea04b20b2c00702c90b1e0808fbe82cb059416389c307da04b2163c6b9203a1adc83486c50f1a0b1c0f9824d038e3c8c14b412d83e60c5483d812d20f90cb61518281006e011c0b88391016238ca0b2cfbb006229c42458ec702ca3f2a191cfd90062270c1918ed2864f3a1c01889c31c760c8e1f693a28643054c92d418987e607cc0c4431f84ce00647478e3b16f641fc918430f87ee043a0c4cad3075206243c2873115710c062d3819085ff0dec0049275008d0bf67f8813f1f750bc609f8fe285df003c00c8ca908560732175c1fb052a4ad42f0808307720eec26a853e85c3021c14042d3832e3ffa161d3671f890a2e0ce81ef138629c44bf852d0162108a144c62d200108e60cb8fea846f18b47f841c18c5a3fea0d4d3af1f8a4ed4800419f9f92056e3169006828318b46c841058b4e15c411c40a59bfa18b4711405383d23f22021c1d12051001e2d5805309ca0294194833909da02fc1e78043000e3bcc7218ef1018b006c0354043820a0292003c0a5067213942d58043076a0fb427683cf017e03041948053018a056c0038ddb1e923ab40a9925b1ebd001e02980a506520ce405f85ab09ca13b41e780c502b60a2c003801b06c638c46d481411cc1056e72b801b1ead031627285ab014a13b41e783390182014c062806b033e376a062c0a5067213942d58043076a0fb4060832900a63d2c6ee8eaf021e18b418040a58b5613940528c5d05160314617805305fa001a06bd421002e004c77882eb1c850296052805325b9029606b80a509ca014c2d581a9046d035e06b84e50382029406b80530c5a056c0358f5e82b7014c1698f5e81af029402984e502b60bac13b846308c20634238847705c20aac6ee812901ae26247b3427789ca16ac00189ed076a0b841e5845d03760cfa0adc0a500a6056c11bc307027e0c0a0adc0a500a618b4361874526ae0c020a6c26527c50296029815b05d602940ad814d09ca0706161800308c60c84230415b89ca014c0ad9093061d067e75682d51ebd056e029814d1e92014c169806b8b5601aa0a6c4e502b60c9c0a6415b80a6067c18780bf02b650047ab419f829a139402985ab061a056c001934d076a37649c68f5282b71394886805308c6122c6ec8eab02963d520a6c0531e95029617f8d5880d7000c70d828880a7014c022806b0b56139462e89ed076a4c640628c2f08220a2c052857307da02fc060814d071608dc78b40a5814a014c082c5ab09ca30bc14580c505e20bba052c0530b561394617828b018a01144f6832b0ae60114082405380d6070418f81c1033e01ac02189ed079e02940cf83290646070403584e5008627b42d583b507da0edc00e9233279e07040cf8339008627b41e983b7018216ac272806b03de056c2b0805308ba11948a4876b0e621c8c13b43298516010c1214323838201ac9b541c1833e010c4f683cf067213940ba806b266e372c7888f0903b6115c7858e1b1e1e07bc78987971e29067e272806b033e16ac0e08322864f05540c682e108b90c8e0d48d508643122c17082e7972240520cfc2e7003a01ac0cf832103823472190c1f3227e508c6a0419f9b96067c6a7431f8c5a375218bc24305150b9e173801d01820b4a173c06b05ce4dac272910c85cf039c03593371e16139480d42119f7e33c47e081d322ed073e6fc8cef03d23eda0c2c18525a906866dd83f703a607d46dd83150d8a03ec35b93af27ce073c17387cf034241a499485490105070600a81d128461b0c3958745250e415c6e981ef1ba1067e00a86c30e8a1cdc0e881f301f645fc0e0819f04224a6218ac1f30dc10c3e93b92da861718b475a43079bb6005c68f43039ebe005c6b343019ed20c347bd42ff8026394a17ec5750ae50bee0fa919285f3122c0a8899e85eb0edc8588f788513001c9e141299aba004c72b406b8b5601ac1a1812900860a2417784e5074a03149e182f18ae6056e02185ab09ca0ed40ba855d0aae056a111c26b0922088a177c0430b560bbc1d883b509c60e52177c043082203a41ca84dc85130bd4094804300d60a2405f83a48513010c14483a513da03041e782ef003a00646d6804f1c6d0bbe177862d05e10a2602185ab05120be400e80191b5a0aac2df83a504ca4c2217cc5ab0512010c0f782f905de2cf217cc5ab09ca0ed41a19319084a14cc33d82a527550bd6094804300d616ac17a82f909ca27b406083b5079e37e476183ed249e4e8a06ac3ed01a90be619c812885eb010c00e82ee85e738149258fd6859339d41648e7685e33f940cb8e1082530ba409442c38eea0b0a14dc1f50dcd04a614d804505e204a46bc84e5074a03140608d8f2032351a178c29b00d60054361874505e2074482b8b791f6e139406242f1802a0114177c5ab211500fe1ae803e812b07ac04a42c389ca27b417091c0853704a4161829b05de0bc46948d23016a0bac68d42f1802a1b0c3959287165d0bbe7058d2505db4a1c00a902e85370b0c094829b05d316ac172429b85d207cc00a829b03a21b0c7d9874516150bae2729088858716ac09482c305ca2d2a161c2eb058607cc56482ed21ea0b848cc42ed98e204fc63f42eb82520b0c174cd79027e)))) (q (q (q (ReplayFast.packedGroup 6 0x11144bf81b1035e15bc849848103220a34333866d040e18fc1828158823326d47098e070202050c70b404b930a013c5a58055009e012c5b982cd0232048c3168e292512371a091ce051bfe2cd46de411984aa4434250826109a2138422f81030ae204642328109165e05cc0b8903d034a0dfc1db83bb04820d540b08e00809701540278b73030604040254055809e001c052404f800e013c02a801d001e053c091815b0223424c0888bde831302f40f78d0482b726d467f4123829e01540078019003a013c0038af7024632920a7c055009e053c0ad89b5001e00746808cef02cb07cc15590212489056e00e800f136a33f40188cb50306340c5c9873f0e625024683414f809e015400e8019001e2bdc651814d003a2bdc0bb82ee828f11fc13983d703cd03de659803119e103ce6848031197101569d68054815f2e4c801405580aa013c00380af0d6e1cc436a86c50ef626d407982db02ca3ec2079c16519e502be35b87310d8a1e3402a804f000e02bc16180f301ee0a7a07dd0331fa103de1a2814f068103ce003804f00aa02bc35b873101ed02be35b8731136a03cc07d81a3015e060c018814702023ee48198ec2828f3b2c8198fd4815f02bc7d78287058d03ee4da80f319e233bc0c1810119ed03ce35b873119e6068c7dd80311d8e40cc7e5405580aa013c07980fb021f068c09d40fb8c5a346405a8cac81e703cc0b2810f034603ea087c6b70e62015402780f781ee33e46788cf50ae206941308199157e32ca07bd3af19e903ce003805503420b0a02ac04f000e0154079816501ed03ce02a8165009e07bc003805380a6001c6794055809e001c02a80f701e607bc0a68031030618b408781011daa07047f4410f821e070480640f383de18b407940f783de035468981e902b5035635b8731276a056a02ac04f000e015407b80d5028e05362b781c2828f013c0a381ef039e04040c18fd4828f013c0f781830d7240740a38b93021d051e35b87312811043e65e81e91dcd03de01880d583de0352079cd0d03d23ff206ac04f015f0a0c7e040559f7615bc01880551dc6054c35e86f71856122c10080f280ab3b1c35b87312066068c679404f800e0354057804f0546051c00e805501ee0fcc087862d029a11fc844845f09a2138424583a30366470a0a6c3f3029a3b52087c2a3006e0434043817105c205441ae838900f6426a07bc00701aa02bc027814700aa0074087862d136a3b540a981c101ee00244d78fe881ef099407b8fda821f0a8c19d803702e20b841c4813f1fbd015600e805507e60cb4316810f029b054c13282392539043e4da8ed480ab26d400e862d065a015400489c3135e0fb47f4810f1da9051e9d680d480ab26d47ef404f815e03540a682590c5a013c0f982ab0312071c268873f028e118a027c019003a01540278e4080ab07cc15581c70e7e1cc49228e8100aa3a2212cc14d0032007405780d5000e18b412c828b003200740f98189189213443a18e368517011c74242598c5a001c0f98c491c8200c40238e7c83830fd4087414d815e03540e081650c5a096435b8731051605345bd80b51c8105367fb900b1dca15c40a6848b18550a2e35b8731275e4d5477242598d8a18b43c68259051602d474682891d310a2e7fb900b051315c41304259a75e4ad41138ff6838305940e086b70e6209640a69355091629c40f782ce84b34ecc0f7813f1dd5070635c901d00622e4c9d98297049a070207bcb7b0e6e1be411c80f684a707bc7f0423989162f7a0d4cee116f63ffa0d0c6b70e620a240d28c51016a3a4a07ed3a924960b5414540af81aa001c07e80af003a26d417840af81fa035400380af0472068416981a9010f0a8c01b8281021a021c0b892cd088211342a992290c0108e6003832d035307cc09f913f1dc502be35b8731054602bc11c833b04b230ac2458497093a053412981a91dc102be35e870d065a02bc245814d027e2fe207ec0d5000e03f41648019027e3a4a164c2c90d6e1cc40f9813f248a4002164c1a1027e0a2e0f7900681fb035400380fd003a00647438e7f0556015497e85be81fb001c07e828a84b31adc39881a904b10a2e35b8731001208e44d781a905a509662b882d281fb03540038327048e096416480fd05162c14191428b8d861cac1458a1281fb03f476b40af88c629c426880af1dad0b2601882fc84b3001c19382470d861cac12c8b0503060c8c3a081d119c50966a118d9281ab035400382590592007417f83f3063a07cc0c484d108c642242458fb3034a1fda18ec9b5065a057c76189a31f710bfe18e8fb085930354164812d87e604b2164c00701aa0964161832d1d8e492c7e482870591096612c801d003239bc73981f303120fcc2688463091645943fb83b7034a43d473a425982ca07cc82686b90342069480e8fc91f8a2e4c1438fc6821b267c08682e1093e06ca086c343133e0a04626810d0916021c12c898c85931ae480e8b931dbe0b5480241cd86ba261a023d0f523f20e2c004817107ae011a0b2c3f3056903560b2801d000e0cdc164833b01aa2c047d981a5039a050c7da40d5803a00840c189c302be3b0c06a8fb48593006400e8e6f160a0bfc164433782ca006400e8faf136a39c20b2c165066e001c16186c50d6e1e343988345032e0d021a2d10d04c213442b892b503e6) (ReplayFast.packedGroup 6 0x3f2414d8d7c816704f4383400b84da002a057c1d116f1021e53790b081070934801407da7ee0642037c26d1af9013e0e4804e80ab26d4745405383e641ec11e93be803f001c00f80ea809f168c858940d076e181c8994047854a4c5c56190b0807b168c34493172162503433a84490bcd00e698b806918bd007e003801f007a030405f804f008e014c00e801900aa00e40d08dad0e6e40e423e87790f160edc8b591c08073003c00c83f300de4fcc132815306422dec39b87790dc61be4850808101e20d7404d8109007232b2037c3f31c7a0c8474b40558032066418f8e9280a71b0c39b874d275a068410c82471b8609948814047808e00649a78dab26724cd41f981a5044639ea023c047025a048a027c01f017e00f4003804f00aa007400c800f00de014c6408dad04de36ba029c0bf27e607040b28e811d12329c0298e9480df3a1c652826f1cfd015606093ad162e06949488158809f007c05f803d000e013c00e8019001e493c9a78dab193e39c499c933500de069402a85711cf1013e06081230586013c0cb80779f7a04147e7405587ea07ec4d0923a80a715c4037404fa75e0fd40fd90512685011e1618dfc807b007c00380c1017e07bc01e804f008e007400a8019001e014c03280551a3636b405a8c8080cb02fc741832f195501560e093f280a70d0c92792cb1b5638d473c8c9f071e0cf40fd83b724821b7c90e4047809e00f400f81ef000e011c096817d018202fc09680010de21b0c3a686c50ef60fc414a9013244a41f4219848b0956134426a84d308ba11940298265229a36e412380d3047d014e5eb8bd30c5a1ea2023c34303de030496580471b7a420c17940478aea011c90582d505e5011e362878d0ef6492c02390cd2695013e01e801f03de02fc060804f003a0064029805500ca070407a80211b59019674180211d15015671b80211c71014e92780211ce1013e0f7804f00a64ecc0be40539bf600840c1856f0d8a37e48708e00809f4eb436281ef0182013c7e08021030615bc7db90e11fa5013e35c909503f60fd40f493792482020c0ce80f71d8a026c4bf403d803e07bc05f80c1000e00f402780191b6238ec748830f269d013e003801f007a02940f780c101fa4cfc9258fc8807b030405f804f007a007400c8e87004239fa027c1ef1bfa370480c8e20807b07bc06086c30d721cdc3a29095007a03540278fef030602ba027c1e926aa3b5c0798bf914e100f67dd8053267e00f47e4404784f24ba425583f30d724254362878d0d861f34175403d9386054c0fd9358803f013c00f803d008e015403289b5001e068c705836705ae3842032c00f03461b0c3958077288a11f424580651bfe47146d940779b5a382c9c18df880ab0d9400786c5152a1dc424592050165011e02a803d001e007c027807c807b013c03b803d003a26d45a5403d80ee011c00f804f000e00f404386c30e6e04344da80e0821b050c080832b0d861cdc70081af16f63892043c14f007b26d405282b705ba0adc0808143007901de0278077010d02d687a8c1d03de0edc6da827b1b6d021e0278047003e001c0438199016a070a070c1e71b7d02d636187370342051c36287710d861cac0308465066a46d41b183b71bfe42c4123827c810f013c00f807d00a9011e00f804f000e011c151803702e2154c05a801d002a056c0708087191607846344087854600dc0b88553021a0b8404392d7245211041c48e0f00f637e415583f11691038664780e11c11056e4da832d191502d6023801f009e001c05a82a3006e05c42a986c30e6e058408982e1039a040a05ac2a3006e05c40ad89b5056e0b7419680b482b7323c6fe839122ea1b0c0ce873718a2388a05ac2b7020232541438c92808f013c0238077803a00640ad4047809e001c02380b500ee070e4c28b4a836311c40b84161992e32245718c5080ef013c00f8147056e01dc0be414782020cac7128147034a058208cd20714f501de2d3825500c21a242328473236a05c41db8076816b36c470e80b51bf9011e00f804f000e015403e801d003232040238dac80fb0adc0f7817c807b07bc715401f809e001c01e81a3001e046400f807d009606c436181c30e6e073c4da81e79bf22dec70541cf9b7a31446e341c38656003c0d186c302021cdc0e19033028638b20e1c143035d06c6007814e80fb013c01e8119001e068c0a68183006201f40d786c5230e1cdc8198e11001e03fc71641af9b7e04046e2407d800e013c01e8119006237046fe800f1675007e08c800f0346007c03e81730d861cac39b81a1238a003c09141a19b4e36ac5bd8db2833336c46e08e1d251237f20b9d10d0942138422f810300b64cac1898bcc80fb046400781a3029a060c018807d0d861cac0a38161238a37e20b0c6c30e5604048e28e00828f36b40808db480fb36c46e08dfd048e01f208ccdfb001e043a01ec04f007a007400a8019023232346458c69028e320208cc019003a013c08c800902b60cec4d78b011b7e383c80c8df882b700245c38dac8233006400e80f59b5e26d4703403d809e00f4184404b89422f7a01ec04f009604645b9804f06762f7c240806d0916079c1bf803d0212056c07a812282b736f40acc62d1b8d053e6e08e1d056237f208cc2a3009e001c08c80090676270c53889af093a125c94f817f04ea)) (q (ReplayFast.packedGroup 6 0x2d543b6902900b23f340f58fcf076e026c2db868912fa17a439d4033814e0474189831925260af4572402b806a00a407380bf0d861cdc91e8229005200d48e486c30e6e49140f5923d04ba069481981d30396072400086d30d8a1ef43b880bf013e000c073801f00ea1ebc3d6862f21e61fa401980831f7200ac02180a71cba0c44572404382ee33da015d2bd00560dbc050402b821600aa019c0330ca6160c2bf83690fc100d6005801f006a007400a806500860694037403580aa069401a8049003e010c037c9b501190156024800b00ca007a01ac049006a00a4005801f00ca06941b1926500a9012604f8049001626147d94049806a0744037928722a60122037c00b000e3f141de810105a246d2028c26d1a6d011e1368d3a806f09b46c54035803e00d400e80150032010c096826d006e2c040674035803e00d402882932392074c0234051813e00d6005801f04da35fc0e880150eda01da014c00b005200d49a19335034a00640008325031e03040e9805126920d8c0bb8ec2806b002c01a8ec9003e0bb4091405185ae3b3a01ac00701d600a401a82ed003e0d0c005800700de025c07880511af1025e17681a5003e023613680839a6a35e400c8001064a063c0bb821c80df0d8c00e806f0576020c02091a307420232041c363003a069416b8d84809306941b1811921d900d6014800b003e019400380eb03a2001c0058fc5003e0d0c01a8e75009201447d9404980920d0c19583bd25f633d40418b6305c100d60e880150272000435c82b50dce1b5c38583ed03d640a402c83a10136025c0984029801600a49a180fd006a0414905403582764cd2014c0b90016007c084810f02563b2476681a50ae200a48ac84bf006a3b0c08381228257007c005800704c21284886857108be01dc26880eb08ca04347db801d28e6360c020808c821f02e400f812d00163ef40d28007002a4a1c0e8872b0e5a1aec3c582a5021e3ebc0bb8fbf025603aa087c0ff287648047df4109803e042414881d1021e00dc09dc019052504b61368d7a821f043c091c26d1a89043e078804b1af5043688684db094231940d841098016007c14d80648173007c00380b901c103ce12686890c261cea070cec71f76097c7e440b98172001c00f933f0522074403740b9800e002c7e2408d834a1b0c35e907d0e561cdc38683ed031e49140f581bf0e8e0262041c113072645d42ab84c517ed01961368d7e80ab09b46c2404784da35ec6c080891b05002e023800b000e0154075800f00320074316806520324f92032c1ef00c90156023804f800e03840754047808e007c00580f30172013c0f780bf207211f41c583b7067e46641ae838713663af473c8cf91fae122c041404f801607bc0798047003e02e40ed86c50d721dec80e80551f6e0fc40fa876d009e023202ac6b9203a1b143e2878d0ef602fc0f7857500aa02346208e791fa60eec0e99295159a4e3c2dd83ef049609240f69118811b022c9f48fd480ab16dc344806101b211642c28c5f262e18ec17b90ca808f07bc023802102ee11f48cc8210808f002c0f781db008e3ebc7db8183011a1db2023c01f001603cc05c81db03de1b140238fc100aa15bc87040478d72407435b87310d8a1e34023856f21c2060c17d8fd4808f4fa482b90111f7e072402340b9a66a00640f781090d8a1dec3c680b92696482c1f8921d21520d1a05cd3350032042435b87310d8a1e343bd81ef24160fc490e8ea501820d1c1de8cb306ba4a5c05c915a821304249a5802101f9042607e856f08ae09349a440fd81823b12079c0f3001607bc00380c101d618b407ad00720323b8a079c00b000e4d3c00c81ef1f924cfc9de8fca80fb3ec47dd845700f902b62b7849d0541020e135916280ab3f040c18fd2808709b46bc403784da34d2005c985000e007c021800f0032005400e800b006e2bdc0c48cfe806f007c021801d002a006400380eb04da34dc01b8d471af240640f78d8e8017002c1368d871a6e15bc1c282a303f9010e041800701d6007c02a80f303de26d415b800101c239e436b804319f2068c13681771b0604ac7e94043a1ea09b41db80431b05015604181ef000e0534075801f01ea01547e082ab048e44dc05640f583ea05dc1368a1d23e102b60bb8ff8810702b4041800701d6001c00f80f50d861f0c3a2872b056e15d413680fd02120ad41f7935303a64e3c0e28c3b23da063c0f881ed054e46b42dd410981c23ed207ec28701ef47447db40f584da1b0c3a28d8903a2415c12940ad8106001c07580f701e900de1518037015a05c207bc101056e007c13680b501c236041438d8281eb001c07580f3003d02b605683911c6503ce13686c30e8a03cc0f780e11f9103ce0fa93570dce35f2078c04105010386361874d0e8a05ec09d8b79032a061c88140d98b46018434484651332172a041c01f0106034e2b78255041207f2041c08303de034c087821681a733c41428fc08107007c06a808280d319cc03486788107020c06c8fae8107007c04180d301aa001c075801f04da18b40708bbf16f21b1c07f8ffa81c309341628d990326050c1238e8c81a7007c06980d58ade0e1412a81fc81a7020c00f826d1af602d6362878d077a50ec90a91b4810702d400380eb046e15bc361874526ae4d4c0f78082816b07bc003801f04da) (ReplayFast.packedGroup 6 0x7c0498e63003602ac7c280610d12168c232847308f2107c03a8d69029251cc1de813909a2298401c86b306a902ae00d801f08ae03fc00286dd01c635a203ac041209e11ac03a8204814b006c00f83bb08ae03fc0e9826d0dba416c6b440939f023df400f80bf028609b41f281e31f0a35a41dd81d71671013602680798c5a3b0403bc00b1d690136026862d1f5a002c7bd4045803e0114206806989ca4f6a033c01728e500d60338034809b0134316806919da3e547d380112736474c01286c5076e1e1c232877113ba01847d080791f550136316804d00d340640058efa809b007c7838f95009a019c7d0806900ee3eac030847308f2107c052800308b2317c98b86ad05ee024c04c80ab04090296030846504da35dca3984d100ff00e42314077803e115c07f826d0d8e05b46bb4069803a3d1a026c24d1f56115c12a804c80cf007c0228242806b007c022840d282a127403384d908f200d41d7404d9856127424b801f041e07f201dc45701a500d628493c68047483c071401f803e001c01d80351ede00d4011803b8016007a011c62d1e99007e00f803b004600d47d04023803e008c01dc18d02aa0f3c13b92b6804700d403f401f8046007c18680351e9a002c7c04023803e008c01a830d272d008e005801f006a0c349c0401f803e008c00183168047007c272910d0596001c2d5803b17964adc2328497093a01a436c83fd18ce0edc223844b090208d402681b7023e46d4011401f806a00ec02580a5003e3db47a68f6f05823cfa00fc035003e3cb2025d2f51b1200547ac403b865200ec01a80a50182012c03b407f8c5a3e0203bceb100163aea025c343006a030407580bf00ee048c06586c30d721cdc3a2909500fe02c42b7818300fa0d6c02583ed019102c60a9813126f6049203fc03501d603f40a983430246081c13a8a71024a05e48288ab500fe0fb407683550fca0dfc1c18545024206f475e8ac506260c6414c8649055e141c28a8fcb1ede091c74940779cd2002c978801b1eb1012e7f08457200500ee1948119094200c488684e109b6040c861817100762f7c0b9403b8942012c08b837f01620d5401d83e900ee06d208cc0350652029408c832901d600d409680fd0916118c268935b09b61384361873702a6088409581570263081c0db812502f22a74155839d19e504b6758801f1d7504ae538845f006a054c36186b90e6e4254092817920a201fc1f6809b06aa08cc1bf84a2824b3e7c7e481a91ed9048e24580fd17f23b1c09f8eba81fb4f8c07e8fa104d23e0208cc329006a0464005939882333cfc00e8f8c81fb002c7b68f6f1d6207ec092409f9c8a006c77f40379cd6006c7c94035820a00d41cf8036806b00d407e8119237e04646fc8fb902be3df47848123013e0a2476141238296268c24583ed07ea41ac7db411d9cca004c6b540cba59a032c557816b2145046601a80fd0c5a044e089801d223d044e86d8f5e81fb041401a839f01fa044c0258119003a3d5479c8f531d560fd482080ea82333d2400f8f7c8227376400e8df881fb041401a804b022603f40059392822700d41cf80eb0226007400f807b1d723e4c1fa93908227044c07d813f1d69044e08981c1027e3dea089cf45021f0fd4064410b9e7600546b54109986e33840068e64820f041c6ed80191b59041e00e801b1b51013693f804d00de34da07ecdd7003a37aa048c307003a024207dcea11d7103467dc801119f5033e66f80111ef902e666e800d1cc102b600e8f7c801302fc004409f813e3b0a01bd03908fa00dc19f9227088e02861a88ebc813f3edc11381fb256a4acc3c281510e6227341014035806a002c04f8dd9006a002c9c9809f806a0414005839f01d64eb418a8f52812f155c2a8849702ad02367f48043201902263168fe680f3115c90b403f8c5a3e5201ac083273e01e401f804f01123df40138035261a13440ff8351237102263168f9504de33b44da822f035500fe01f80839bee37a201fd39f007e1b0c02187cd1f0a022406c8f870c0e0fd4994403f810601e4021803f02864e2201fc6c300861b1435e872b0ee21bcc3168fab1cda01840448247238a119406c81ab033a453c06881e5007e33b2041c04f00f300840c181ef00f237ac7c8807b1f261b0c362935d07ea1f343c691da80f300c40f7818300863afc7818fa9271637ca03bc23103b901d618d807880df007493b40658796121a02cc5a32819014624b80ac809f3e0c024c62d1f4d011e9c98dd88087115c0804023840e338403d8022806f009c8bd918b093a0fa481c40358ae23e1a014c1f502b9002e01a80430052002c00f8049003a005401b8019136a011a024c01915c100d6027800701d6010c00c8015003a00a400f804900a20a8c02c826d130a00d46a34059803a005400c800f0092014402c8cb501e231ca02cc01d002a00644da8051930a014202ac7c32589013e0148043000e03ac00c862d27ca01261328b7b0e661cd480e874b16f2062c8814043809e00a201ac113043d00ae15580ea805300d401480e70016007c01580150032003c0ed9339034a02fc69a8c9f03aa455c1ee934503a60a7473c941b045239ec738901716fa088a015c035000600a4073800b003e001c0158f0f26723f1406186c300021cdc3a286d701f606740d18cf5006635fc0e881392056))) (q (q (ReplayFast.packedGroup 6 0x1d64c2800b1e91004e6ac80610025008e13586c3017201d2006cf691cc23ad40068f748027394c7a68f510026008a054cebd0a62077a016c6b70e6200b201dc3f30ef61e3415989e8805b1adc36a8367034e51049a8803b00590216009921080cb41842388065079e03a4513816901520832017c2a90109003600692ef005d02261df808881a309ac15f40cf800a05dc23e898520720cfc0608277224e111c98a83e728a207fa03ec01700f9032e05f802681871dbc3c580bb802e0ef4600943a81731cdc8de4093812602e200fc01f021502060408128812f001c075405381de025a023c0111ecd010e0238005272a014c00880430b520b92021c053008602c49cb404380a6010c058c3f30161014e0028091000a4e54029939f000e4e642d3828f017618b47af8f7904a23dd205dcf491e9e09447a84053850e4e7c003939907e607cc06580530c5a02ec061811281973d547a48f4f06c6450c0a180610c9a46fc16c40c98d8a016a062c999030100c60e48030817704449d0405b8ee21dec02d40b5877e2aca058c47d2072045419f408f87ee023a055d317035a317a052c6c7231100a61e0802881430aac122402983f200a204ec01d002a361a04dc3bd0776358a04bc00324aa0f3c0c283b2812b18b47fe40938032003c656409180221dfc0088f4a811b005411d4089a58a498490e4081802a006469c407d8782468a03ac4912106460c9ee4073800a1dfa035cc5d0b5603bc13b406389a21e2202dc363180d014606e8e5080230144008807300b602fc031934d237e01ac3628f4d0ef6022c7aa4063817e01d403e862d186230b4089908f00d61b140e48f6f0f1a018c17a921c80fb02fc07580c51c8501d6060830a80c70fc4316908f02f61b14599907d244a2d940fb87cf0956123c26984330b66177a010c62d004100460088f5300224f62015c47314e9004603a8063068600441cf820b07e2014403e81f90056081c13a8b4101b63ce43cb8f5480570e7c755802b01d501f615b80bd020d018e028801100ea039c03e839f008e03ac040802b017a46fa015c02b0556018a040c2b7002101f61f88f491bb607e40158463091604cc822816f2026096c17182ab09d21ddc26b8c0280570e7c268802b01f101d6039801100a209b403a8d59002e0ada03ac39f04da03ac3168f4706064eca008d399002201cc028808118ba005c19c83a501ae02446ac8b6d1a85018e03a84628097118c03e8460802301cc02880890022006c0468cd70096396413680eb1bbe018c1558f4c80c707e41fb8062811b014462e8017067202446ac8d4b05560514099408981023d349cb808198ba4adc2458c11008d01f624580de80eb122c099407380a201b69908f4880c7495c17c813280b74f647a9405180a23d4c9ec805180b601441278f4c80b7093c9cb8051809a001c02889b51ca101460038f431e72018c6ab81d700261b0c3a28b791dd901361e69038808b09b46ae40439e9a00f60038f3880770fb404d809480630edc35c870b212a054c9ad812f074204dc039808080531824072401f803a005c6ab4005803e001406084a108be0434232846309b609842b2804500624564073834317be11cc0b8841f06aa0d741bf844d088e4ff41368c35007600f47c08fc519e63f1c01480e0807b027419a876b0c5a1cc48008fa11a2608949a8403b800a1284060846309b6117c2398171003e107c1aa837f17be04341368c35006245641308565089a111c9fe835d08ca134401d803d207a51cc8f68d80807b3df47db8cef1f6600a47da403b800a128400f80c104da118c26d845f08e605c420f835506fe2f7c0868c35008a09842b2844d088e4ff402d815106ba11942688031068600ec01e93b100863cd46648f2f04ce098a021c2ab026a1c4438483bd045a1da44c58d9c807b022401e827f198600a478d403d855626e40a0403b807e00ec5768330807747ac9af40258c5a359a010c00902250016002803b004a00f47e58f89030600840058fd51f7201b40688042807700140268025003e060c0108ecb00763b0a026c005004a00f400f834300420134028807d01a501460f7800b030600847a4806d0ade007c03a8457077630ac02882a3186e473a03acfd319ee07d48b9819a80db060c00f80d508ae3d42026c0210306007c7c2803b1ef9001601283010c5a01b4012803d000a03d478640058042060c026801f1fd202348068017000a3692026c00b007a0132036c0250c5a00f47d0856f003e060c0108fab1f2a115c615805101aa0a8c0848042807b007c04b856f081a50548eb89c3093a02ea013c01701690096082802508fa00f4013404d81d64064185403d867e489c1ba80a0807318b47d64025809a009401aceb700163aaa012c04d004a3e1c0058f52804b009402681f500163d54005803504d6464c39b87330e6240747a48f4d0f16002c00f9017038e0724152803d00da02fc849826d007101b600f93e10d6e006c69a80051ced00e6268943b1ab100960268f7d1f0609d401a8f810072337c0678025008611940308f8480733df47c48f810072190c0368f391cc63bf400f80a51f0a018434485a308ca11cc23c841f012601d46b4409380360ef40e8936280db3e047be801f017e050c240826d1f0a01b41f281e31e720eec0e9946b167d00e677e8f7d1f02) (ReplayFast.packedGroup 6 0x2cdc3574003803e002c0018b46803f000c02180331ab5000e002801f0086000c00080230136024c79e86c5050e016c7a04003803e00dc0218005000600cc6ae40038086000c07880250045000e0088287008601bc00180a91ee900de00f80430066355a00fc00b003a01840388473003e05fc0de8caf00d5007e2a9802f003e3cb2017c06108e61a2412684e502ce010403f401f803603cc1ec8126803701842328689049a00142b9807f0c3606e2009c051001f00440078039003a0004073802f010600cc00987450c5a35dc057937280270004073801d005e020c01993e10235003e006800f00a2020c0088f9300f61b9c6b580531e5a021c0888e68801f0044005800d00223e4c0198d6b006a3cb402f83f101420aac12380b51cca050c7c840018002001c000800f0026006c026801f006e019436284650ee2011c1db91491dfe0aac06a40478062122c1734037873e00da00dc39f003600de05580428037032c00d808d1a99006e847800d003d004e0298000801f0004029800100f200146b68005073e02ac174803100ea3e2c780848b002e02dc7ce400180020344005800f0066010a007c0790002004c0078005001600240234013800a004c04089b5013a018a000c0891e5a01e400680090036000435c808700e61da43c38f93010600cc0458d7480370034796801b1f2602f408e80330106043c77f401b801a3cb400b801b006e02f469980330106043c04f4037802e003401b8d75022200cc03a402f8c5a00ba055c0351e5900be0fc86c507ee1adc4c487cf005e178a044c00b00120042031c005136a3d5a01fc4d1015500869c48f848013003407580090086008401f802301063cb40568072807f010c00582ab001a020c79683f300e639a407d909302a6018a010c005001203ac0698043001a00fc14380050c5a3f7c7fb8f9d00260082027c00501a500fe0068005009e00fc12b8f8a807f010c0028013007e09940448ed8809f0aac021800d000a013c005803f807e3cb2027cf8b0b7e381a013c01d004d00fe00e80051efe3e64013d3ed00d1002601f8009001600fc004800501b6007400181ef009d00269cf800500124e5c05480270066359a01fc00d007e01b204cc1a506c62b9c72d87730f7629ec3b7848b0132453a053c0051bf501ce1f98072813700cc00f409988ca00b2001c0030191025e00180c280df000c03740138006004a01dc0030075012e001804a8117000c05d405b8006016a03fc00300fd021e00182b680ef000c080407380060ad2038c00304a901ae00184a280d3000c07f406580062f2a029c003067100d60018c5c8067000c136403180064ada016c00308bd009e001802680430864011400fa76e008a001c00f0046003c0058073001e002c0189105001a000c010800f008600d405f80e70006014c31686c5211e4a44361802d1ebe1dc40e4819d0e8a001c1b183331ede0edc01990b10135014e04b800e806300140f78090801f00c4007939c8063014c00680311ef9014e05f8e63003600347be4019800a036a007c0bf001e398c00c806b00633e240028f7f006a124400186c521062a543bd83ed06c63e0c0f78f87011601a4796400fa6e60aac1158077023602fc001800f1e5a00c404180651cd2423c0e481d30c5a3eac1ea8ba70a1a01c2018c00f1e5a0aac05f803523c200c4847862d26b6074c26881751f5500c6734801900a616a4735400f817e003c0418087055600d484780312609003e0078099211e074c9c44099817e021e0068e68801f02fc0438e690032003c0ea821b1939021e847817b039207ac00185a300c21a24858845908e611e43b183df0ce614dc04c4077855602fc0028e67014e006401f9137211e1b147cc806103921dc42328086807f01ac006800b007d01ae006800b1ef900d60609185006a18b403b405180160042006c00d05d23cb4006805100d601d423e800501623dfc06b80ce80d711f419f8389071a3af44c280c1170e001425280cf0a6214b42134051819a0ba4796805100ea40e41db8005249a036a028c47d019e0cfc81c83b704e201ac4da835d000a3cb4028877b0f1a0e9c268845d09160d2406dcf9d0c5a3dfa053ce67048e3dfa028c0511cce3cf400c86c480a301443628019001e3272028cea900a23d1c2488a94801b033c0538005136a002c04881ef017209c400680a98c5a008a053c0050016024405c8b8708fa033c81c833f03aa029c1eb838d015206ca06bc33f07120e3481c83b7170e41840f08f2d03aa035c068c00501a1035e75e848b037614c421391650105035679d822b1ad5034e0118f7e81a318b47ce40cb83a6281a049c0111e7902260e9908f001101d605c8082808b3e0c7bf8ad91ef900ae060802a805b010c049802d19b901062b2940e80270074009403d83b20222011c0050011004e0218017008900260058f4b001600f403a80131e9a008c02180410011008e0218041237e1b1406580232699032e008810100b63d441438f4e8047008c7aa4013807a01d46ac8f4d019601d46ac8f4d077a005c8da80eb08ca004a037c26d00dd01d603a80b98016010a006c00d19b901d603a800301723ee47d7924f00464d2a05cc007207211f405f80eb01720cfc1ae83b70016394c7aa8f4b1e9a4d34838849104d603441f687390f72334205cc00b0025)) (q (ReplayFast.packedGroup 5 0x3bda00ac00b002700cc009800d0029004e0068033002600cc00b8d6b1aae02ac01a802701d5005e00b809b25761b1c055862d00d23e5200bc033055600146a68eff001e3c0200ac001000a3e646b98f9100063c0a009cf7d1ad2003c0274011802e006c009801f00223e1c0108f2d0156014c01880831ad2122c00a8c108043004400f80170036004c0008f8503a63e1c0148021010500a6052803a804300347be800f006635a2008c0110035007e00b801b0026008a00dc0050032008c3168020802f003400b80050036007c7d78fbd000a3f040008fbf0c1200cc05381f900a63eec96592d0803f005c00d801f014e00040028fbf1f5e35ec7e080291f79007e00d8017000200147df8faf1af63f047de81d707824b143e18097006a3eea00dc0170c5a007c0008005006a006c7fb8fdf1ff63fc401983bb1b32075c04b80548043002c7b4401f802e01d400d862d03f200040028ff71fbe3fec01486091b32014c7f883bb26c1006e00b80050129005e008801b002e0004005800d1f1e3e440478083006635ac01e80aa8037003407b80178022006c00b800b0091006e00b80231f05005e00f801b002e00840118d68804300840288d748043008408d401f80a6007a010c0990021007e019807506c6006c5ff819f03f230f200dc0010022002c01040178036005c00780011f09006e0118017801e000c00080c6801f0f04001801703ae49cc00d816300ba0d7c1b186db0e8a1f0c4f392bb0b7a16ec15c84f1042a003c30691350fa5003e278867d0e8a279c95d82df057211940eb85d520ae1a0c3fc802d0eaa0ab400793c68037005c00d85bd0d861f0a00dc07d145a20043eb86cb0782015c00b835f06c6006c90791dc803741d40eb89e70426028c36191890f864b942dd4003802e000c1e091b500060f0400b8465005a122c00d833314ee1daa00dc3c103ae005c1b086c50f8a16f400d86db0e8a4aec15380850e0d006e82d80b300b9000e00180a9001300040104003802e00040018023211e075c0e88f78800700040018f2d00ca11949398faa8007005c0008fab1f1201a4363816c80030034000806d0002000c0028091002e010c01a806100e211cc00481710c260362000c0030016005400f802b005e3cb4000824d0ada0184239801b037a01fa000c01f0006002c00a802b005e000400484d100fd00be2d180050062019425e8465018a1292000cf2d00020054002806708ca00b42458044805700bc00f8003002a002c038802b00fe05c4272801b1e5900be00f800b00060184038802b08ca05c42a98613005e0164796803f00cd007e00580031dfe050c0308e6508ca) (q (ReplayFast.packedGroup 2 0x40068b468003001400e801900020d8c025800900ee139479640018032001400e80011f46003c03b8d7100a63cb2002c0430007004c0058013004600cc012800d0026008c0018005001e4c82002c00d0026008c00180051eae001c7b080eb012e1d140b64003801a000400a80051eca00cc6b18f5d0006) (ReplayFast.packedGroup 0 0x3017200040f780108003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31228 : (runProg 6 (evenMask 217) (s31228,get4 s31228 0) p31228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [63] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h66 h67 h77 h82 h83 h85 h89 h105 h114 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s31228 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3877,(R Z7806 u123 123),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1194,Z4969,Z1194,Z1194⟩,⟨Z2007,Z6254,Z2007,Z2007⟩,⟨Z2837,(R Z7123 u89 89),Z2837,Z2837⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4194,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),Z5160,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 (R u105 Z2172 105) 122),Z6731,(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,⟨(R (R Z3180 u58 58) u61 61),Z7251,(R (R Z3180 u58 58) u61 61),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨(R Z559 u67 67),Z4454,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1607 96),Z5304,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),Z6842,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3434,(R (R Z7414 u77 77) u83 83),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4744,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1852,Z5772,Z1852,Z1852⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6987 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3660,(R (R Z7580 u83 83) u89 89),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z152,Z3998,Z152,Z152⟩,⟨(R u32 Z1221 32),Z5052,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2026,(R Z6362 u82 82),Z2026,Z2026⟩,⟨Z2885,Z7148,Z2885,Z2885⟩⟩,⟨⟨Z377,Z4258,Z377,Z377⟩,⟨(R u96 Z1458 96),Z5198,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2230 105),Z6754,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R u125 Z3253 125),(R Z7298 u77 77),(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨Z614,Z4518,Z614,Z614⟩,⟨(R u96 Z1652 96),Z5393,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),(R Z6888 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3467,(R (R Z7451 u77 77) u123 123),Z3467,Z3467⟩⟩,⟨⟨Z991,Z4775,Z991,Z991⟩,⟨Z1873,(R Z5974 u82 82),Z1873,Z1873⟩,⟨(R u113 Z2708 113),Z7027,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3716,(R (R Z7610 u83 83) u123 123),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4062,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,Z5077,Z1307,Z1307⟩,⟨(R u112 Z2061 112),(R Z6517 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3000 57),(R Z7186 u123 123),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4322,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u32 Z1533 32),Z5230,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),(R (R Z6782 u77 77) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3325,(R (R Z7330 u83 83) u123 123),Z3325,Z3325⟩⟩,⟨⟨Z694,Z4586,Z694,Z694⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5524,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2459 48),(R Z6917 u77 77),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3521,(R (R Z7495 u82 82) u83 83),Z3521,Z3521⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4843,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1943,(R Z6050 u83 83),Z1943,Z1943⟩,⟨Z2770,Z7060,Z2770,Z2770⟩,⟨Z3813,(R Z7701 u89 89),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z283,Z4126,Z283,Z283⟩,⟨Z1371,Z5129,Z1371,Z1371⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6658,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R u125 Z3133 125),(R (R Z7213 u82 82) u123 123),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨(R Z509 u66 66),Z4386,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1575 32),Z5263,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u125 (R u105 Z2333 105) 125),(R Z6808 u83 83),(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,⟨Z3385,Z7373,Z3385,Z3385⟩⟩,⟨⟨Z748,Z4662,Z748,Z748⟩,⟨Z1820,Z5592,Z1820,Z1820⟩,⟨(R u112 Z2485 112),(R Z6953 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3617,(R Z7531 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4921,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1971,Z6130,Z1971,Z1971⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7089 u82 82),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3839,Z7744,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3881,(R Z7835 u123 123),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R Z1198 u85 85),Z4979,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2014,(R Z6287 u123 123),Z2014,Z2014⟩,⟨Z2841,Z7129,Z2841,Z2841⟩⟩,⟨⟨Z334,Z4210,Z334,Z334⟩,⟨(R u32 Z1430 32),Z5173,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u122 Z2182 122),(R Z6737 u89 89),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u125 (R u122 Z3189 122) 125),Z7259,(R u125 (R u122 Z3189 122) 125),(R u125 (R u122 Z3189 122) 125)⟩⟩,⟨⟨Z565,Z4470,Z565,Z565⟩,⟨(R u32 Z1636 32),Z5330,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z6848,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3441,(R (R Z7434 u77 77) u89 89),Z3441,Z3441⟩⟩,⟨⟨Z895,Z4756,Z895,Z895⟩,⟨Z1857,Z5819,Z1857,Z1857⟩,⟨Z2662,Z6993,Z2662,Z2662⟩,⟨Z3666,(R (R (R Z7586 u83 83) u89 89) u123 123),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z161,Z4014,Z161,Z161⟩,⟨(R u96 Z1236 96),Z5060,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,(R Z6381 u82 82),Z2030,Z2030⟩,⟨Z2891,(R Z7161 u123 123),Z2891,Z2891⟩⟩,⟨⟨Z383,Z4274,Z383,Z383⟩,⟨(R u21 Z1477 21),Z5204,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2243 48),Z6759,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7307 u82 82) u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z622,Z4534,Z622,Z622⟩,⟨(R u96 Z1658 96),Z5413,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2430 112),Z6895,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3493,(R (R Z7459 u77 77) u123 123),Z3493,Z3493⟩⟩,⟨⟨Z1001,Z4789,Z1001,Z1001⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5990,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2719 113),(R Z7039 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3758,(R Z7623 u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z247,Z4078,Z247,Z247⟩,⟨Z1321,Z5086,Z1321,Z1321⟩,⟨(R u112 Z2070 112),Z6534,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3009,(R Z7192 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z472,Z4338,Z472,Z472⟩,⟨(R u96 Z1547 96),Z5236,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),(R Z6788 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3333,(R Z7347 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R Z719 u77 77),Z4602,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5534,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2466 48),(R Z6930 u123 123),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3542,(R (R Z7512 u82 82) u89 89),Z3542,Z3542⟩⟩,⟨⟨Z1095,Z4864,Z1095,Z1095⟩,⟨Z1954,Z6070,Z1954,Z1954⟩,⟨Z2780,(R (R Z7068 u77 77) u82 82),Z2780,Z2780⟩,⟨Z3821,(R Z7708 u89 89),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z293,Z4142,Z293,Z293⟩,⟨Z1376,Z5138,Z1376,Z1376⟩,⟨(R Z2158 u41 41),Z6713,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R u125 Z3140 125),(R Z7221 u83 83),(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨Z518,Z4406,Z518,Z518⟩,⟨(R u32 Z1579 32),Z5267,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),(R Z6813 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3394,(R Z7390 u123 123),Z3394,Z3394⟩⟩,⟨⟨Z770,Z4678,Z770,Z770⟩,⟨Z1830,Z5689,Z1830,Z1830⟩,⟨(R u113 Z2517 113),(R (R Z6960 u83 83) u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,(R (R Z7537 u82 82) u123 123),Z3632,Z3632⟩⟩,⟨⟨(R Z1147 u82 82),Z4929,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1975,Z6150,Z1975,Z1975⟩,⟨Z2819,(R (R Z7096 u83 83) u89 89),Z2819,Z2819⟩,⟨Z3859,(R Z7764 u123 123),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1206 32),Z4999,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2018,(R (R Z6306 u77 77) u89 89),Z2018,Z2018⟩,⟨Z2867,(R Z7135 u123 123),Z2867,Z2867⟩⟩,⟨⟨(R Z347 u67 67),Z4226,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1444 96),Z5184,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2209,Z6742,Z2209,Z2209⟩,⟨Z3211,Z7268,Z3211,Z3211⟩⟩,⟨⟨Z591,Z4486,Z591,Z591⟩,⟨(R u96 Z1643 96),Z5357,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,Z6858,Z2401,Z2401⟩,⟨Z3449,(R (R Z7439 u77 77) u89 89),Z3449,Z3449⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4763,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1863,Z5883,Z1863,Z1863⟩,⟨Z2672,(R Z6999 u123 123),Z2672,Z2672⟩,⟨Z3675,(R Z7592 u83 83),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z184,Z4030,Z184,Z184⟩,⟨(R u96 Z1244 96),Z5065,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),(R (R Z6395 u82 82) u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 Z2984 122),(R Z7174 u82 82),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z392,Z4290,Z392,Z392⟩,⟨Z1519,Z5213,Z1519,Z1519⟩,⟨(R u48 Z2253 48),(R Z6766 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7312 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4550,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1734 u33 33),Z5426,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2434 112),(R Z6903 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3500,(R (R Z7477 u77 77) u123 123),Z3500,Z3500⟩⟩,⟨⟨Z1035,Z4802,Z1035,Z1035⟩,⟨(R Z1920 u97 97),Z6014,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2749,Z7045,Z2749,Z2749⟩,⟨Z3762,(R Z7689 u89 89),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z262,Z4094,Z262,Z262⟩,⟨(R Z1333 u58 58),Z5097,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2076 112),(R Z6562 u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3052,(R (R Z7202 u82 82) u83 83),Z3052,Z3052⟩⟩,⟨⟨(R Z483 u9 9),Z4354,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1557 96),Z5251,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,(R (R Z6795 u82 82) u89 89),Z2295,Z2295⟩,⟨Z3341,Z7353,Z3341,Z3341⟩⟩,⟨⟨Z724,Z4618,Z724,Z724⟩,⟨Z1799,Z5547,Z1799,Z1799⟩,⟨(R u112 Z2473 112),(R Z6936 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3566,(R (R Z7517 u82 82) u89 89),Z3566,Z3566⟩⟩,⟨⟨(R u21 Z1101 21),Z4885,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1958,(R Z6094 u123 123),Z1958,Z1958⟩,⟨(R Z2785 u114 114),(R Z7076 u77 77),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3826,(R (R Z7721 u89 89) u123 123),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4158,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z5144,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R u105 Z2164 105),(R Z6720 u89 89),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u125 Z3151 125),(R Z7239 u89 89),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4422,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),Z5277,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),(R Z6830 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3412,(R (R Z7401 u77 77) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R Z774 u77 77),Z4694,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1840,Z5697,Z1840,Z1840⟩,⟨(R u113 Z2613 113),(R Z6965 u83 83),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3641,(R Z7552 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u21 Z1159 21),Z4936,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1989,(R Z6178 u82 82),Z1989,Z1989⟩,⟨Z2827,(R Z7101 u83 83),Z2827,Z2827⟩,⟨Z3863,(R Z7774 u123 123),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1215 32),Z5019,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2022,(R Z6318 u77 77),Z2022,Z2022⟩,⟨Z2876,Z7141,Z2876,Z2876⟩⟩,⟨⟨(R Z352 u67 67),Z4242,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1451 96),Z5189,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2219 105),(R Z6749 u77 77),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R Z3235 u61 61),(R Z7288 u123 123),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z600,Z4502,Z600,Z600⟩,⟨(R u96 Z1648 96),Z5374,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),(R Z6872 u123 123),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3456,(R Z7445 u77 77),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4769,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1868,Z5958,Z1868,Z1868⟩,⟨(R Z2676 u114 114),(R Z7007 u123 123),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3710,(R Z7600 u83 83),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4046,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u57 Z1258 57),Z5069,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u48 Z2047 48),(R Z6434 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z7179,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z404,Z4306,Z404,Z404⟩,⟨(R u32 Z1523 32),Z5225,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z6771,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3321,(R Z7322 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z676,Z4570,Z676,Z676⟩,⟨Z1749,Z5445,Z1749,Z1749⟩,⟨Z2453,Z6908,Z2453,Z2453⟩,⟨Z3506,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4817,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1929,Z6035,Z1929,Z1929⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7051 u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3794,(R (R Z7695 u89 89) u123 123),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4110,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1360,Z5108,Z1360,Z1360⟩,⟨(R u105 Z2116 105),(R Z6594 u123 123),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u122 Z3092 122),(R Z7207 u82 82),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z501,Z4370,Z501,Z501⟩,⟨(R u96 Z1561 96),Z5258,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u105 Z2326 105),(R Z6800 u82 82),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3375,Z7365,Z3375,Z3375⟩⟩,⟨⟨Z738,Z4642,Z738,Z738⟩,⟨(R (R Z1815 u67 67) u97 97),Z5564,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2478 112),(R (R Z6948 u82 82) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,(R Z7523 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z1114,Z4910,Z1114,Z1114⟩,⟨Z1966,(R Z6110 u77 77),Z1966,Z1966⟩,⟨Z2796,(R (R Z7084 u82 82) u89 89),Z2796,Z2796⟩,⟨Z3830,Z7733,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z309,Z4174,Z309,Z309⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z5151,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6725,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨(R u125 (R Z3156 u121 121) 125),(R Z7244 u89 89),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨Z544,Z4438,Z544,Z544⟩,⟨(R u96 Z1603 96),Z5294,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),(R Z6835 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3428,(R (R Z7407 u77 77) u82 82),Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4726,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1847,Z5744,Z1847,Z1847⟩,⟨Z2646,(R Z6982 u89 89),Z2646,Z2646⟩,⟨Z3649,(R (R Z7559 u82 82) u123 123),Z3649,Z3649⟩⟩,⟨⟨(R u21 Z1164 21),Z4946,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2001,Z6198,Z2001,Z2001⟩,⟨Z2833,(R Z7118 u89 89),Z2833,Z2833⟩,⟨Z3873,Z7787,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3878,Z7808,(R u65 Z28 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4971,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2009,Z6262,Z2009,Z2009⟩,⟨Z2838,(R Z7124 u89 89),Z2838,Z2838⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4198,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1420 32),Z5163,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u122 Z2176 122),Z6732,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R (R Z3181 u58 58) u61 61),Z7253,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨(R Z560 u67 67),Z4458,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1608 96),Z5305,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),Z6843,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3436,(R (R Z7418 u77 77) u83 83),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4745,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1853,Z5777,Z1853,Z1853⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6988 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3661,(R (R Z7582 u83 83) u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z158,Z4002,Z158,Z158⟩,⟨(R u96 Z1229 96),Z5055,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2027,(R Z6366 u82 82),Z2027,Z2027⟩,⟨Z2887,(R Z7150 u123 123),Z2887,Z2887⟩⟩,⟨⟨Z378,Z4262,Z378,Z378⟩,⟨Z1463,Z5201,Z1463,Z1463⟩,⟨Z2233,Z6755,Z2233,Z2233⟩,⟨(R Z3262 u123 123),(R Z7302 u77 77),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z616,Z4522,Z616,Z616⟩,⟨(R u96 Z1653 96),Z5395,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),(R Z6890 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3488,(R Z7455 u77 77),Z3488,Z3488⟩⟩,⟨⟨Z992,Z4778,Z992,Z992⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z5978 u83 83),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u125 (R u113 Z2712 113) 125),(R Z7029 u123 123),(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩,⟨Z3719,(R Z7618 u83 83),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4066,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,Z5080,Z1309,Z1309⟩,⟨(R u112 Z2064 112),(R Z6518 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3003 57),(R (R Z7188 u77 77) u82 82),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨(R u32 Z1534 32),Z5231,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),(R Z6783 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3326,(R Z7343 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z695,Z4590,Z695,Z695⟩,⟨Z1765,Z5525,Z1765,Z1765⟩,⟨(R u48 Z2460 48),(R Z6918 u82 82),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3522,(R (R Z7496 u82 82) u83 83),Z3522,Z3522⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4854,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1950,(R Z6058 u89 89),Z1950,Z1950⟩,⟨Z2774,Z7062,Z2774,Z2774⟩,⟨Z3816,(R (R Z7703 u89 89) u123 123),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z287,Z4130,Z287,Z287⟩,⟨Z1373,Z5132,Z1373,Z1373⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R Z6665 u123 123),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R u125 Z3134 125),(R (R Z7216 u83 83) u89 89),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨(R Z510 u66 66),Z4390,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1576 32),Z5264,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u125 Z2335 125),(R Z6809 u83 83),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3388,(R Z7375 u123 123),Z3388,Z3388⟩⟩,⟨⟨Z749,Z4666,Z749,Z749⟩,⟨Z1821,Z5603,Z1821,Z1821⟩,⟨(R u112 Z2487 112),(R Z6954 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3618,(R Z7533 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4923,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1972,Z6134,Z1972,Z1972⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7090 u82 82),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3841,(R Z7746 u123 123),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3882,(R Z7838 u123 123),(R u1 Z36 1)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4985,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2015,(R (R Z6294 u77 77) u82 82),Z2015,Z2015⟩,⟨Z2864,Z7131,Z2864,Z2864⟩⟩,⟨⟨Z335,Z4214,Z335,Z335⟩,⟨(R u32 Z1431 32),Z5174,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2189,Z6738,Z2189,Z2189⟩,⟨(R u125 (R u122 Z3190 122) 125),Z7261,(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩,⟨⟨Z567,Z4474,Z567,Z567⟩,⟨(R u32 Z1638 32),Z5332,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2389 112),Z6850,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3445,(R (R Z7435 u77 77) u89 89),Z3445,Z3445⟩⟩,⟨⟨Z900,Z4757,Z900,Z900⟩,⟨Z1858,Z5833,Z1858,Z1858⟩,⟨Z2663,Z6995,Z2663,Z2663⟩,⟨Z3668,(R Z7588 u83 83),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4018,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u96 Z1238 96),Z5061,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),(R Z6386 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2892,Z7163,Z2892,Z2892⟩⟩,⟨⟨Z385,Z4278,Z385,Z385⟩,⟨(R u21 Z1483 21),Z5206,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2247 48),Z6760,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7309 u82 82) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z628,Z4538,Z628,Z628⟩,⟨Z1712,Z5417,Z1712,Z1712⟩,⟨(R u112 Z2431 112),Z6896,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3495,(R Z7463 u77 77),Z3495,Z3495⟩⟩,⟨⟨Z1005,Z4791,Z1005,Z1005⟩,⟨Z1899,Z5994,Z1899,Z1899⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z7042 u89 89),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,⟨Z3759,(R (R Z7625 u83 83) u123 123),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z258,Z4082,Z258,Z258⟩,⟨Z1324,Z5088,Z1324,Z1324⟩,⟨(R u112 Z2071 112),Z6538,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3012 57),(R Z7193 u77 77),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z475,Z4342,Z475,Z475⟩,⟨(R u96 Z1548 96),Z5241,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),(R Z6789 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3335,(R Z7348 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R Z720 u77 77),Z4606,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5537,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2467 48),(R (R Z6932 u77 77) u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3559,(R (R Z7513 u82 82) u89 89),Z3559,Z3559⟩⟩,⟨⟨(R u21 Z1096 21),Z4866,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1955,Z6078,Z1955,Z1955⟩,⟨(R Z2781 u114 114),(R (R Z7071 u77 77) u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3823,(R (R Z7710 u89 89) u123 123),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4146,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1380,Z5139,Z1380,Z1380⟩,⟨(R (R Z2159 u41 41) u58 58),Z6714,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u125 Z3141 125),(R Z7223 u83 83),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z519,Z4410,Z519,Z519⟩,⟨(R u32 Z1580 32),Z5269,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R Z6814 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3395,(R Z7393 u123 123),Z3395,Z3395⟩⟩,⟨⟨(R Z771 u77 77),Z4682,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1832,Z5691,Z1832,Z1832⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R Z6961 u83 83),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121)⟩,⟨Z3633,(R Z7541 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z1148,Z4931,Z1148,Z1148⟩,⟨Z1976,Z6153,Z1976,Z1976⟩,⟨Z2821,(R Z7097 u83 83),Z2821,Z2821⟩,⟨Z3860,Z7770,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u32 Z1209 32),Z5001,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2019,(R (R Z6307 u77 77) u89 89),Z2019,Z2019⟩,⟨Z2869,Z7137,Z2869,Z2869⟩⟩,⟨⟨(R Z348 u67 67),Z4230,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1445 96),Z5185,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2211 u41 41),Z6743,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨(R Z3232 u61 61),(R Z7270 u123 123),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z593,Z4490,Z593,Z593⟩,⟨(R u96 Z1644 96),Z5359,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2403 48),(R Z6861 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,(R (R Z7440 u77 77) u89 89),Z3452,Z3452⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4764,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1865,Z5887,Z1865,Z1865⟩,⟨Z2673,Z7001,Z2673,Z2673⟩,⟨Z3680,(R Z7593 u83 83),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z186,Z4034,Z186,Z186⟩,⟨(R u96 Z1245 96),Z5066,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),(R Z6410 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 Z2985 122),(R Z7175 u83 83),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z398,Z4294,Z398,Z398⟩,⟨(R u32 Z1520 32),Z5217,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),(R Z6768 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7314 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4554,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5427,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R Z6904 u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3501,(R Z7479 u77 77),Z3501,Z3501⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4805,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R Z1922 u97 97),(R Z6022 u123 123),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2750,Z7047,Z2750,Z2750⟩,⟨Z3763,(R Z7691 u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z263,Z4098,Z263,Z263⟩,⟨(R u122 Z1349 122),Z5104,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2079,Z6570,Z2079,Z2079⟩,⟨(R Z3075 u58 58),(R (R Z7204 u82 82) u89 89),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z484 u9 9),Z4358,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1558 96),Z5254,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2304,(R Z6796 u82 82),Z2304,Z2304⟩,⟨Z3351,Z7354,Z3351,Z3351⟩⟩,⟨⟨Z735,Z4626,Z735,Z735⟩,⟨Z1808,Z5549,Z1808,Z1808⟩,⟨(R u112 Z2474 112),(R Z6941 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3572,(R (R Z7518 u82 82) u89 89),Z3572,Z3572⟩⟩,⟨⟨(R u21 Z1102 21),Z4887,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1959,Z6105,Z1959,Z1959⟩,⟨(R Z2786 u114 114),(R Z7078 u77 77),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3827,(R Z7723 u89 89),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4162,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1409 u89 89) u123 123),Z5145,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u122 (R u105 Z2165 105) 122),Z6721,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z7240 u89 89),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4426,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),Z5280,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),(R Z6831 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3417,(R (R Z7402 u77 77) u82 82),Z3417,Z3417⟩⟩,⟨⟨Z775,Z4710,Z775,Z775⟩,⟨Z1843,Z5720,Z1843,Z1843⟩,⟨(R (R Z2626 u83 83) u123 123),(R Z6966 u83 83),(R (R Z2626 u83 83) u123 123),(R (R Z2626 u83 83) u123 123)⟩,⟨Z3642,(R Z7553 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R u21 Z1160 21),Z4938,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1990,(R Z6180 u82 82),Z1990,Z1990⟩,⟨Z2828,(R Z7102 u83 83),Z2828,Z2828⟩,⟨Z3864,Z7782,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3986,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1216 32),Z5030,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2023,(R Z6330 u77 77),Z2023,Z2023⟩,⟨Z2878,(R Z7143 u123 123),Z2878,Z2878⟩⟩,⟨⟨Z353,Z4246,Z353,Z353⟩,⟨(R u96 Z1452 96),Z5192,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2224,(R Z6750 u82 82),Z2224,Z2224⟩,⟨Z3236,(R (R Z7294 u77 77) u83 83),Z3236,Z3236⟩⟩,⟨⟨Z605,Z4506,Z605,Z605⟩,⟨(R u96 Z1649 96),Z5378,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z6884,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3460,(R Z7447 u77 77),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4772,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1869,Z5962,Z1869,Z1869⟩,⟨(R Z2677 u114 114),Z7011,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3712,(R Z7601 u83 83),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4050,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u57 Z1261 57),Z5070,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u48 Z2048 48),(R Z6493 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),Z7180,(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z405,Z4310,Z405,Z405⟩,⟨(R u32 Z1530 32),Z5227,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),Z6773,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3322,(R Z7324 u83 83),Z3322,Z3322⟩⟩,⟨⟨Z678,Z4574,Z678,Z678⟩,⟨(R (R Z1759 u97 97) u114 114),Z5455,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2456 48),Z6911,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3515,(R (R Z7491 u82 82) u83 83),Z3515,Z3515⟩⟩,⟨⟨(R Z1040 u83 83),Z4818,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1930,(R Z6042 u77 77),Z1930,Z1930⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7053 u77 77),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3799,(R Z7697 u89 89),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4114,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1362,Z5113,Z1362,Z1362⟩,⟨(R u105 Z2122 105),Z6606,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R u122 Z3093 122),(R Z7209 u82 82),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z504,Z4374,Z504,Z504⟩,⟨Z1572,Z5259,Z1572,Z1572⟩,⟨(R u125 (R u105 Z2327 105) 125),(R Z6802 u82 82),(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,⟨Z3378,Z7366,Z3378,Z3378⟩⟩,⟨⟨Z739,Z4646,Z739,Z739⟩,⟨(R (R Z1817 u67 67) u97 97),Z5570,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2480 112),(R Z6949 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3614,(R Z7525 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z1137,Z4915,Z1137,Z1137⟩,⟨Z1968,(R Z6114 u82 82),Z1968,Z1968⟩,⟨Z2797,(R Z7085 u82 82),Z2797,Z2797⟩,⟨Z3831,Z7735,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z310,Z4182,Z310,Z310⟩,⟨Z1413,Z5152,Z1413,Z1413⟩,⟨(R u105 Z2169 105),Z6726,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R u125 (R Z3157 u121 121) 125),(R (R Z7246 u89 89) u123 123),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z545,Z4442,Z545,Z545⟩,⟨(R u96 Z1604 96),Z5299,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),(R (R Z6837 u89 89) u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3430,(R (R (R Z7409 u77 77) u82 82) u123 123),Z3430,Z3430⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4730,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1848,Z5745,Z1848,Z1848⟩,⟨Z2647,(R Z6983 u89 89),Z2647,Z2647⟩,⟨Z3651,(R (R Z7562 u82 82) u123 123),Z3651,Z3651⟩⟩,⟨⟨Z1167,Z4948,Z1167,Z1167⟩,⟨Z2002,Z6202,Z2002,Z2002⟩,⟨Z2834,(R Z7119 u89 89),Z2834,Z2834⟩,⟨Z3874,(R Z7789 u123 123),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3879,(R Z7810 u123 123),(R u65 Z29 65)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4972,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2010,(R Z6285 u123 123),Z2010,Z2010⟩,⟨Z2839,(R (R Z7126 u89 89) u123 123),Z2839,Z2839⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4202,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z5165,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2178 122),(R Z6734 u82 82),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R Z3182 u61 61),(R Z7255 u123 123),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R Z562 u67 67),Z4462,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1624,Z5306,Z1624,Z1624⟩,⟨(R u112 Z2386 112),Z6844,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3437,(R (R Z7419 u77 77) u83 83),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4751,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1854,Z5784,Z1854,Z1854⟩,⟨Z2659,(R (R Z6990 u89 89) u123 123),Z2659,Z2659⟩,⟨Z3663,(R (R Z7583 u83 83) u89 89),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z159,Z4006,Z159,Z159⟩,⟨(R u96 Z1232 96),Z5058,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2028,(R Z6370 u82 82),Z2028,Z2028⟩,⟨Z2888,Z7158,Z2888,Z2888⟩⟩,⟨⟨Z379,Z4266,Z379,Z379⟩,⟨Z1466,Z5202,Z1466,Z1466⟩,⟨(R Z2240 u123 123),Z6756,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7303 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z617,Z4526,Z617,Z617⟩,⟨(R u96 Z1654 96),Z5399,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z6891,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3489,(R Z7456 u77 77),Z3489,Z3489⟩⟩,⟨⟨Z993,Z4779,Z993,Z993⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5979 u83 83),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),(R Z7032 u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3741,(R Z7619 u83 83),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4070,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1312,Z5081,Z1312,Z1312⟩,⟨(R u112 Z2065 112),(R (R Z6525 u89 89) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3005,(R (R Z7189 u77 77) u83 83),Z3005,Z3005⟩⟩,⟨⟨Z470,Z4330,Z470,Z470⟩,⟨(R u32 Z1535 32),Z5232,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R Z6784 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3327,(R Z7344 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z697,Z4594,Z697,Z697⟩,⟨Z1770,Z5526,Z1770,Z1770⟩,⟨(R u48 Z2461 48),(R Z6921 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3524,(R (R Z7497 u82 82) u83 83),Z3524,Z3524⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4860,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1951,Z6062,Z1951,Z1951⟩,⟨Z2775,Z7063,Z2775,Z2775⟩,⟨Z3817,(R Z7706 u89 89),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z288,Z4134,Z288,Z288⟩,⟨Z1374,Z5134,Z1374,Z1374⟩,⟨Z2136,(R Z6666 u123 123),Z2136,Z2136⟩,⟨(R u125 Z3135 125),(R Z7217 u83 83),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨(R Z511 u66 66),Z4394,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1577 32),Z5265,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u125 (R u105 Z2338 105) 125),(R Z6810 u83 83),(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,⟨Z3392,(R Z7386 u123 123),Z3392,Z3392⟩⟩,⟨⟨Z767,Z4670,Z767,Z767⟩,⟨Z1822,Z5658,Z1822,Z1822⟩,⟨(R u113 Z2511 113),(R Z6955 u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,(R Z7534 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R Z1145 u85 85),Z4924,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1973,Z6138,Z1973,Z1973⟩,⟨Z2817,(R Z7091 u82 82),Z2817,Z2817⟩,⟨Z3854,(R Z7757 u123 123),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3883,(R Z7844 u123 123),(R u1 Z37 1)⟩,⟨Z1201,Z4996,Z1201,Z1201⟩,⟨Z2016,(R (R Z6298 u77 77) u83 83),Z2016,Z2016⟩,⟨Z2865,Z7132,Z2865,Z2865⟩⟩,⟨⟨Z336,Z4218,Z336,Z336⟩,⟨(R u32 Z1432 32),Z5176,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2198,Z6739,Z2198,Z2198⟩,⟨(R u125 (R u122 Z3191 122) 125),(R Z7263 u123 123),(R u125 (R u122 Z3191 122) 125),(R u125 (R u122 Z3191 122) 125)⟩⟩,⟨⟨Z588,Z4478,Z588,Z588⟩,⟨(R u32 Z1640 32),Z5333,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2390 112),(R Z6854 u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3446,(R (R Z7436 u77 77) u89 89),Z3446,Z3446⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4760,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1859,Z5848,Z1859,Z1859⟩,⟨Z2664,Z6996,Z2664,Z2664⟩,⟨Z3670,(R Z7589 u83 83),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4022,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1241 96),Z5062,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),(R (R Z6393 u82 82) u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7165 u123 123),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z386,Z4282,Z386,Z386⟩,⟨(R Z1489 u61 61),Z5208,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2248 48),(R Z6762 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7310 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z634,Z4542,Z634,Z634⟩,⟨Z1723,Z5422,Z1723,Z1723⟩,⟨(R u112 Z2432 112),Z6897,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3496,(R (R Z7466 u77 77) u123 123),Z3496,Z3496⟩⟩,⟨⟨Z1014,Z4795,Z1014,Z1014⟩,⟨(R Z1918 u97 97),Z5998,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2734,Z7043,Z2734,Z2734⟩,⟨Z3760,(R (R Z7628 u83 83) u123 123),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z260,Z4086,Z260,Z260⟩,⟨(R Z1329 u58 58),Z5091,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u112 Z2073 112),Z6550,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3015 57),(R Z7198 u77 77),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z477,Z4346,Z477,Z477⟩,⟨(R u96 Z1549 96),Z5242,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),(R (R Z6791 u77 77) u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3337,(R Z7349 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R Z721 u77 77),Z4610,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1796,Z5543,Z1796,Z1796⟩,⟨(R u48 Z2471 48),(R (R Z6933 u77 77) u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3560,(R (R Z7514 u82 82) u89 89),Z3560,Z3560⟩⟩,⟨⟨(R u21 Z1099 21),Z4868,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1956,Z6081,Z1956,Z1956⟩,⟨(R Z2782 u114 114),(R Z7072 u77 77),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3824,(R Z7718 u89 89),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4150,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1385,Z5141,Z1385,Z1385⟩,⟨(R (R Z2161 u41 41) u58 58),(R Z6717 u82 82),(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,⟨(R u125 Z3145 125),(R (R Z7225 u83 83) u123 123),(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩,⟨⟨Z522,Z4414,Z522,Z522⟩,⟨(R u32 Z1581 32),Z5272,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),(R (R Z6816 u83 83) u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3397,(R (R (R Z7398 u77 77) u82 82) u83 83),Z3397,Z3397⟩⟩,⟨⟨(R Z772 u77 77),Z4686,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1834,Z5694,Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R Z6962 u83 83),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3635,(R Z7542 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u21 Z1149 21),Z4932,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1977,Z6154,Z1977,Z1977⟩,⟨Z2822,(R Z7098 u83 83),Z2822,Z2822⟩,⟨Z3861,Z7771,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3974,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1210 32),Z5007,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2020,(R Z6310 u77 77),Z2020,Z2020⟩,⟨Z2870,Z7139,Z2870,Z2870⟩⟩,⟨⟨(R Z349 u67 67),Z4234,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1446 96),Z5186,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2212 u41 41),Z6744,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R Z3233 u61 61),Z7279,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z595,Z4494,Z595,Z595⟩,⟨(R u96 Z1645 96),Z5361,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),Z6869,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3454,(R (R (R Z7442 u77 77) u89 89) u123 123),Z3454,Z3454⟩⟩,⟨⟨Z941,Z4766,Z941,Z941⟩,⟨Z1866,Z5954,Z1866,Z1866⟩,⟨Z2674,Z7004,Z2674,Z2674⟩,⟨Z3684,(R (R Z7595 u83 83) u123 123),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z187,Z4038,Z187,Z187⟩,⟨(R u96 Z1247 96),Z5067,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),(R Z6418 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2988 122),(R Z7177 u89 89),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z401,Z4298,Z401,Z401⟩,⟨(R u32 Z1521 32),Z5223,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),Z6769,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3317,(R (R Z7318 u82 82) u123 123),Z3317,Z3317⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4558,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5430,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z6906 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3503,(R (R Z7481 u77 77) u123 123),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4814,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R Z1923 u97 97),Z6030,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2754,Z7048,Z2754,Z2754⟩,⟨Z3764,(R Z7692 u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z265,Z4102,Z265,Z265⟩,⟨(R u122 Z1352 122),Z5106,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u105 Z2110 105),Z6578,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3077,(R Z7205 u82 82),Z3077,Z3077⟩⟩,⟨⟨Z497,Z4362,Z497,Z497⟩,⟨(R u96 Z1559 96),Z5255,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2310,(R Z6797 u82 82),Z2310,Z2310⟩,⟨Z3352,(R Z7360 u123 123),Z3352,Z3352⟩⟩,⟨⟨Z736,Z4634,Z736,Z736⟩,⟨(R (R Z1813 u67 67) u97 97),Z5562,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2476 112),(R (R Z6944 u77 77) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3589,(R (R (R Z7520 u82 82) u89 89) u123 123),Z3589,Z3589⟩⟩,⟨⟨(R u21 Z1104 21),Z4899,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1960,Z6106,Z1960,Z1960⟩,⟨Z2787,(R (R Z7080 u77 77) u123 123),Z2787,Z2787⟩,⟨Z3828,(R (R Z7725 u89 89) u123 123),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z300,Z4166,Z300,Z300⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z5146,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨(R u105 Z2166 105),Z6722,(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨(R u125 (R Z3153 u121 121) 125),(R Z7242 u89 89),(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4430,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),Z5287,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),(R Z6833 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,(R (R Z7403 u77 77) u82 82),Z3424,Z3424⟩⟩,⟨⟨Z777,Z4714,Z777,Z777⟩,⟨Z1845,Z5733,Z1845,Z1845⟩,⟨Z2628,(R Z6967 u83 83),Z2628,Z2628⟩,⟨Z3644,(R (R Z7555 u82 82) u123 123),Z3644,Z3644⟩⟩,⟨⟨(R u21 Z1161 21),Z4940,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1993,(R Z6182 u83 83),Z1993,Z1993⟩,⟨Z2830,(R Z7103 u83 83),Z2830,Z2830⟩,⟨Z3866,Z7783,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1218 32),Z5043,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2024,(R (R Z6342 u77 77) u123 123),Z2024,Z2024⟩,⟨Z2879,Z7146,Z2879,Z2879⟩⟩,⟨⟨Z354,Z4250,Z354,Z354⟩,⟨(R u96 Z1456 96),Z5194,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2226 105),(R Z6751 u83 83),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R u125 Z3251 125),(R (R Z7296 u77 77) u89 89),(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z612,Z4510,Z612,Z612⟩,⟨(R u96 Z1650 96),Z5380,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),(R Z6886 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3463,(R Z7448 u77 77),Z3463,Z3463⟩⟩,⟨⟨Z989,Z4773,Z989,Z989⟩,⟨Z1870,Z5963,Z1870,Z1870⟩,⟨(R Z2678 u114 114),Z7022,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3713,(R (R Z7603 u83 83) u123 123),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4054,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u57 Z1267 57),Z5071,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u48 Z2050 48),(R Z6494 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z7182,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4314,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1531 32),Z5228,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),Z6774,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3323,(R Z7326 u83 83),Z3323,Z3323⟩⟩,⟨⟨Z679,Z4578,Z679,Z679⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5459,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2457 48),Z6912,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3517,(R (R Z7492 u82 82) u83 83),Z3517,Z3517⟩⟩,⟨⟨(R Z1041 u82 82),Z4819,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1931,(R Z6045 u82 82),Z1931,Z1931⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7057 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3800,(R Z7699 u89 89),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4118,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1368,Z5116,Z1368,Z1368⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6610,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R u122 Z3094 122),(R Z7210 u82 82),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R Z506 u66 66),Z4378,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1573 32),Z5260,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u125 Z2329 125),(R (R Z6804 u82 82) u123 123),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3380,(R Z7368 u123 123),Z3380,Z3380⟩⟩,⟨⟨Z740,Z4650,Z740,Z740⟩,⟨Z1818,Z5582,Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R Z6950 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3615,(R Z7526 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z1141,Z4916,Z1141,Z1141⟩,⟨Z1969,(R Z6118 u83 83),Z1969,Z1969⟩,⟨Z2807,(R Z7086 u82 82),Z2807,Z2807⟩,⟨Z3832,Z7737,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z320,Z4186,Z320,Z320⟩,⟨(R u32 Z1414 32),Z5153,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z6727,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨Z3158,Z7248,Z3158,Z3158⟩⟩,⟨⟨Z548,Z4446,Z548,Z548⟩,⟨(R u96 Z1605 96),Z5302,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),Z6839,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3432,(R (R (R Z7412 u77 77) u83 83) u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4734,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1850,Z5746,Z1850,Z1850⟩,⟨Z2648,(R Z6984 u89 89),Z2648,Z2648⟩,⟨Z3654,(R (R Z7578 u83 83) u89 89),Z3654,Z3654⟩⟩,⟨⟨Z1173,Z4950,Z1173,Z1173⟩,⟨Z2004,(R Z6226 u123 123),Z2004,Z2004⟩,⟨Z2835,(R Z7120 u89 89),Z2835,Z2835⟩,⟨Z3875,(R Z7792 u123 123),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R Z7813 u123 123),(R u65 Z31 65)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4973,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2013,(R Z6286 u123 123),Z2013,Z2013⟩,⟨Z2840,Z7128,Z2840,Z2840⟩⟩,⟨⟨Z328,Z4206,Z328,Z328⟩,⟨(R u32 Z1426 32),Z5168,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u122 Z2179 122),(R Z6735 u83 83),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3184 u58 58),Z7257,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R Z564 u67 67),Z4466,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1629 32),Z5308,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),(R Z6846 u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3439,(R (R (R Z7421 u77 77) u83 83) u123 123),Z3439,Z3439⟩⟩,⟨⟨Z894,Z4754,Z894,Z894⟩,⟨Z1856,Z5800,Z1856,Z1856⟩,⟨Z2660,Z6992,Z2660,Z2660⟩,⟨Z3665,(R (R Z7584 u83 83) u89 89),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z160,Z4010,Z160,Z160⟩,⟨(R u96 Z1235 96),Z5059,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2029,(R Z6378 u82 82),Z2029,Z2029⟩,⟨Z2890,Z7159,Z2890,Z2890⟩⟩,⟨⟨Z380,Z4270,Z380,Z380⟩,⟨(R u21 Z1474 21),Z5203,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2242,Z6758,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7305 u77 77) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z621,Z4530,Z621,Z621⟩,⟨(R u96 Z1655 96),Z5401,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z6892,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3491,(R Z7457 u77 77),Z3491,Z3491⟩⟩,⟨⟨Z999,Z4785,Z999,Z999⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5986 u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u125 (R u113 Z2718 113) 125),Z7037,(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,⟨Z3756,(R (R Z7621 u83 83) u123 123),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4074,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1315,Z5083,Z1315,Z1315⟩,⟨(R u112 Z2067 112),(R (R Z6526 u89 89) u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3006,(R (R Z7191 u77 77) u89 89),Z3006,Z3006⟩⟩,⟨⟨Z471,Z4334,Z471,Z471⟩,⟨(R u96 Z1546 96),Z5235,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),(R Z6787 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3328,(R Z7345 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z714,Z4598,Z714,Z714⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5531,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z6922,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3525,(R (R (R Z7499 u82 82) u83 83) u123 123),Z3525,Z3525⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4861,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1953,Z6066,Z1953,Z1953⟩,⟨Z2776,(R Z7066 u123 123),Z2776,Z2776⟩,⟨Z3820,(R Z7707 u89 89),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z289,Z4138,Z289,Z289⟩,⟨Z1375,Z5136,Z1375,Z1375⟩,⟨Z2151,(R Z6694 u123 123),Z2151,Z2151⟩,⟨(R u125 Z3139 125),(R Z7218 u83 83),(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z512,Z4398,Z512,Z512⟩,⟨(R u32 Z1578 32),Z5266,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R Z6812 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3393,Z7388,Z3393,Z3393⟩⟩,⟨⟨Z769,Z4674,Z769,Z769⟩,⟨Z1828,Z5685,Z1828,Z1828⟩,⟨(R u113 Z2514 113),(R (R Z6957 u82 82) u123 123),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3620,(R Z7535 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4926,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1974,Z6146,Z1974,Z1974⟩,⟨Z2818,(R (R Z7093 u82 82) u123 123),Z2818,Z2818⟩,⟨Z3858,(R Z7761 u123 123),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1203 32),Z4998,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2017,(R (R Z6305 u77 77) u89 89),Z2017,Z2017⟩,⟨Z2866,Z7133,Z2866,Z2866⟩⟩,⟨⟨Z346,Z4222,Z346,Z346⟩,⟨(R u96 Z1440 96),Z5183,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2207,Z6740,Z2207,Z2207⟩,⟨(R u125 Z3193 125),Z7266,(R u125 Z3193 125),(R u125 Z3193 125)⟩⟩,⟨⟨Z590,Z4482,Z590,Z590⟩,⟨(R u32 Z1642 32),Z5338,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2399,Z6857,Z2399,Z2399⟩,⟨Z3447,(R (R Z7438 u77 77) u89 89),Z3447,Z3447⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4761,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1860,Z5871,Z1860,Z1860⟩,⟨Z2671,Z6997,Z2671,Z2671⟩,⟨Z3672,(R Z7591 u83 83),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4026,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1242 96),Z5064,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),(R (R Z6394 u82 82) u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R u57 (R Z2916 u41 41) 57) u58 58) u61 61),(R Z7168 u123 123),(R (R (R u57 (R Z2916 u41 41) 57) u58 58) u61 61),(R (R (R u57 (R Z2916 u41 41) 57) u58 58) u61 61)⟩⟩,⟨⟨Z389,Z4286,Z389,Z389⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5211,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2249 48),(R Z6765 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7311 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4546,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1725,Z5423,Z1725,Z1725⟩,⟨(R u112 Z2433 112),(R Z6899 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3498,(R Z7474 u77 77),Z3498,Z3498⟩⟩,⟨⟨Z1034,Z4799,Z1034,Z1034⟩,⟨(R Z1919 u97 97),Z6006,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2748,Z7044,Z2748,Z2748⟩,⟨Z3761,(R Z7688 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z261,Z4090,Z261,Z261⟩,⟨(R Z1330 u58 58),Z5093,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u112 Z2074 112),(R Z6561 u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,(R (R Z7200 u77 77) u123 123),Z3018,Z3018⟩⟩,⟨⟨Z478,Z4350,Z478,Z478⟩,⟨(R u96 Z1556 96),Z5249,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),(R (R Z6793 u82 82) u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3339,(R (R Z7351 u89 89) u123 123),Z3339,Z3339⟩⟩,⟨⟨Z723,Z4614,Z723,Z723⟩,⟨Z1797,Z5544,Z1797,Z1797⟩,⟨(R u112 Z2472 112),(R (R Z6935 u77 77) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3564,(R (R Z7516 u82 82) u89 89),Z3564,Z3564⟩⟩,⟨⟨(R u21 Z1100 21),Z4881,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1957,Z6082,Z1957,Z1957⟩,⟨(R Z2783 u114 114),(R Z7074 u77 77),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3825,(R Z7719 u89 89),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4154,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5143,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R Z2162 u58 58),(R Z6718 u83 83),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u125 Z3147 125),(R Z7238 u89 89),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z531,Z4418,Z531,Z531⟩,⟨(R u32 Z1582 32),Z5273,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),(R Z6829 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3399,(R (R (R Z7400 u77 77) u82 82) u89 89),Z3399,Z3399⟩⟩,⟨⟨(R Z773 u77 77),Z4690,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1837,Z5695,Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R Z6963 u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,(R (R Z7544 u82 82) u123 123),Z3639,Z3639⟩⟩,⟨⟨(R u21 Z1151 21),Z4933,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1978,(R Z6162 u123 123),Z1978,Z1978⟩,⟨Z2823,(R Z7099 u83 83),Z2823,Z2823⟩,⟨Z3862,Z7772,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3978,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1212 32),Z5014,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,(R Z6314 u77 77),Z2021,Z2021⟩,⟨Z2872,Z7140,Z2872,Z2872⟩⟩,⟨⟨(R Z351 u67 67),Z4238,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1450 96),Z5188,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2217 105),(R Z6746 u123 123),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R Z3234 u61 61),(R Z7281 u123 123),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z599,Z4498,Z599,Z599⟩,⟨(R u96 Z1646 96),Z5368,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),Z6870,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3455,(R Z7444 u77 77),Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4768,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1867,Z5955,Z1867,Z1867⟩,⟨(R Z2675 u114 114),Z7005,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3708,(R Z7599 u83 83),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4042,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1255,Z5068,Z1255,Z1255⟩,⟨(R u48 Z2045 48),(R Z6426 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2991 122),Z7178,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z403,Z4302,Z403,Z403⟩,⟨(R u32 Z1522 32),Z5224,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),Z6770,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3319,(R (R Z7321 u83 83) u89 89),Z3319,Z3319⟩⟩,⟨⟨Z671,Z4566,Z671,Z671⟩,⟨(R (R Z1737 u33 33) u50 50),Z5432,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z6907,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3505,(R (R Z7484 u77 77) u123 123),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4816,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1924,Z6034,Z1924,Z1924⟩,⟨(R (R Z2755 u50 50) u53 53),Z7049,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3793,(R Z7693 u89 89),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z267,Z4106,Z267,Z267⟩,⟨(R (R Z1354 u82 82) u89 89),Z5107,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u105 Z2113 105),Z6586,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R Z3078 u58 58),(R Z7206 u82 82),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z498,Z4366,Z498,Z498⟩,⟨(R u96 Z1560 96),Z5257,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2318 u41 41) u61 61),(R Z6798 u82 82),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨Z3372,Z7362,Z3372,Z3372⟩⟩,⟨⟨Z737,Z4638,Z737,Z737⟩,⟨(R (R Z1814 u67 67) u97 97),Z5563,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2477 112),(R (R Z6946 u82 82) u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3591,(R Z7522 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u21 Z1105 21),Z4904,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1963,Z6107,Z1963,Z1963⟩,⟨Z2795,(R (R Z7082 u82 82) u83 83),Z2795,Z2795⟩,⟨Z3829,(R (R Z7728 u89 89) u123 123),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z308,Z4170,Z308,Z308⟩,⟨(R (R Z1411 u83 83) u123 123),Z5147,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R u105 Z2167 105),Z6723,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7243 u89 89),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4434,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),Z5293,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),(R Z6834 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3427,(R (R Z7406 u77 77) u82 82),Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4718,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1846,Z5743,Z1846,Z1846⟩,⟨Z2645,(R (R Z6969 u83 83) u123 123),Z2645,Z2645⟩,⟨Z3645,(R Z7557 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R u21 Z1163 21),Z4945,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1996,(R Z6190 u89 89),Z1996,Z1996⟩,⟨Z2831,(R (R Z7105 u83 83) u123 123),Z2831,Z2831⟩,⟨Z3868,(R Z7785 u123 123),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3994,Z141,Z141⟩,⟨(R u32 Z1219 32),Z5046,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,(R (R Z6350 u82 82) u83 83),Z2025,Z2025⟩,⟨Z2882,Z7147,Z2882,Z2882⟩⟩,⟨⟨Z375,Z4254,Z375,Z375⟩,⟨(R u96 Z1457 96),Z5197,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2228 105),(R Z6753 u89 89),(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R u125 Z3252 125),(R Z7297 u77 77),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z613,Z4514,Z613,Z613⟩,⟨(R u96 Z1651 96),Z5390,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),(R Z6887 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3465,(R Z7449 u77 77),Z3465,Z3465⟩⟩,⟨⟨Z990,Z4774,Z990,Z990⟩,⟨Z1871,(R Z5970 u77 77),Z1871,Z1871⟩,⟨(R Z2680 u114 114),(R Z7025 u123 123),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3715,(R Z7608 u83 83),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4058,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5072,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2058 112),(R Z6498 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z7184,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4318,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨(R u32 Z1532 32),Z5229,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),(R Z6777 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3324,(R Z7327 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z680,Z4582,Z680,Z680⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5478,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2458 48),Z6913,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3519,(R (R Z7493 u82 82) u83 83),Z3519,Z3519⟩⟩,⟨⟨(R u21 Z1044 21),Z4822,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1934,(R Z6046 u82 82),Z1934,Z1934⟩,⟨Z2764,Z7058,Z2764,Z2764⟩,⟨Z3810,(R Z7700 u89 89),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z282,Z4122,Z282,Z282⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R Z6622 u123 123),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R Z3103 u123 123),(R Z7211 u82 82),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z507 u66 66),Z4382,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1574 32),Z5261,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u105 Z2332 105),(R (R Z6807 u83 83) u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3384,Z7372,Z3384,Z3384⟩⟩,⟨⟨Z747,Z4658,Z747,Z747⟩,⟨Z1819,Z5583,Z1819,Z1819⟩,⟨(R u112 Z2483 112),(R Z6951 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3616,(R (R Z7529 u82 82) u123 123),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4917,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1970,(R Z6126 u89 89),Z1970,Z1970⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7087 u82 82),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3835,(R Z7739 u123 123),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4190,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1418 32),Z5158,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2171 105),(R Z6729 u123 123),(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R (R Z3179 u58 58) u61 61),Z7249,(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z557,Z4450,Z557,Z557⟩,⟨(R u96 Z1606 96),Z5303,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),Z6840,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3433,(R (R Z7413 u77 77) u83 83),Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4737,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1851,Z5766,Z1851,Z1851⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6986 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3656,(R (R Z7579 u83 83) u89 89),Z3656,Z3656⟩⟩,⟨⟨Z1184,Z4960,Z1184,Z1184⟩,⟨Z2006,(R Z6250 u89 89),Z2006,Z2006⟩,⟨Z2836,(R Z7122 u89 89),Z2836,Z2836⟩,⟨Z3876,Z7804,Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31228 ok31228)
