import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326259) (lf 129751768203276) (lf 57349)) (node (lf 1315079681179164676) (lf 918834390481076278) (lf 1062940778772709414) (lf 1315079681179164676)) (node (lf 99135754527527676485877768) (lf 9150404802561591132190) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1089999767986520226) (lf 725157614727577612) (lf 1089999767986520226) (lf 1089999767986520226))) (node (node (lf 900812294652559497) (lf 3514795) (lf 9530310670) (lf 900812294652559497)) (node (lf 7583703085) (lf 14631329918) (lf 134156257230956) (lf 7583703085)) (node (lf 8707800064226900869260) (lf 6862999537914772619308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177937) (lf 11141390374) (lf 16175177937) (lf 16175177937))) (node (node (lf 113811198828687) (lf 734172511369134104) (lf 10067181590) (lf 113811198828687)) (node (lf 3825541145) (lf 9297915701458217795608) (lf 1099008059235991656) (lf 3825541145)) (node (lf 64327403610195) (lf 7527109350565335220276) (lf 64327403610195) (lf 64327403610195)) (node (lf 2056315) (lf 1157560358258262098) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598984) (lf 837761900606865448) (lf 1126034055449444378) (lf 10330428900450345598984)) (node (lf 516153) (lf 7379409283991684235292) (lf 516153) (lf 516153)) (node (lf 6241820749) (lf 119859250708538) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 129751499767816) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 9076680866765797359628) (lf 2483101701)) (node (lf 57727112241189) (lf 102265520832570) (lf 9076707902657212792870) (lf 57727112241189)) (node (lf 181424653697099) (lf 954849990877544478) (lf 181424653697099) (lf 181424653697099)) (node (lf 7047028777) (lf 88520215904270) (lf 7047028777) (lf 7047028777))) (node (node (lf 42334217674763) (lf 3252619) (lf 9076680867865308987406) (lf 42334217674763)) (node (lf 1378133375436881971) (lf 7526983229984559317008) (lf 111057654333490) (lf 1378133375436881971)) (node (lf 114912858267791) (lf 7600977387255553949740) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675407239156768820) (lf 13556596769) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 97316510998665) (lf 89620398915608) (lf 9002893895968383074326) (lf 97316510998665)) (node (lf 34638576115739) (lf 7379508360984463310872) (lf 34638576115739) (lf 34638576115739)) (node (lf 16443449557) (lf 927840485056823348) (lf 16443449557) (lf 16443449557)) (node (lf 2072701) (lf 9076428662987640897544) (lf 2072701) (lf 2072701))) (node (node (lf 1270031589472165898) (lf 107213659029544) (lf 16375513124) (lf 1270031589472165898)) (node (lf 2105533) (lf 981883685282676764) (lf 2105533) (lf 2105533)) (node (lf 9298154428528259072156) (lf 1135026966556016716) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3490065) (lf 1098953083654569992) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617368583) (lf 3195211) (lf 6124994650483552600078) (lf 2617368583)) (node (lf 59926672416805) (lf 1117002669690388552) (lf 16509747250) (lf 59926672416805)) (node (lf 8634058123378647646346) (lf 7379508369780556333096) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1639371844329504812) (lf 141297310908438) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 112711552835723) (lf 3441021) (lf 1098956382189453326) (lf 112711552835723)) (node (lf 16443220149) (lf 5829873772398985314328) (lf 9076743947946906239044) (lf 16443220149)) (node (lf 7583965263) (lf 6862999539014284247086) (lf 7583965263) (lf 7583965263)) (node (lf 9298262528114529304756) (lf 16375619700) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295441541) (lf 918823944650850332) (lf 294938) (lf 14295441541)) (node (lf 4094009373) (lf 837753099346460696) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 981886985562439734) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 675614717875765256) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302559) (lf 1135001675037114412) (lf 1126007667169984548) (lf 1302559)) (node (lf 1459212463857270853) (lf 119857237442588) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1056861) (lf 1135023662786642004) (lf 1056861) (lf 1056861)) (node (lf 3391773) (lf 6124994649384040972300) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760533807327459983364) (lf 3277139) (lf 909805195020763150) (lf 79791760533807327459983364)) (node (lf 1360121175547961382) (lf 116559171993684) (lf 137452242026566) (lf 1360121175547961382)) (node (lf 130306155323595) (lf 9298059825442386935848) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167116) (lf 141301337702426) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43432789811215) (lf 756694357259911184) (lf 1125982378402283542) (lf 43432789811215)) (node (lf 135802505322663) (lf 8855148807692109463576) (lf 1098987168515031110) (lf 135802505322663)) (node (lf 14027399313) (lf 9150485876150976970798) (lf 14027399313) (lf 14027399313)) (node (lf 16577872054) (lf 1157533969039278148) (lf 16577872054) (lf 16577872054))) (node (node (lf 47830836371463) (lf 900809546275553310) (lf 13556596762) (lf 47830836371463)) (node (lf 4228341807) (lf 9298086838244058185752) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 100064014549046) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 91268592222216) (lf 2105585) (lf 2105585))) (node (node (lf 999903581619609750) (lf 918833290969448500) (lf 1108019656671526948) (lf 999903581619609750)) (node (lf 4899528711) (lf 981879287370317854) (lf 4899528711) (lf 4899528711)) (node (lf 1777873) (lf 141303082745889) (lf 1777873) (lf 1777873)) (node (lf 3522857) (lf 1062926485121433612) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1138821) (lf 3506485) (lf 882782497342373900) (lf 1138821)) (node (lf 30239321546759) (lf 100066497577014) (lf 7453367402570055188518) (lf 30239321546759)) (node (lf 110514274869385) (lf 981886983951826974) (lf 110514274869385) (lf 110514274869385)) (node (lf 134156258156740) (lf 10805673996) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 5033271307) (lf 3309933) (lf 137448483930126) (lf 5033271307)) (node (lf 91882494582086001678942224) (lf 136350381621368) (lf 137455329034356) (lf 91882494582086001678942224)) (node (lf 1695823) (lf 810742496698466348) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 91266444738593) (lf 16577896691) (lf 16577896691))) (node (node (lf 927837191354310794) (lf 878294296514854936) (lf 137449020801046) (lf 927837191354310794)) (node (lf 12416639145) (lf 774702704563159064) (lf 9076897092324469669996) (lf 12416639145)) (node (lf 12544200349672429731908) (lf 9297996781644673400884) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 207816154374202) (lf 141304022384744) (lf 207816154374202) (lf 207816154374202))) (node (node (lf 10330573028833030774792) (lf 918826693899681832) (lf 945847186716147748) (lf 10330573028833030774792)) (node (lf 466993) (lf 7379454319987958022172) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 954873077937373256) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 882780298319118344) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 8707754992490189996044) (lf 4630814725)) (node (lf 89464347826477860678582280) (lf 1135009371618508858) (lf 1062940778773151782) (lf 89464347826477860678582280)) (node (lf 181424653688842) (lf 1117012564959494174) (lf 181424653688842) (lf 181424653688842)) (node (lf 66527500509225) (lf 945844441963970574) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 24740957888517) (lf 3473785) (lf 9002902898769591320590) (lf 24740957888517)) (node (lf 1482805) (lf 7822203192758487072784) (lf 1108000964973576242) (lf 1482805)) (node (lf 113813078204559) (lf 981897980007792684) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905641320661) (lf 14093533217) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237139) (lf 1116982327987077144) (lf 9076689879462610255894) (lf 1237139)) (node (lf 137451705696443) (lf 981883685014241304) (lf 137451705696443) (lf 137451705696443)) (node (lf 9003002018649834406084) (lf 981901279079596084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 114852675792889672658419804) (lf 7231763262812585050120) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 837764099630121004) (lf 108856349179940) (lf 1286173)) (node (lf 1450145) (lf 981886983817609244) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 1135019264740130892) (lf 6376054815) (lf 6376054815)) (node (lf 3375385) (lf 5534662810227242549260) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 9076473702282449567758) (lf 4765048839)) (node (lf 11068532865974057410572) (lf 109964250038344) (lf 115461874925636) (lf 11068532865974057410572)) (node (lf 51132458688581) (lf 7379517376979811090472) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127639757) (lf 1157554856673509398) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552868493) (lf 3359103) (lf 10066542614) (lf 112711552868493)) (node (lf 65424767508503) (lf 6198817661073102192664) (lf 1126007667170279492) (lf 65424767508503)) (node (lf 5436448785) (lf 810743596210094126) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511255) (lf 17248993398) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 810733705035399300) (lf 119857707450396) (lf 129749620129818) (lf 810733705035399300)) (node (lf 12685107373) (lf 900803494129762328) (lf 12685107373) (lf 12685107373)) (node (lf 5973401625) (lf 9150485880549023481910) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577470046) (lf 747672307484540936) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 34636696870927) (lf 819750800632234030) (lf 1062958370958917668) (lf 34636696870927)) (node (lf 117111747322053) (lf 6346436652957855711262) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056849) (lf 1117024663613931632) (lf 1056849) (lf 1056849)) (node (lf 3522845) (lf 7748308127873434304524) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760605869320014209028) (lf 3424597) (lf 91268994875406) (lf 79791760605869320014209028)) (node (lf 11879702695) (lf 116559172321364) (lf 134153975529546) (lf 11879702695)) (node (lf 112713566560397) (lf 918826691416653864) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 141303619682330) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81604190059559036492267526) (lf 837759150552727568) (lf 7453232285785140805654) (lf 81604190059559036492267526)) (node (lf 1107989974287311014) (lf 6346436649659320827928) (lf 1062960569982451786) (lf 1107989974287311014)) (node (lf 185823237144659) (lf 981901278676942894) (lf 185823237144659) (lf 185823237144659)) (node (lf 113643749955258445950812216) (lf 1107993268392067105) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10256777031044749778950) (lf 89620801568798) (lf 16375513114) (lf 10256777031044749778950)) (node (lf 4228309023) (lf 9298113859841822457880) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 1116992771602710582) (lf 138003542139083) (lf 138003542139083)) (node (lf 3219847) (lf 7453232278088559411208) (lf 3219847) (lf 3219847))) (node (node (lf 270367) (lf 954870335466537012) (lf 108862791794726) (lf 270367)) (node (lf 113263121064130) (lf 9297942726354516951070) (lf 113263121064130) (lf 113263121064130)) (node (lf 1712289) (lf 88519813054472) (lf 1712289) (lf 1712289)) (node (lf 3506477) (lf 7231871351402665394188) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 76972793675788) (lf 1204363)) (node (lf 100617059377319) (lf 1116992774085738550) (lf 9224254833649393369126) (lf 100617059377319)) (node (lf 119310502109321) (lf 900806792664645662) (lf 119310502109321) (lf 119310502109321)) (node (lf 974919) (lf 1157554856002420748) (lf 974919) (lf 974919))) (node (node (lf 9597722763) (lf 3441009) (lf 78072305303566) (lf 9597722763)) (node (lf 16174686383) (lf 5829855753602429288464) (lf 945863679390810162) (lf 16174686383)) (node (lf 43435743043599) (lf 981884785868062764) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 2105394) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 810737553325326360) (lf 82470351814678) (lf 26939175854089)) (node (lf 12416622745) (lf 7600842268271616311320) (lf 12416622745) (lf 12416622745)) (node (lf 14564368595) (lf 981894682009731124) (lf 14564368595) (lf 14564368595)) (node (lf 138005018534075) (lf 1157562559697469558) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 119309428007063) (lf 954870334661230632) (lf 1125991174495322148) (lf 119309428007063)) (node (lf 1564861) (lf 7527046286976412385308) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 1135026966287581256) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 7305793433487435923464) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155205) (lf 3227975) (lf 8707773006888699510796) (lf 1155205)) (node (lf 828759099802173576) (lf 927851485340483656) (lf 9076861025044543668262) (lf 828759099802173576)) (node (lf 129207314784459) (lf 1134993975972691998) (lf 129207314784459) (lf 129207314784459)) (node (lf 2056427) (lf 1157554856136638478) (lf 2056427) (lf 2056427))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 8707773007988211138574) (lf 81000833945388945089052676)) (node (lf 64324987412517) (lf 981886983012302864) (lf 1108015258624950322) (lf 64324987412517)) (node (lf 14966972615) (lf 954857687458938924) (lf 14966972615) (lf 14966972615)) (node (lf 139104933028021) (lf 852001) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147957907) (lf 756694358065217564) (lf 9076707893861119770646) (lf 12147957907)) (node (lf 1548349) (lf 7600878297068635340824) (lf 1548349) (lf 1548349)) (node (lf 65426781003847) (lf 1135006070466068532) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792886373586534460) (lf 675614712641273864) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10478164982626875817996) (lf 918841537910636588) (lf 134148203626532) (lf 10478164982626875817996)) (node (lf 1614019) (lf 918820094346887196) (lf 1614019) (lf 1614019)) (node (lf 14967070927) (lf 1080977168723214414) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 639588116256112652) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3457357) (lf 891790796242763790) (lf 13745036271621)) (node (lf 130304812884109) (lf 112161125810252) (lf 135253084520516) (lf 130304812884109)) (node (lf 59928551710733) (lf 7600896320263237877800) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057823949) (lf 10804822042) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6346382602072256233604) (lf 3473791) (lf 82466727821334) (lf 6346382602072256233604)) (node (lf 65424633258007) (lf 6715326495137909162008) (lf 909835983359918150) (lf 65424633258007)) (node (lf 14027448525) (lf 7822239238048180518958) (lf 14027448525) (lf 14027448525)) (node (lf 8523800631) (lf 17249026170) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087519223940) (lf 756694358199435294) (lf 882796790993436698) (lf 954862087519223940)) (node (lf 12685058205) (lf 900803496814116888) (lf 12685058205) (lf 12685058205)) (node (lf 8120901705) (lf 918834387998048310) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893308837950) (lf 747672307484622856) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 52228882882575) (lf 918829992434565166) (lf 1126010965704917028) (lf 52228882882575)) (node (lf 7822338331541218279556) (lf 6862945487022662680606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1827033) (lf 136354072608888) (lf 1827033) (lf 1827033)) (node (lf 3490079) (lf 76969169600524) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92919001391241) (lf 3424599) (lf 747675610448707598) (lf 92919001391241)) (node (lf 12819226767) (lf 138549404860502) (lf 129756465823826) (lf 12819226767)) (node (lf 130306155323589) (lf 119858042421288) (lf 130306155323589) (lf 130306155323589)) (node (lf 16108044494) (lf 1318948) (lf 16108044494) (lf 16108044494))) (node (node (lf 87420906365067) (lf 918823943845543952) (lf 9002758787979561713686) (lf 87420906365067)) (node (lf 1515577) (lf 6862945483724127797272) (lf 9224471026222716846154) (lf 1515577)) (node (lf 133605361344659) (lf 1080959576537169966) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775554745) (lf 1098987168514752545) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100615985504407) (lf 1134996726899245086) (lf 134148203626522) (lf 100615985504407)) (node (lf 8523341855) (lf 1134990677303279640) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 981896881435672634) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293443) (lf 9076545756577952743432) (lf 3293443) (lf 3293443))) (node (node (lf 1319071) (lf 1080962877555081268) (lf 129753513033766) (lf 1319071)) (node (lf 1646665) (lf 7822230222052832739358) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 747672313591545864) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 8707610877302113878028) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 7305793435686459179020) (lf 1597587)) (node (lf 1384489) (lf 900827140340645946) (lf 9002902911963730853926) (lf 1384489)) (node (lf 972888033719779464) (lf 981896879556624414) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584161865) (lf 747686058359308302) (lf 7584161865) (lf 7584161865))) (node (node (lf 1155085) (lf 3539313) (lf 7453367389375915655182) (lf 1155085)) (node (lf 11879653521) (lf 5829873768000938803216) (lf 909835981346619442) (lf 11879653521)) (node (lf 114912858300615) (lf 9297996777246626889772) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867061) (lf 13288128545) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072136) (lf 900809545872900120) (lf 7305793441184017317910) (lf 82209907429036952849072136)) (node (lf 16711622809) (lf 9150368770466037219352) (lf 16711622809) (lf 16711622809)) (node (lf 14295916741) (lf 918833285802065972) (lf 14295916741) (lf 14295916741)) (node (lf 1135045111048782010) (lf 630578717978099720) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 32437673631771) (lf 1080956280485314600) (lf 13556596772) (lf 32437673631771)) (node (lf 2105535) (lf 6641611578635998052380) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 954875276960628812) (lf 14832803997) (lf 14832803997)) (node (lf 3375377) (lf 891787499989942280) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543577607) (lf 3457353) (lf 1107962482066784268) (lf 1543577607)) (node (lf 828759099802173576) (lf 109964249710664) (lf 13556596786) (lf 828759099802173576)) (node (lf 120410416439435) (lf 7527055300772736909352) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 10066599958) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95117487743115) (lf 3342715) (lf 945833994053369870) (lf 95117487743115)) (node (lf 93091568025198314593337380) (lf 981897978128744464) (lf 9002920942854914785348) (lf 93091568025198314593337380)) (node (lf 8191291231262545068174) (lf 119858311184428) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298276040563618513108) (lf 15838576673) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295670931) (lf 837759151358033948) (lf 1098960780235964438) (lf 14295670931)) (node (lf 8389107771) (lf 9150404799263056248856) (lf 8389107771) (lf 8389107771)) (node (lf 65426780905495) (lf 119858848055348) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067180253) (lf 675614714251886600) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12684861581) (lf 94568939438124) (lf 909834881834975268) (lf 12684861581)) (node (lf 1613893) (lf 119857237114908) (lf 1613893) (lf 1613893)) (node (lf 778321) (lf 116556688965716) (lf 778321) (lf 778321)) (node (lf 3277083) (lf 7748272099076415275020) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40133852274697) (lf 3457359) (lf 9529753614) (lf 40133852274697)) (node (lf 1062952877965025420) (lf 1080977171206242382) (lf 13288407110) (lf 1062952877965025420)) (node (lf 100344827939109294114947140) (lf 7822320299542938452008) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 2105370) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7527046286980775231620) (lf 878285499884830736) (lf 945838390623109142) (lf 7527046286980775231620)) (node (lf 101717107859607) (lf 7600770210677578252312) (lf 9002956972751445442630) (lf 101717107859607)) (node (lf 14027432137) (lf 7600959373956556062766) (lf 14027432137) (lf 14027432137)) (node (lf 16645021938) (lf 135247849472033) (lf 16645021938) (lf 16645021938))) (node (node (lf 30238650343447) (lf 878300893987373086) (lf 1125991174495322138) (lf 30238650343447)) (node (lf 16980091037) (lf 918817895323631640) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 954863182332723254) (lf 16711885013) (lf 16711885013)) (node (lf 1056889) (lf 891787497707962376) (lf 1056889) (lf 1056889))) (node (node (lf 122606218043535) (lf 95668451393582) (lf 134148204068900) (lf 122606218043535)) (node (lf 1630279) (lf 981877088347029534) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 1135043453995942008) (lf 1810649) (lf 1810649)) (node (lf 3227941) (lf 9395535884) (lf 3227941) (lf 3227941)))) (node (node (node (lf 756688309946753156) (lf 3408225) (lf 107761669537806) (lf 756688309946753156)) (node (lf 3288719401) (lf 136354072911992) (lf 15838576744) (lf 3288719401)) (node (lf 130305886822541) (lf 1134999473530830888) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380161132188991568) (lf 111061479538724) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 113810124972175) (lf 107212048089104) (lf 107762206408726) (lf 113810124972175)) (node (lf 8120639543) (lf 7822176175558769311768) (lf 1126015363751673938) (lf 8120639543)) (node (lf 8929206032956583854226) (lf 819754093999734836) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153058410315284664) (lf 141300801011786) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 100065759912082) (lf 810740302842593320) (lf 1098989367538040858) (lf 100065759912082)) (node (lf 12819292335) (lf 1080947481909264408) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967399051466) (lf 119859250380858) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3416479) (lf 108860778528776) (lf 3416479) (lf 3416479))) (node (node (lf 1368227) (lf 107214464335924) (lf 882796790993535014) (lf 1368227)) (node (lf 57729259986953) (lf 7379517371482252951582) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 1157533965012746248) (lf 1925283) (lf 1925283)) (node (lf 3195187) (lf 108861046964236) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 134149814779916) (lf 90117)) (node (lf 1315079681447600132) (lf 927841589735833654) (lf 1098969576328544294) (lf 1315079681447600132)) (node (lf 99135754527527676485861384) (lf 9297978755151535980574) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 1157507577001721868) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3539297) (lf 129751902421006) (lf 1138699)) (node (lf 3288670225) (lf 1117024659922944112) (lf 135255768875116) (lf 3288670225)) (node (lf 8707854109071898132620) (lf 7379508371979579588652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177905) (lf 17248337958) (lf 16175177905) (lf 16175177905))) (node (node (lf 783713206245908618) (lf 734173610880778264) (lf 129752439291926) (lf 783713206245908618)) (node (lf 8120639529) (lf 756688308737998872) (lf 1108015258624950376) (lf 8120639529)) (node (lf 51132995625029) (lf 7600896326860307644468) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827377979451) (lf 141303082745960) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10330573015638421454856) (lf 878304193193394216) (lf 11140382756) (lf 10330573015638421454856)) (node (lf 516129) (lf 7526983236581629083676) (lf 516129) (lf 516129)) (node (lf 8389369941) (lf 1080966173606936634) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 134149546344456) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 9224254819355742208012) (lf 4630585349)) (node (lf 57727112241161) (lf 119859251011642) (lf 9224281855247157641254) (lf 57727112241161)) (node (lf 1486230763086635018) (lf 119857371332638) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 66528037642313) (lf 1157532865903755278) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 24740957921293) (lf 3408249) (lf 7453376396575170412558) (lf 24740957921293)) (node (lf 168228903354419) (lf 981871589849284624) (lf 1062960569982206002) (lf 168228903354419)) (node (lf 14027448463) (lf 7822338316140471222316) (lf 14027448463) (lf 14027448463)) (node (lf 1675405039931916340) (lf 13557309514) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7674638256168252850316) (lf 107212584960024) (lf 9076680872263355498518) (lf 7674638256168252850316)) (node (lf 67623924949019) (lf 7527082313574408159256) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832804037) (lf 981897980544663604) (lf 14832804037) (lf 14832804037)) (node (lf 68727732084845) (lf 9224002615577585745928) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1270046982769180699) (lf 783720904101576748) (lf 16509747236) (lf 1270046982769180699)) (node (lf 1515697) (lf 810733703289798684) (lf 1515697) (lf 1515697)) (node (lf 1826911) (lf 119860458668108) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 1107960283043528712) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 82472901722126) (lf 4764852231)) (node (lf 59927477723173) (lf 1135017068199903304) (lf 16778215474) (lf 59927477723173)) (node (lf 8634058124478159274122) (lf 7600869298665473605672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441399271468) (lf 882787998994300950) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 112709673787525) (lf 3473789) (lf 1107963581578412046) (lf 112709673787525)) (node (lf 134153036562613) (lf 6198808653873847435288) (lf 1062957271447568452) (lf 134153036562613)) (node (lf 5436465169) (lf 7379508373079091216430) (lf 5436465169) (lf 5436465169)) (node (lf 9298276040562678857908) (lf 17248977012) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295670937) (lf 927831143905607708) (lf 107756703219738) (lf 14295670937)) (node (lf 8389107757) (lf 981886983549173784) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 7822320307239519846454) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345000124) (lf 9002686722688942260232) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 17044242358287) (lf 94568939765804) (lf 909835981346619428) (lf 17044242358287)) (node (lf 1459208065542299652) (lf 1080949680932519964) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 761889) (lf 138553095848022) (lf 761889) (lf 761889)) (node (lf 3440925) (lf 82472767504396) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760605864921497911300) (lf 3293523) (lf 945833992576598030) (lf 79791760605864921497911300)) (node (lf 11142112670088899641358) (lf 119860995842132) (lf 115462277578826) (lf 11142112670088899641358)) (node (lf 114912724082829) (lf 900812292907139112) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368016167084) (lf 10805379098) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43433863553039) (lf 774708755769425936) (lf 91269531746326) (lf 43433863553039)) (node (lf 135802505322647) (lf 9150296712871999160344) (lf 1107994367903989830) (lf 135802505322647)) (node (lf 16174948497) (lf 7822338317239982850094) (lf 16174948497) (lf 16174948497)) (node (lf 2039929) (lf 141300398358596) (lf 2039929) (lf 2039929))) (node (node (lf 47832447049751) (lf 900827138461597726) (lf 14093533210) (lf 47832447049751)) (node (lf 4228341791) (lf 927825094578389016) (lf 4228341791) (lf 4228341791)) (node (lf 1117012018828214424) (lf 1135026965079621686) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3162371) (lf 747672308289945608) (lf 3162371) (lf 3162371))) (node (node (lf 999903581619609742) (lf 918841538447507508) (lf 1126035154961088548) (lf 999903581619609742)) (node (lf 5839118407) (lf 7379481342685233922078) (lf 5839118407) (lf 5839118407)) (node (lf 2105561) (lf 141303619682337) (lf 2105561) (lf 2105561)) (node (lf 3391789) (lf 1107962482066227212) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 891789696731332620) (lf 1204357)) (node (lf 3691323431) (lf 119858982576182) (lf 7748515307749944885286) (lf 3691323431)) (node (lf 114912455614601) (lf 7527172388865490616350) (lf 114912455614601) (lf 114912455614601)) (node (lf 974953) (lf 17248124940) (lf 974953) (lf 974953))) (node (node (lf 1812062219) (lf 3342701) (lf 891790796242960398) (lf 1812062219)) (node (lf 11879702701) (lf 138549404876924) (lf 137455463252086) (lf 11879702701)) (node (lf 44535523139655) (lf 981883686356418604) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 1157554857747251238) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 774708756306296856) (lf 882787994900512790) (lf 1187857)) (node (lf 12416639129) (lf 6641611576436974796824) (lf 12416639129) (lf 12416639129)) (node (lf 12544308438262711230546) (lf 837768495193604148) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139105067229403) (lf 1157559260491448428) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 10268893321) (lf 918841537642201128) (lf 91266444738596) (lf 10268893321)) (node (lf 1056825) (lf 981877088212811804) (lf 1056825) (lf 1056825)) (node (lf 8389369885) (lf 9150539933640156676168) (lf 8389369885) (lf 8389369885)) (node (lf 3260681) (lf 891787497708077064) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9002902897670079692812) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 102265521160250) (lf 1098969576328986662) (lf 89464347826477860678565896)) (node (lf 120410416455883) (lf 1135026963469008926) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941739) (lf 1157540562485264398) (lf 1941739) (lf 1941739))) (node (node (lf 42334217674757) (lf 3506553) (lf 9076689875064563744782) (lf 42334217674757)) (node (lf 31339638579237) (lf 981883684477370384) (lf 129749620686898) (lf 31339638579237)) (node (lf 14966972619) (lf 954857684774584364) (lf 14966972619) (lf 14966972619)) (node (lf 134706483601589) (lf 14094180434) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1728659) (lf 1134996726496591896) (lf 9224263832052555104278) (lf 1728659)) (node (lf 137451705696443) (lf 9297969744653746339864) (lf 137451705696443) (lf 137451705696443)) (node (lf 48934106587159) (lf 9298113875234985246772) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672658419772) (lf 7305550239107557474312) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537051025421) (lf 900814494413422636) (lf 111055640870948) (lf 33537051025421)) (node (lf 2105521) (lf 9297996768450533867548) (lf 2105521) (lf 2105521)) (node (lf 8523604047) (lf 954876376472256590) (lf 8523604047) (lf 8523604047)) (node (lf 3408153) (lf 639588114645499916) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3375437) (lf 747675606019424270) (lf 1122313)) (node (lf 11068532865973856010252) (lf 119860458971212) (lf 13154189380) (lf 11068532865973856010252)) (node (lf 59928551710789) (lf 7600878305864728363048) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 1157559254720086038) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293049477) (lf 3383707) (lf 82470351618070) (lf 95118293049477)) (node (lf 34638307680279) (lf 6346391613663047041048) (lf 9224434994127162933316) (lf 34638307680279)) (node (lf 7583965257) (lf 981883686490636334) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511223) (lf 16778215457) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 954848893111255172) (lf 119859854934044) (lf 135247849357338) (lf 954848893111255172)) (node (lf 12685107357) (lf 981894680130682904) (lf 12685107357) (lf 12685107357)) (node (lf 5973385289) (lf 9298059833138968330294) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893577470014) (lf 9127018504) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 52228882915343) (lf 837765199141748782) (lf 945866977925742628) (lf 52228882915343)) (node (lf 125907840344261) (lf 6420223629252828135454) (lf 125907840344261) (lf 125907840344261)) (node (lf 663585) (lf 1135039062123446384) (lf 663585) (lf 663585)) (node (lf 3359007) (lf 8707538819708075819020) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92918464454789) (lf 3490133) (lf 747675606824828942) (lf 92918464454789)) (node (lf 105015105872015) (lf 14631067734) (lf 135253487173706) (lf 105015105872015)) (node (lf 130306960629963) (lf 981897979739357224) (lf 130306960629963) (lf 130306960629963)) (node (lf 9298240007367613317292) (lf 141303753916442) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81605370651179753903570950) (lf 878304191582781456) (lf 7748380190965030502422) (lf 81605370651179753903570950)) (node (lf 1107989974287310998) (lf 6420223625954293252120) (lf 1098989367538286666) (lf 1107989974287310998)) (node (lf 22683484243) (lf 9298113871936450363438) (lf 22683484243) (lf 22683484243)) (node (lf 113643749955258445145505848) (lf 1126007669787672644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10256777044239291965446) (lf 119857707466782) (lf 16509747226) (lf 10256777044239291965446)) (node (lf 8523341879) (lf 954846692342661144) (lf 8523341879) (lf 8523341879)) (node (lf 122610245066955) (lf 1135007170112225334) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 7748380183268449107976) (lf 3227907) (lf 3227907))) (node (node (lf 270365) (lf 98966985949236) (lf 111061815083046) (lf 270365)) (node (lf 113263121064130) (lf 6715425577628246376478) (lf 113263121064130) (lf 113263121064130)) (node (lf 9445732885817342951584) (lf 74769206878216) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522861) (lf 7305658327697637818380) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 1062926485121548300) (lf 1335435)) (node (lf 95668787273890) (lf 100066497904694) (lf 7748524314949199642662) (lf 95668787273890)) (node (lf 972891882211819716) (lf 981894680533336094) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 974887) (lf 1098966829160628236) (lf 974887) (lf 974887))) (node (node (lf 13624254603) (lf 3457393) (lf 1062927584633176078) (lf 13624254603)) (node (lf 11879686313) (lf 6641512492847125954576) (lf 107759119401010) (lf 11879686313)) (node (lf 52232104534031) (lf 819749698637578284) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846315731) (lf 13153894433) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361898505) (lf 819744752580083736) (lf 1062931982679687190) (lf 44531361898505)) (node (lf 16711622837) (lf 7822203197156533583896) (lf 16711622837) (lf 16711622837)) (node (lf 121510330785989) (lf 9298059832039456702516) (lf 121510330785989) (lf 121510330785989)) (node (lf 138004481663163) (lf 5239505895649074839560) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 12416393353) (lf 92369916182568) (lf 409636) (lf 12416393353)) (node (lf 1564857) (lf 981879287236100124) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 119860190232648) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 7453367386077380771848) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 9002920912068589207564) (lf 13221601413)) (node (lf 101166882300070) (lf 927851487487967304) (lf 9224480013630762303526) (lf 101166882300070)) (node (lf 120410282221707) (lf 7527046293573482151976) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925323) (lf 1157559254183215118) (lf 1925323) (lf 1925323))) (node (node (lf 81000834017446539126980612) (lf 3244411) (lf 9002920913168100835342) (lf 81000834017446539126980612)) (node (lf 64325255864357) (lf 7822320286348798918672) (lf 1108019656671526962) (lf 64325255864357)) (node (lf 122609439662223) (lf 119858310856748) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905641205973) (lf 1319016) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295441555) (lf 774708756574732316) (lf 945838392099880982) (lf 14295441555)) (node (lf 4094124085) (lf 7822239225953552613400) (lf 4094124085) (lf 4094124085)) (node (lf 47834326425623) (lf 98964502921268) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245805) (lf 675614713312362504) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164998020239958042) (lf 927836092177694764) (lf 135247849472036) (lf 10478164998020239958042)) (node (lf 1630403) (lf 981897978934050844) (lf 1630403) (lf 1630403)) (node (lf 14967070879) (lf 1135020364251758670) (lf 14967070879) (lf 14967070879)) (node (lf 3522841) (lf 7231763265011608305676) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541129293829) (lf 3490125) (lf 909805195020681230) (lf 22541129293829)) (node (lf 103365905588364) (lf 112163273293900) (lf 137452107808836) (lf 103365905588364)) (node (lf 59928820162629) (lf 981886984622915624) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 17247272986) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7526974222789667537028) (lf 3506559) (lf 882787994900398102) (lf 7526974222789667537028)) (node (lf 65425170161687) (lf 6862900447727854010392) (lf 9002920943954426413126) (lf 65425170161687)) (node (lf 14027448521) (lf 981886985025568814) (lf 14027448521) (lf 14027448521)) (node (lf 69826975031351) (lf 17247830066) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 954862087519273092) (lf 774708756708950046) (lf 891803990382395418) (lf 954862087519273092)) (node (lf 16980091061) (lf 7822338305145354944536) (lf 16980091061) (lf 16980091061)) (node (lf 5973286937) (lf 7822347328837284118582) (lf 5973286937) (lf 5973286937)) (node (lf 2105473) (lf 9127100424) (lf 2105473) (lf 2105473))) (node (node (lf 52231030431767) (lf 119858445705262) (lf 115455700910116) (lf 52231030431767)) (node (lf 8412634141899923931268) (lf 7379454321087469649950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827025) (lf 138553095864444) (lf 1827025) (lf 1827025)) (node (lf 3522847) (lf 882782497342177292) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187435657) (lf 3473751) (lf 9076545759876487626766) (lf 110511187435657)) (node (lf 855780697969049742) (lf 138551552344150) (lf 134154512400466) (lf 855780697969049742)) (node (lf 130306155323533) (lf 1135026964140097576) (lf 130306155323533) (lf 130306155323533)) (node (lf 16108044462) (lf 2105380) (lf 16108044462) (lf 16108044462))) (node (node (lf 96216999387275) (lf 918841536031588368) (lf 9076545764274534137878) (lf 96216999387275)) (node (lf 3825655861) (lf 7379454317788934766616) (lf 1062964968028962898) (lf 3825655861)) (node (lf 1089990970819895490) (lf 6863008549512073887796) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 136905775325369) (lf 1157562556476244038) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 100615985488019) (lf 89620801896478) (lf 107759119400986) (lf 100615985488019)) (node (lf 12819325111) (lf 83571340132376) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 981897980947316794) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 9224119709167897591816) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 1116991674574110772) (lf 134151559610406) (lf 1319069)) (node (lf 44535120453701) (lf 810734800117071902) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876131) (lf 9127075848) (lf 1876131) (lf 1876131)) (node (lf 3522863) (lf 9076545758776975998988) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 873787397950750852) (lf 3473729) (lf 7453367388276404027404) (lf 873787397950750852)) (node (lf 26940786663461) (lf 918836589504331834) (lf 9076689888258703278118) (lf 26940786663461)) (node (lf 972891882211819656) (lf 954849988193189918) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7584161833) (lf 1157516373229092878) (lf 7584161833) (lf 7584161833))) (node (node (lf 42332338626571) (lf 3178869) (lf 7748515294555805351950) (lf 42332338626571)) (node (lf 16174686377) (lf 981870490337640464) (lf 945864778902454322) (lf 16174686377)) (node (lf 14027448523) (lf 837764097147093036) (lf 14027448523) (lf 14027448523)) (node (lf 66528305913909) (lf 13288874054) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849055752) (lf 918823944382414872) (lf 7453367393773962166294) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 9297942723055982067736) (lf 1531963) (lf 1531963)) (node (lf 16443416787) (lf 981896881033019444) (lf 16443416787) (lf 16443416787)) (node (lf 1135045110511911098) (lf 7231754255613330292744) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 32437539397643) (lf 1116985077504344104) (lf 14093533220) (lf 32437539397643)) (node (lf 1548473) (lf 981880386747744284) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 981901280690208844) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 909801898499457032) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3490121) (lf 9003074034455920082956) (lf 2617319431)) (node (lf 101166882300040) (lf 119860190535752) (lf 14093533234) (lf 101166882300040)) (node (lf 8634058124478226456770) (lf 7822203205952626606120) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930605) (lf 10805755926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112709673787531) (lf 3375485) (lf 9076743918260092289038) (lf 112709673787531)) (node (lf 11363716799950966136882) (lf 954842291611795472) (lf 9076707919149887209540) (lf 11363716799950966136882)) (node (lf 1712209) (lf 1080958477025542188) (lf 1712209) (lf 1712209)) (node (lf 9298276040563618513076) (lf 17248911468) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147990681) (lf 878304192388087836) (lf 1107967979624923158) (lf 12147990681)) (node (lf 4094074925) (lf 9297978751853001097240) (lf 4094074925) (lf 4094074925)) (node (lf 103367511432038939215151174) (lf 1080962875072053300) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139105067180221) (lf 7231799291609604079624) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14832345229) (lf 119858311487532) (lf 945863679390810148) (lf 14832345229)) (node (lf 46734412161093) (lf 1080983767806246940) (lf 46734412161093) (lf 46734412161093)) (node (lf 778273) (lf 1135026967092887636) (lf 778273) (lf 778273)) (node (lf 3293467) (lf 639588119879991308) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40134926016521) (lf 3162451) (lf 78068681310222) (lf 40134926016521)) (node (lf 129754989961356) (lf 1117005968225271886) (lf 129755660517446) (lf 129754989961356)) (node (lf 100344827939109294114947084) (lf 900812290222784552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 10804936730) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7527046286980976582788) (lf 734172510832263184) (lf 82470351699990) (lf 7527046286980976582788)) (node (lf 135802102669479) (lf 7822131139562495524888) (lf 9076743949046417866822) (lf 135802102669479)) (node (lf 16174948557) (lf 7822320302841473335342) (lf 16174948557) (lf 16174948557)) (node (lf 136356019716278) (lf 141303753916466) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 47830836387863) (lf 819744752982736926) (lf 409626) (lf 47830836387863)) (node (lf 9298010295745849426076) (lf 7822347312344609701912) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564368537) (lf 954863185017077814) (lf 14564368537) (lf 14564368537)) (node (lf 1056881) (lf 945830694041714696) (lf 1056881) (lf 1056881))) (node (node (lf 122608365592719) (lf 819754099167117364) (lf 135247849914404) (lf 122608365592719)) (node (lf 47834058006599) (lf 9150341752166807830558) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810641) (lf 88520082333708) (lf 1810641) (lf 1810641)) (node (lf 3260709) (lf 882782497342259212) (lf 3260709) (lf 3260709)))) (node (node (node (lf 900803498022609028) (lf 3440993) (lf 108861181181966) (lf 900803498022609028)) (node (lf 3288719377) (lf 138553096167548) (lf 16375513192) (lf 3288719377)) (node (lf 130306960629901) (lf 6641611587432091074604) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577380161132188794928) (lf 17247830052) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113811198713999) (lf 119857707352080) (lf 108861718052886) (lf 113811198713999)) (node (lf 3825639465) (lf 756688306053644312) (lf 9076861049233799479378) (lf 3825639465)) (node (lf 1089990970752647314) (lf 9297978767246163886132) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9445854497302812229816) (lf 1157554860163170378) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100066162573463) (lf 878300894658461736) (lf 115455700910106) (lf 100066162573463)) (node (lf 12819292319) (lf 1134990677437808664) (lf 12819292319) (lf 12819292319)) (node (lf 1126020867820241098) (lf 1080983769819512890) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3449251) (lf 111059801817096) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 837769597188259894) (lf 891803990382493734) (lf 29140078370853)) (node (lf 57729796874309) (lf 7822239229252087496734) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 909815644542287880) (lf 1990851) (lf 1990851)) (node (lf 3227955) (lf 111060070252556) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90119) (lf 3391797) (lf 135249326424076) (lf 90119)) (node (lf 1368103) (lf 927848737836482614) (lf 1107976775717503014) (lf 1368103)) (node (lf 114912455614661) (lf 819742002056183838) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 88520081571852) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3178861) (lf 134149948997646) (lf 1006739467)) (node (lf 7583703081) (lf 131952335110256) (lf 137454792163436) (lf 7583703081)) (node (lf 8707854107422429315212) (lf 7527082324569524437036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16174948529) (lf 1157533967026012198) (lf 16174948529) (lf 16174948529))) (node (node (lf 927828394321764490) (lf 878288798956634136) (lf 134150485868566) (lf 927828394321764490)) (node (lf 8120639513) (lf 7379472332187444281368) (lf 1108019656671527016) (lf 8120639513)) (node (lf 64327135158341) (lf 837768492509249588) (lf 64327135158341) (lf 64327135158341)) (node (lf 207816154382459) (lf 141303619682408) (lf 207816154382459) (lf 207816154382459))) (node (node (lf 10330573028833030774806) (lf 900812295390167080) (lf 91262820859940) (lf 10330573028833030774806)) (node (lf 499769) (lf 981871590654591004) (lf 499769) (lf 499769)) (node (lf 6241820701) (lf 1135009369135480890) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 135249057988616) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 7453376395475658784780) (lf 2483134469)) (node (lf 57727112224777) (lf 119859855179834) (lf 8707809049979369701414) (lf 57727112224777)) (node (lf 1486230763086635018) (lf 1134993975838162974) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 66528037642281) (lf 891801246435426318) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42333143965709) (lf 3424633) (lf 891790798524825614) (lf 42333143965709)) (node (lf 168229171789875) (lf 981877087407505424) (lf 1107996566926999602) (lf 168229171789875)) (node (lf 122609439695047) (lf 981896880496148524) (lf 122609439695047) (lf 122609439695047)) (node (lf 1675407238955171892) (lf 13557047370) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7674638256168252850312) (lf 119857707417624) (lf 891795196571336726) (lf 7674638256168252850312)) (node (lf 12752224443) (lf 7822230218754297856024) (lf 12752224443) (lf 12752224443)) (node (lf 16443482325) (lf 927840487741177908) (lf 16443482325) (lf 16443482325)) (node (lf 68727732084829) (lf 639585916293333000) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1270046982634954762) (lf 810742501865848876) (lf 16778215460) (lf 1270046982634954762)) (node (lf 1515681) (lf 981884784794320924) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 1080976069211586636) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 1125974681821446152) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617434119) (lf 3260747) (lf 7305586271203111387150) (lf 2617434119)) (node (lf 59926403915789) (lf 1135017070347386952) (lf 108864805060676) (lf 59926403915789)) (node (lf 1679437) (lf 981883686087983144) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 1157532866440626198) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95118293082253) (lf 3506557) (lf 1125977980356329486) (lf 95118293082253)) (node (lf 1499191) (lf 7379400274593406222360) (lf 1098986069003403332) (lf 1499191)) (node (lf 5436448841) (lf 7527082325669036064814) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 16509747233) (lf 2023543) (lf 2023543))) (node (node (lf 14295670941) (lf 954852741669879836) (lf 115454224138266) (lf 14295670941)) (node (lf 8389107741) (lf 837753102030815256) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 900819986804178998) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513899808129212) (lf 9076473698983914684424) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 34636696870935) (lf 107213927465004) (lf 945864778902454308) (lf 34636696870935)) (node (lf 1459212463588810756) (lf 1116978477951549468) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 729169) (lf 131949851967574) (lf 729169) (lf 729169)) (node (lf 3473693) (lf 675616913275142156) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760605869319544422404) (lf 3342675) (lf 78072305188878) (lf 79791760605869319544422404)) (node (lf 1360121175480778766) (lf 119860996104276) (lf 13556842570) (lf 1360121175480778766)) (node (lf 121509793849541) (lf 7600977385056530694184) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855504637150434525356) (lf 17247830042) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43432789794823) (lf 810737552788455440) (lf 7231871356900223533078) (lf 43432789794823)) (node (lf 135801968320663) (lf 9297870665461944008728) (lf 9076897071433748742214) (lf 135801968320663)) (node (lf 1728595) (lf 9298077843139431333934) (lf 1728595) (lf 1728595)) (node (lf 66528440393833) (lf 1157554859760517188) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47832446984199) (lf 918823944785068062) (lf 851994) (lf 47832446984199)) (node (lf 8523341883) (lf 954846689658306584) (lf 8523341883) (lf 8523341883)) (node (lf 121510733439179) (lf 119858982273078) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 7231871349203642138632) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843072142) (lf 927840490224205876) (lf 11140481062) (lf 8191210140627843072142)) (node (lf 47834057990151) (lf 7822203200455068467230) (lf 47834057990151) (lf 47834057990151)) (node (lf 1777825) (lf 1157502079175065608) (lf 1777825) (lf 1777825)) (node (lf 3440941) (lf 91268860657676) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 909804095509250060) (lf 1335429)) (node (lf 3691372583) (lf 119859855147062) (lf 882796793409601574) (lf 3691372583)) (node (lf 119310502125705) (lf 7600959365160463040542) (lf 119310502125705) (lf 119310502125705)) (node (lf 860231) (lf 88520082128908) (lf 860231) (lf 860231))) (node (node (lf 5033287691) (lf 3285391) (lf 909805195020877838) (lf 5033287691)) (node (lf 11879702697) (lf 138551552360572) (lf 891820483057057842) (lf 11879702697)) (node (lf 44535523139599) (lf 9297969755648862617644) (lf 44535523139599) (lf 44535523139599)) (node (lf 16443662547) (lf 409633) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 783715955561054232) (lf 909809593067388950) (lf 9346855575561)) (node (lf 16711622839) (lf 7379481339386699038744) (lf 16711622839) (lf 16711622839)) (node (lf 12544308438262711230532) (lf 7822320306140008218676) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139105067229371) (lf 1157560360003092588) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 14563877015) (lf 927833893154439208) (lf 1098969576328445988) (lf 14563877015)) (node (lf 401441) (lf 756690507761254428) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 954873080621727816) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 74773770420232) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122437) (lf 3342661) (lf 7748542315054057996300) (lf 1122437)) (node (lf 97318121824393) (lf 918844286085726280) (lf 1107976775717945382) (lf 97318121824393)) (node (lf 129206509478091) (lf 119857371660318) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846266603) (lf 141296774479886) (lf 16846266603) (lf 16846266603))) (node (node (lf 42334217805837) (lf 3539321) (lf 7748542316153569624078) (lf 42334217805837)) (node (lf 64325255864371) (lf 810727106220032016) (lf 134148204068914) (lf 64325255864371)) (node (lf 122609439694991) (lf 981901278542725164) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104933028069) (lf 14093918290) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 89620399243288) (lf 909809595080851478) (lf 14161207443)) (node (lf 16778756283) (lf 810731504266543128) (lf 16778756283) (lf 16778756283)) (node (lf 52232641470535) (lf 954862085505450036) (lf 52232641470535) (lf 52232641470535)) (node (lf 114852675792889672658288700) (lf 7748272096877392019464) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069837) (lf 900827139401121836) (lf 115454224252964) (lf 51129237069837)) (node (lf 2105505) (lf 981894680399118364) (lf 2105505) (lf 2105505)) (node (lf 6375989279) (lf 954876379156611150) (lf 6375989279) (lf 6375989279)) (node (lf 3424537) (lf 639588115316588556) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271623) (lf 3391821) (lf 9529671694) (lf 13745036271623)) (node (lf 90673421238059478307602444) (lf 119860459233356) (lf 129755526299716) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 981884785599627304) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 1107967980363235350) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835717) (lf 3408255) (lf 747680004066017302) (lf 112711552835717)) (node (lf 30239992635415) (lf 6420178589958019465240) (lf 9076897070334237114436) (lf 30239992635415)) (node (lf 5436416017) (lf 9297969756748374245422) (lf 5436416017) (lf 5436416017)) (node (lf 66528440148023) (lf 16778535034) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 954862087519273106) (lf 1134996726765027356) (lf 137447141048346) (lf 954862087519273106)) (node (lf 16980091067) (lf 9150485864056349065240) (lf 16980091067) (lf 16980091067)) (node (lf 8120901717) (lf 900819989488533558) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634616894) (lf 74770146344968) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52231030431771) (lf 900815593925050414) (lf 111057654333476) (lf 52231030431771)) (node (lf 117111478853765) (lf 6641584558137745408030) (lf 117111478853765) (lf 117111478853765)) (node (lf 106390194915959185433296928) (lf 131956026097776) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408159) (lf 76968230076428) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110510650499205) (lf 3539285) (lf 7231871352502177021966) (lf 110510650499205)) (node (lf 12819226791) (lf 131952334995542) (lf 137452510462026) (lf 12819226791)) (node (lf 121509793849485) (lf 9150512894450206359592) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175161551) (lf 91262015537185) (lf 16175161551) (lf 16175161551))) (node (node (lf 81605370723245044590043142) (lf 900809545336029200) (lf 747680008495218710) (lf 81605370723245044590043142)) (node (lf 1107986675685179542) (lf 6641584554839210524696) (lf 1107996566927245386) (lf 1107986675685179542)) (node (lf 22683500627) (lf 1135002771931185198) (lf 22683500627) (lf 22683500627)) (node (lf 113643749955257345633878072) (lf 909835987185123398) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87421443301523) (lf 119859854950430) (lf 16778215450) (lf 87421443301523)) (node (lf 4228243487) (lf 119856968679448) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 900822185827434554) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260675) (lf 747672311913824264) (lf 3260675) (lf 3260675))) (node (node (lf 270361) (lf 119858848358452) (lf 115459861659686) (lf 270361)) (node (lf 13423403202) (lf 7379508364282998194206) (lf 13423403202) (lf 13423403202)) (node (lf 1925349) (lf 88519813136392) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 7748380185467472363532) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3375425) (lf 1098955282677383180) (lf 1597579)) (node (lf 100066833784994) (lf 107214598553654) (lf 891803992664358950) (lf 100066833784994)) (node (lf 7969930299079227113608) (lf 9150485867354883948574) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 581671) (lf 1157559254048997388) (lf 581671) (lf 581671))) (node (node (lf 13624270987) (lf 3482023) (lf 1098956382189010958) (lf 13624270987)) (node (lf 11879686289) (lf 7822104113566684741648) (lf 1062957271447273522) (lf 11879686289)) (node (lf 12322848423588720623686) (lf 7527109346167288709164) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 2007157) (lf 13154656324) (lf 2007157) (lf 2007157))) (node (node (lf 82209907356971112272592904) (lf 837759151089598488) (lf 1098960780235522070) (lf 82209907356971112272592904)) (node (lf 12416524441) (lf 783709903817916440) (lf 12416524441) (lf 12416524441)) (node (lf 14832804051) (lf 900818889976905780) (lf 14832804051) (lf 14832804051)) (node (lf 1135045111048913114) (lf 630578717038575624) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 14563877001) (lf 119858043052072) (lf 13153894436) (lf 14563877001)) (node (lf 1564849) (lf 9297933718055750565916) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 1080973870188331080) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 7748515291257270468616) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1613957) (lf 3408201) (lf 8707809035685718540300) (lf 1613957)) (node (lf 96768366002312) (lf 954873085252239432) (lf 13153894450) (lf 96768366002312)) (node (lf 129206375243915) (lf 981879288041406504) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846250187) (lf 1157560353694859278) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000834017453136196747268) (lf 3277179) (lf 9076707889463073259534) (lf 81000834017453136196747268)) (node (lf 64325524299813) (lf 981896878617100304) (lf 891820485338775620) (lf 64325524299813)) (node (lf 13893165199) (lf 1135001672419557420) (lf 13893165199) (lf 13893165199)) (node (lf 136905641074869) (lf 1056872) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12147990675) (lf 783715955829489692) (lf 9076743922658138800150) (lf 12147990675)) (node (lf 4094124077) (lf 819738700836945944) (lf 4094124077) (lf 4094124077)) (node (lf 65426781003799) (lf 1117012566435889204) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067245789) (lf 6124994647185017716744) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 954857689941966892) (lf 137447141163044) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 954848888681562140) (lf 1663171) (lf 1663171)) (node (lf 14966972575) (lf 119860995211348) (lf 14966972575) (lf 14966972575)) (node (lf 3195163) (lf 7305550241306580729868) (lf 3195163) (lf 3195163)))) (node (node (node (lf 40133315338245) (lf 3539277) (lf 1098956382188814350) (lf 40133315338245)) (node (lf 129754989985965) (lf 113260637110350) (lf 111063962566726) (lf 129754989985965)) (node (lf 44535388872717) (lf 7527172394363048755240) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 270362) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 891795194289356822) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 7379409281792660979736) (lf 9076707920249398837318) (lf 65424633159703)) (node (lf 16174948559) (lf 9297996778346138517550) (lf 16174948559) (lf 16174948559)) (node (lf 7986667575) (lf 141303082745906) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 783715955963707422) (lf 91266444738586) (lf 1237015)) (node (lf 12684992669) (lf 981896879153971224) (lf 12684992669) (lf 12684992669)) (node (lf 8120901657) (lf 9298086854736732602422) (lf 8120901657) (lf 8120901657)) (node (lf 1056895) (lf 74770146426888) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550798350) (lf 119859855081518) (lf 1108000964973576228) (lf 86441664369572614550798350)) (node (lf 8412670170696942895236) (lf 7527028273677414498334) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105567) (lf 1117024657439916144) (lf 2105567) (lf 2105567)) (node (lf 3178789) (lf 945832893064888332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110512261177481) (lf 3318163) (lf 9224119712466432475150) (lf 110512261177481)) (node (lf 1450033) (lf 10939777110) (lf 135254024044626) (lf 1450033)) (node (lf 130306960629957) (lf 119858042748968) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957100495022) (lf 3355738145) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 113809185431691) (lf 927831143100301328) (lf 9224119716864478986262) (lf 113809185431691)) (node (lf 3825655849) (lf 7527028270378879615000) (lf 1098993765584797778) (lf 3825655849)) (node (lf 981901281160872082) (lf 7379517383576880857140) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905641107641) (lf 945866983227408458) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 819742003801809042) (lf 774711505823563816) (lf 1062957271447273498) (lf 819742003801809042)) (node (lf 12819325103) (lf 1135026963066355736) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867210) (lf 954865381355978810) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326211) (lf 9127215112) (lf 3326211) (lf 3326211))) (node (node (lf 1319065) (lf 1135006073083625524) (lf 135251071254566) (lf 1319065)) (node (lf 57729259987013) (lf 981883685416894494) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 10805641224) (lf 1990891) (lf 1990891)) (node (lf 3326257) (lf 9395650572) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1089541) (lf 3506497) (lf 8707745985290935238668) (lf 1089541)) (node (lf 31338833174565) (lf 927843788759089210) (lf 7748542329347709157414) (lf 31338833174565)) (node (lf 972891882211803272) (lf 981901277603201054) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8121032777) (lf 9529729038) (lf 8121032777) (lf 8121032777))) (node (node (lf 24740957888523) (lf 3277173) (lf 882783599270068238) (lf 24740957888523)) (node (lf 16174686353) (lf 702640715162943504) (lf 108858631045170) (lf 16174686353)) (node (lf 114912858300559) (lf 7822320301741961707564) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329169461) (lf 13288611910) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724190736521) (lf 927831143637172248) (lf 7748515298953851863062) (lf 79724190736521)) (node (lf 33539064487963) (lf 6715425574329711493144) (lf 33539064487963) (lf 33539064487963)) (node (lf 134704738771141) (lf 9298077846437966217268) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298289549712696230074) (lf 7748263089678137262088) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 32437673615371) (lf 1134999476013858856) (lf 852004) (lf 32437673615371)) (node (lf 1548465) (lf 9297942725255005323292) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 954875279644983372) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 945830695518486536) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764803079) (lf 3539273) (lf 9224434963340837355532) (lf 4764803079)) (node (lf 1417261) (lf 1080973872671359048) (lf 852018) (lf 1417261)) (node (lf 8043708269824413548682) (lf 981880387553050664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722466349) (lf 10067386390) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049483) (lf 3391869) (lf 9224317870850037137422) (lf 95118293049483)) (node (lf 11363716799950966136868) (lf 1080943083862753296) (lf 9224281871739832057924) (lf 11363716799950966136868)) (node (lf 5436465229) (lf 1116987274044571692) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618382004) (lf 16375513121) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14295474329) (lf 900809546141335580) (lf 9076861016248450646038) (lf 14295474329)) (node (lf 4094074909) (lf 819738703521300504) (lf 4094074909) (lf 4094074909)) (node (lf 103367511432038939215151126) (lf 1135006070600597556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664527069) (lf 7305586267904576503816) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832607389) (lf 119859855065132) (lf 107759119400996) (lf 14832607389)) (node (lf 42336097181701) (lf 1117012564825276444) (lf 42336097181701) (lf 42336097181701)) (node (lf 761945) (lf 119860995539028) (lf 761945) (lf 761945)) (node (lf 3326235) (lf 8707502790911056789516) (lf 3326235) (lf 3326235)))) (node (node (node (lf 40134926082057) (lf 3195219) (lf 882783596853886990) (lf 40134926082057)) (node (lf 1062952877965025420) (lf 1135020366734786638) (lf 134153707094086) (lf 1062952877965025420)) (node (lf 100344827939109294114897932) (lf 981894681204424744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 108862456250394) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 734173610343907344) (lf 1098960780235407382) (lf 1171471)) (node (lf 135802102669463) (lf 711652309779857432) (lf 9224317901636362715206) (lf 135802102669463)) (node (lf 14027432081) (lf 900815588757667886) (lf 14027432081) (lf 14027432081)) (node (lf 136356019716278) (lf 891820483057057825) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 47832447000599) (lf 837759151492251678) (lf 13153894426) (lf 47832447000599)) (node (lf 1564735) (lf 927825091894034456) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 119858981945398) (lf 16711885001) (lf 16711885001)) (node (lf 2105597) (lf 74773770305544) (lf 2105597) (lf 2105597))) (node (node (lf 855771900802154638) (lf 900818892459933748) (lf 137447141605412) (lf 855771900802154638)) (node (lf 5302198343) (lf 7379472335485979164702) (lf 5302198343) (lf 5302198343)) (node (lf 2105565) (lf 10805583898) (lf 2105565) (lf 2105565)) (node (lf 3309861) (lf 891789696731217932) (lf 3309861) (lf 3309861)))) (node (node (node (lf 900812294115631236) (lf 3473761) (lf 111060204470286) (lf 900812294115631236)) (node (lf 3288703017) (lf 138553096429692) (lf 16509747304) (lf 3288703017)) (node (lf 8707854109071898132676) (lf 7527055302971760164908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577380161131920359472) (lf 135247849357345) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 113810124955787) (lf 1135014318145765392) (lf 111060741341206) (lf 113810124955787)) (node (lf 3825639449) (lf 981877087944376344) (lf 9076897078030818508882) (lf 3825639449)) (node (lf 1744981) (lf 819754096684089396) (lf 1744981) (lf 1744981)) (node (lf 1153058410315055288) (lf 1157559258209747018) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 100066162565266) (lf 819747502097350696) (lf 129749620686874) (lf 100066162565266)) (node (lf 12819226783) (lf 6198817663272125448220) (lf 12819226783) (lf 12819226783)) (node (lf 1126021967331868874) (lf 1117012566838542394) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3482023) (lf 115457848393736) (lf 3482023) (lf 3482023))) (node (node (lf 1315079681447624741) (lf 900819991971561526) (lf 945847186716246054) (lf 1315079681447624741)) (node (lf 57729259970569) (lf 819741999371829278) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 74773770280968) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 115458116829196) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 141837671120900) (lf 3424565) (lf 137448349712396) (lf 141837671120900)) (node (lf 30239724216359) (lf 954863187500105782) (lf 7305793449980110340134) (lf 30239724216359)) (node (lf 119310502125765) (lf 7379535385880762466334) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 9395511308) (lf 16443547845) (lf 16443547845))) (node (node (lf 1812045835) (lf 3244397) (lf 135249460641806) (lf 1812045835)) (node (lf 7583703057) (lf 131954482593904) (lf 135256305746036) (lf 7583703057)) (node (lf 8707854109071898083468) (lf 7822230229749414133804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1153054011597390000) (lf 909818394999078950) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 927837190414786698) (lf 756694357796782104) (lf 135249997512726) (lf 927837190414786698)) (node (lf 12416639157) (lf 7527046284777389129752) (lf 1126035154961088616) (lf 12416639157)) (node (lf 102762974726248130400632900) (lf 981886985428222004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 207816020156474) (lf 141303753916520) (lf 207816020156474) (lf 207816020156474))) (node (node (lf 84628054252200188107210760) (lf 900827139132686376) (lf 882796790993436708) (lf 84628054252200188107210760)) (node (lf 499761) (lf 6420223628153316507676) (lf 499761) (lf 499761)) (node (lf 8389369933) (lf 918844283602698312) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 137448081276936) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 7748524300655548481548) (lf 4630618117)) (node (lf 89464347826474012186542088) (lf 1116994973108994106) (lf 9076743931454231822374) (lf 89464347826474012186542088)) (node (lf 181424519471114) (lf 1080983767940464670) (lf 181424519471114) (lf 181424519471114)) (node (lf 62129453998121) (lf 909815644944941070) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42334217707533) (lf 3449251) (lf 8707754993589701623822) (lf 42334217707533)) (node (lf 168229171806259) (lf 774698309201002512) (lf 115455700910130) (lf 168229171806259)) (node (lf 13893198023) (lf 918828890439909420) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028083) (lf 17248632906) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7674638256168252833928) (lf 1080953530968047640) (lf 9002902903167637831702) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 810731501582188568) (lf 137451705696443) (lf 137451705696443)) (node (lf 16443416773) (lf 954862082821095476) (lf 16443416773) (lf 16443416773)) (node (lf 68727732019293) (lf 78074452492296) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1270046982769172490) (lf 819749701120606252) (lf 107756703334436) (lf 1270046982769172490)) (node (lf 2105529) (lf 819740902544556060) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 1117004866230616140) (lf 8523604055) (lf 8523604055)) (node (lf 3277079) (lf 9224479997138087886856) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764917767) (lf 3293515) (lf 675618016410648590) (lf 4764917767)) (node (lf 11068316686594672459788) (lf 109962102554696) (lf 111063828348996) (lf 11068316686594672459788)) (node (lf 44535388921925) (lf 6863008542915004121128) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873101) (lf 141297311350806) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112710479126669) (lf 3539325) (lf 82465788215318) (lf 112710479126669)) (node (lf 31339772796951) (lf 981870490874511384) (lf 1107993268392362052) (lf 31339772796951)) (node (lf 7583965261) (lf 7822230230848925761582) (lf 7583965261) (lf 7583965261)) (node (lf 8523817079) (lf 16510099574) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295670917) (lf 89620667351068) (lf 6979616794) (lf 14295670917)) (node (lf 12685107381) (lf 7822320290746845429784) (lf 12685107381) (lf 12685107381)) (node (lf 8120901719) (lf 981894682143948854) (lf 8120901719) (lf 8120901719)) (node (lf 9445872510601273245884) (lf 9224047651573859532808) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52228882915351) (lf 810743601377476654) (lf 108858631045156) (lf 52228882915351)) (node (lf 1459212463857246212) (lf 1134992876461064220) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1056857) (lf 138546921832534) (lf 1056857) (lf 1056857)) (node (lf 3490077) (lf 7231799293808627335180) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760605869320014209030) (lf 3391829) (lf 1107963581577854990) (lf 79791760605869320014209030)) (node (lf 97318524477583) (lf 1135023665269669972) (lf 129755928952906) (lf 97318524477583)) (node (lf 130305886871749) (lf 981896880227713064) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 141303082745882) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43433863667727) (lf 819744752043212816) (lf 7305658333195195957270) (lf 43433863667727)) (node (lf 855785096552431766) (lf 711652312464211992) (lf 945866979402203210) (lf 855785096552431766)) (node (lf 185823237144659) (lf 954858784286212142) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528305946681) (lf 1157559257807093828) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10256632915856673923078) (lf 927831144039825438) (lf 15838576666) (lf 10256632915856673923078)) (node (lf 4228309039) (lf 981901277200547864) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139091) (lf 1080963974583681078) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195139) (lf 7305658325498614562824) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 954862087988478004) (lf 107763280150566) (lf 1318945)) (node (lf 12027664488512367419398) (lf 981880386881962014) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2105553) (lf 725157614459142152) (lf 2105553) (lf 2105553)) (node (lf 3457325) (lf 747674507313201164) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 945832893065084940) (lf 1597573)) (node (lf 3691307015) (lf 1080963977066709046) (lf 9076680881059448520742) (lf 3691307015)) (node (lf 114912455598217) (lf 7822320294045380313118) (lf 114912455598217) (lf 114912455598217)) (node (lf 860199) (lf 141296640262156) (lf 860199) (lf 860199))) (node (node (lf 5033385995) (lf 3408241) (lf 945833992576712718) (lf 5033385995)) (node (lf 11879702673) (lf 5756068777307456864272) (lf 909834881834975282) (lf 11879702673)) (node (lf 52232104534087) (lf 810742499382820908) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846348531) (lf 1318962) (lf 16846348531) (lf 16846348531))) (node (node (lf 44531361898509) (lf 878297595049787416) (lf 945838390623223830) (lf 44531361898509)) (node (lf 12416622761) (lf 7527055291976643887128) (lf 12416622761) (lf 12416622761)) (node (lf 119311307530437) (lf 900818887292551220) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067032763) (lf 1108019656671526945) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 119307280507017) (lf 954855490918711336) (lf 1107976775717404708) (lf 119307280507017)) (node (lf 96718788214909369626001440) (lf 6862963500321660567580) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 1117002666804428872) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 1107960283043086344) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 909804097522712588) (lf 13221568645)) (node (lf 101716168335497) (lf 918844288233209928) (lf 1125991174495862822) (lf 101716168335497)) (node (lf 113813212455051) (lf 1080950780444147742) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726091) (lf 1062938032275816462) (lf 15906726091) (lf 15906726091))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 909805197034340366) (lf 80999653353768227677749252)) (node (lf 33538661834789) (lf 819734305474789392) (lf 135247849914418) (lf 33538661834789)) (node (lf 13893197967) (lf 9298113870836938735660) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028053) (lf 17248698450) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537345171) (lf 734173611149213724) (lf 9002920917566147346454) (lf 10537345171)) (node (lf 16778772667) (lf 7379517368183718068248) (lf 16778772667) (lf 16778772667)) (node (lf 52232641470487) (lf 119858847727668) (lf 52232641470487) (lf 52232641470487)) (node (lf 114852675792889672121417788) (lf 639585920856735752) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10478020867438799962124) (lf 918828892922937388) (lf 6979731492) (lf 10478020867438799962124)) (node (lf 9445588753034933305504) (lf 981896879422406684) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 1135020364117229646) (lf 8523603999) (lf 8523603999)) (node (lf 3473689) (lf 78074720927756) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134925950983) (lf 3440973) (lf 78068681228302) (lf 40134925950983)) (node (lf 130304007577741) (lf 1135019267223158860) (lf 134153572876356) (lf 130304007577741)) (node (lf 59929625469003) (lf 819747499614322728) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091621) (lf 1157560354231730198) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112711552966797) (lf 3441023) (lf 10066624534) (lf 112711552966797)) (node (lf 65424633258023) (lf 6641539518842936737816) (lf 7748542346939895201862) (lf 65424633258023)) (node (lf 7583965201) (lf 810743598894448686) (lf 7583965201) (lf 7583965201)) (node (lf 8523800663) (lf 16778272890) (lf 8523800663) (lf 8523800663))) (node (node (lf 954862087250788484) (lf 89620667678748) (lf 11140382746) (lf 954862087250788484)) (node (lf 12685058221) (lf 9298059816646293913624) (lf 12685058221) (lf 12685058221)) (node (lf 5973385241) (lf 9298077847537477845046) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893577273406) (lf 74773770223624) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 34636696838159) (lf 900827139535339566) (lf 1107996566926999588) (lf 34636696838159)) (node (lf 8412670172896167502018) (lf 6715371534432717832222) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827037) (lf 1135043460169957496) (lf 1827037) (lf 1827037)) (node (lf 3440927) (lf 9395453964) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110512261111941) (lf 3359063) (lf 7453232281387094294542) (lf 110512261111941)) (node (lf 11745419407) (lf 136350381572182) (lf 14093713490) (lf 11745419407)) (node (lf 130305886871693) (lf 981901278274289704) (lf 130305886871693) (lf 130305886871693)) (node (lf 16174932143) (lf 294945) (lf 16174932143) (lf 16174932143))) (node (node (lf 81605370723245044522893318) (lf 900827137522073616) (lf 8707610882799672016918) (lf 81605370723245044522893318)) (node (lf 1107989974220062870) (lf 6715371531134182948888) (lf 9076897073632771997770) (lf 1107989974220062870)) (node (lf 120410819158163) (lf 1135026964542750766) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775554777) (lf 141300532576326) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 100615582834835) (lf 1080953531370700830) (lf 108856349179930) (lf 100615582834835)) (node (lf 8523341871) (lf 1116976278525362200) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 981894682412384314) (lf 138003676356811) (lf 138003676356811)) (node (lf 3285391) (lf 9002758780282980319240) (lf 3285391) (lf 3285391))) (node (node (lf 270353) (lf 119859855130676) (lf 11140923430) (lf 270353)) (node (lf 13826056386) (lf 7527082316872943042590) (lf 13826056386) (lf 13826056386)) (node (lf 1990885) (lf 747672307484598280) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 747674510937079820) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1107962482066341900) (lf 1335443)) (node (lf 100067236438178) (lf 900822190994817082) (lf 8707755006783841157158) (lf 100067236438178)) (node (lf 936859236700815496) (lf 9298059819944828796958) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121098345) (lf 88520215789582) (lf 8121098345) (lf 8121098345))) (node (node (lf 111060205011083) (lf 3506545) (lf 1107963581577969678) (lf 111060205011083)) (node (lf 16174686381) (lf 981868291314352144) (lf 1107993268392067122) (lf 16174686381)) (node (lf 12322848423588720590862) (lf 981886984891351084) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727597867093) (lf 17248583748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072140) (lf 878304192119652376) (lf 1107967979624480790) (lf 82209907429036952849072140)) (node (lf 16711622825) (lf 981880386479308824) (lf 16711622825) (lf 16711622825)) (node (lf 134704470319301) (lf 7822338320538517733428) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135045111048913082) (lf 76974940848136) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 7969822190145161576584) (lf 119859855032360) (lf 13288128548) (lf 7969822190145161576584)) (node (lf 1564833) (lf 774704906270769180) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 1135017065716875336) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 882780300735184904) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 9076743917160580661260) (lf 1006706695)) (node (lf 101166412513416) (lf 109962102227016) (lf 13288128562) (lf 101166412513416)) (node (lf 129207314800843) (lf 6641611585233067819048) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 141297310793750) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 3309947) (lf 9224281842053018107918) (lf 86321394720907)) (node (lf 11363464596172608782372) (lf 918813497277120528) (lf 909834883848290372) (lf 11363464596172608782372)) (node (lf 14966972559) (lf 1135026964408533036) (lf 14966972559) (lf 14966972559)) (node (lf 139104664330421) (lf 2105448) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295474323) (lf 819744752848519196) (lf 1062931982680129558) (lf 14295474323)) (node (lf 4094124061) (lf 981884784525885464) (lf 4094124061) (lf 4094124061)) (node (lf 65427317907479) (lf 1135026964945403956) (lf 65427317907479) (lf 65427317907479)) (node (lf 139105067245757) (lf 82472499068936) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478164998020239958028) (lf 954870334929666092) (lf 891820483057057828) (lf 10478164998020239958028)) (node (lf 1728707) (lf 981901277468983324) (lf 1728707) (lf 1728707)) (node (lf 778333) (lf 1135023662652112980) (lf 778333) (lf 778333)) (node (lf 3244315) (lf 7453124193896525578252) (lf 3244315) (lf 3244315)))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 747675606019506190) (lf 22541666230281)) (node (lf 129754184654988) (lf 119860593188942) (lf 115462009143366) (lf 129754184654988)) (node (lf 59928551661581) (lf 7600959370658021179432) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 1318938) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046286980976582794) (lf 734170311808974864) (lf 909809593067274262) (lf 7527046286980976582794)) (node (lf 93696104730989123407757334) (lf 7526983234382605828120) (lf 945864780378947654) (lf 93696104730989123407757334)) (node (lf 14027448465) (lf 7527172397661583638574) (lf 14027448465) (lf 14027448465)) (node (lf 136905775538359) (lf 134149076582450) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 17044108140551) (lf 810737553727979550) (lf 1098969576328445978) (lf 17044108140551)) (node (lf 16980091053) (lf 9298077831044803428376) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 927841587252805686) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 882780298319003656) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550765582) (lf 1135002774548742190) (lf 1126015363751493668) (lf 86441664369572614550765582)) (node (lf 8412670172895966150788) (lf 7822176178857304195102) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826977) (lf 1135039055949430896) (lf 1826977) (lf 1826977)) (node (lf 3195173) (lf 76972793479180) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261243017) (lf 3375457) (lf 9529868302) (lf 110512261243017)) (node (lf 3288719405) (lf 131956026400880) (lf 137453047332946) (lf 3288719405)) (node (lf 121509793800333) (lf 1080956278002286632) (lf 121509793800333) (lf 121509793800333)) (node (lf 15705161902) (lf 8657453092) (lf 15705161902) (lf 15705161902))) (node (node (lf 96217938927759) (lf 89619862044688) (lf 10066739222) (lf 96217938927759)) (node (lf 3825655833) (lf 7600815246673852039192) (lf 1108000964973756498) (lf 3825655833)) (node (lf 1089987672217763986) (lf 7600878312461798129716) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 1153058410315284696) (lf 111061479784522) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86871620378770) (lf 783718705078321192) (lf 1098987168514752538) (lf 86871620378770)) (node (lf 12819325087) (lf 119856969007128) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051474) (lf 981901279482249274) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3350935) (lf 107761266884616) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 98966986276916) (lf 137450094542886) (lf 1319057)) (node (lf 40136939708425) (lf 810734802801426462) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 1157532865501102088) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 107761535320076) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 872488965) (lf 3522881) (lf 9002893890470824935436) (lf 872488965)) (node (lf 22542605918217) (lf 954865386523361338) (lf 9002920926362240368678) (lf 22542605918217)) (node (lf 1663051) (lf 9298113863140357341214) (lf 1663051) (lf 1663051)) (node (lf 8121032745) (lf 10805690382) (lf 8121032745) (lf 8121032745))) (node (node (lf 42333143932939) (lf 3309941) (lf 9002893891570336563214) (lf 42333143932939)) (node (lf 32439284441139) (lf 6346391609265000529936) (lf 1107994367903711282) (lf 32439284441139)) (node (lf 14027448519) (lf 981894681472860204) (lf 14027448519) (lf 14027448519)) (node (lf 1675407239156768852) (lf 17248600134) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 97316511015049) (lf 954852741401444376) (lf 882787997316579350) (lf 97316511015049)) (node (lf 67624059232283) (lf 6862999526919656341528) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368581) (lf 918833288486420532) (lf 14564368581) (lf 14564368581)) (node (lf 1130536563082215610) (lf 8707493781512778776584) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10404224882845128286218) (lf 92369916510248) (lf 15838576676) (lf 10404224882845128286218)) (node (lf 1548449) (lf 7379508363183486566428) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 1135019264605601868) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 9076743914961557405704) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543626759) (lf 3162443) (lf 9076897039547911536652) (lf 1543626759)) (node (lf 26941055082509) (lf 1080973874818842696) (lf 15838576690) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 9150368779262130241576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 17248206870) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093899) (lf 3416479) (lf 1062927584633618446) (lf 112710479093899)) (node (lf 16443187381) (lf 1134986279391297552) (lf 945863680867319876) (lf 16443187381)) (node (lf 5436465225) (lf 1135001672554086444) (lf 5436465225) (lf 5436465225)) (node (lf 9150688575524852891828) (lf 16375881844) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12147957893) (lf 900827138327379996) (lf 91262015537178) (lf 12147957893)) (node (lf 8389107765) (lf 7379535382582227583000) (lf 8389107765) (lf 8389107765)) (node (lf 103367511432038939215052822) (lf 7379535399074901999670) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664527037) (lf 7748308125674411048968) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990895282853224588) (lf 1080958479508570156) (lf 1107993268392067108) (lf 990895282853224588)) (node (lf 46734143692805) (lf 1135026963334791196) (lf 46734143692805) (lf 46734143692805)) (node (lf 761937) (lf 1080980467258097748) (lf 761937) (lf 761937)) (node (lf 3375389) (lf 9002650696090946486284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79790579942186610048679940) (lf 3227987) (lf 891790796242845710) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 113260637438030) (lf 135253218738246) (lf 1433647)) (node (lf 114912724082885) (lf 9150485872852442087464) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 115459526115354) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25840603766799) (lf 878288798419763216) (lf 1107967979624366102) (lf 25840603766799)) (node (lf 105015642742935) (lf 981871590386155544) (lf 1062958370959196230) (lf 105015642742935)) (node (lf 16174948553) (lf 981894681607077934) (lf 16174948553) (lf 16174948553)) (node (lf 16645021878) (lf 891820487016497220) (lf 16645021878) (lf 16645021878))) (node (node (lf 30238650327047) (lf 878304192522305566) (lf 13288128538) (lf 30238650327047)) (node (lf 4228341815) (lf 981897978665615384) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 1135007169977696310) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 1107960283042971656) (lf 2105593) (lf 2105593))) (node (node (lf 999887088878010510) (lf 900827139937992756) (lf 1108015258624950308) (lf 999887088878010510)) (node (lf 5839069255) (lf 7527046288075924013086) (lf 5839069255) (lf 5839069255)) (node (lf 1810593) (lf 17247830049) (lf 1810593) (lf 1810593)) (node (lf 3326245) (lf 909804095509135372) (lf 3326245) (lf 3326245)))) (node (node (node (lf 900812294652502148) (lf 3490145) (lf 115458251046926) (lf 900812294652502148)) (node (lf 3288702993) (lf 14631067774) (lf 16778215528) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 9297942734051098345516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111225898279994892218925104) (lf 11140382753) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113811198697611) (lf 107212048416784) (lf 115458787917846) (lf 113811198697611)) (node (lf 8120639541) (lf 9150341748868272947224) (lf 9224480037820018114642) (lf 8120639541)) (node (lf 48933972369477) (lf 7379535397975390371892) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410180837560) (lf 141301337882706) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1253401) (lf 878301994170105896) (lf 134148204068890) (lf 1253401)) (node (lf 516157) (lf 6346391615862070296604) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1135026965348057146) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 9127657480) (lf 3514795) (lf 3514795))) (node (node (lf 1315075283132653572) (lf 900827140072210486) (lf 91266444836902) (lf 1315075283132653572)) (node (lf 99135164195684672269221896) (lf 981884784928538654) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1597603) (lf 141296371826696) (lf 1597603) (lf 1597603)) (node (lf 3309875) (lf 9396092940) (lf 3309875) (lf 3309875)))))))
set_option maxRecDepth 524288 in
private def p34921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134c2f58557029e004409580d515be3056215857495cf008400180010ea61d743af8ae715ca2b8c19f869905fe0af44028779102e0e3c1b2836b033e059c3da8c0f91621e92605c7530eba1d7c5738ae515c60dbc5f6c33f05fe2f7634c86aa83bb012c010801f004607bc089811100a6014402a81c30b82091c0aa80dd03e207740ef837b06fa16d45e88aeb01c62bda5e8c395009608c45c0c1f9042d192e36586d316dd0ade19982f3053e0e3c32582b6900f22fc402424782aa03740fa93770a8217442ec85e30ab6157c2b081df17a630446078c1517021d6409d8bed0d360bfc12385370b02160c6058c1706b20ebc0df835d019e2f7419d86ab857a0e3c325c805117e205a29bc7590a1a219c3bc88791146173429b86e8848f0a4c5ee833b057a201c3bd87e5048d17060e1815500a2014c08881ef01ba007c010864b0e021aac178839307364e4c5e88ac9061e0c245678ad10b820cac9c44bd187360e4c18a939106562f42355c6ab26dd4ed62ae86fca76713ac9d2c1a716bf217c3dbc8a10f6d1aae025805102aa2d7c0e18055003a008400f802303de044c029864b0d56012c0288b5f00aa2b540298ac90216008c010801d0e0206a411d829301a200440a5919503520f2428c852301a6024c2bd8ade8d5705549bb93a50abe1aac9d38bd2a763153428653af89be1a1a9d6c62d0cd14eae29382c28c97008400f864b1fb14e661ce823a95a70a4c1a782528d5706a40aa9377273215042ad855f0ac22f746088c0f182a0d042c28759036e1f043e187790ef621e4434936b0a11192e0e1815500aa0144029811103de037400f80210096007432586ab15a5170619e85c095a7042c0d4801101a207bc06e8b5f15a64e949d4cac9274f0e5411d53a5a6ee4e94098855f067a2fb29cec1f526ee178c1d74ad395a60cdc9ce93a5a6ee04c4099855f0ac22fb46078c1505fe161434d93a3836e0af43e1939f914e201a8e0c68f0c012d7e06e81f116be0772325c1c302aa0144029811103de037400f80210c961aae178839307364e4c1929389066e4e44564830f06122b3c2e08ad08c97192c0d481c302aa01540288053022207bc08580dd0046007c010804b003a4e7c1cb91c116be1aaa9cac0c1003547062fd85ef03524ddc2e885d90bc2156c2af81df02a2303c1ea85852382036c0688bdd01260d049ca51c1a7421a2c8e0539f835205549c9939f0d572b540a581490d56155c9d0938d01b54e861a782c2a73f17ec2f781a926ee4e642ec85e10ab6157c06d80d117ba303c1ea8093068216149cac47d036e18dc3e3824d0efe1fa2325c1a9038605540288053022207bc06e801f00420074325839307364e4c192938927222b241878148a7230cdc1788311062a0c2c5e68bcf0b830a7c1af85c1056d192e0d481c302aa015402880530216037401180210096007432580db01a20054049939107224e841cb839502aa4ddc2e8855f03be08ec5e9539183524e4c9c8939303524ddc2ad939502a1192e06e939f07220e541cb82550c964e860a581490586149c8ca464ba6ee17442ad855f0ac2077c0a8896312c20b0c30186b90c9618029cfd39327324e76564939b852608ea9ccc1f526ee178c2ad855f02a22f4c9cbc34f05260eba569d393180e0d24569539582864ddc27b85d10bb2157c2ba8c1296bf0e5c06e81df06fa17442d985b526ee2c5c0718b5ea72707c40ee539182962b549c7c557271b13649c5c3c908394e163168600980f0c949c281dd15a72b4c0cb8c06a7132f4418a8ad2a70f1f1c1c7877f10394e160f881f515a54e0e2cd874698c32c040cb8c60a7033a4474783ae9d073a0474183aea6ff0dcc192537d8766006a566cbe3032e2b329a8c4ed26a21e929bdd1cf0c1647329bcc6050c01065e0fa855f032d4dde0fa8196a6eb109c9b9c84310bd4dc600181a70e0e1eec43a88b6a6df007c0108fd8a6c30d149b0536d91421e5a3a8c7550b4e1d429b5c52f0a5617329b4c6310c010fa61d983e8a6cf18c433853658eaa16ac3a853638eaa1d429b0c7570b160e3c0db881726bf22fc3e0535d8eb619f41c78893112a206a3b7c003034e1ee43b7884508514d6e42f88b3914222ca437c60f2479218e465886e90af232c42b43ef87660fba3b9c8630d4a1dcc44f4885915e22122e0c805100e1de43bd88170f860e3c2e081b68f4f22343d3535987560e84019825ca6574cac214476b8ed6001a99cc09126711dc600387730ee13c1e3af8f0726af1a3c36c4f078c263c1a9aac1c3034e03bc3da879591621e52783c60f1e0d4d4e096817c905f20bc9a8c8b110b9210e45088428fbf00a410147778eee1f7a9a7c3b5006611a41eb534d9046216a98bc007262e080a9a5c6990d2e4d261529347a67a13aa9a2c87510c54d0e4468860a68304a400d533f89da0a9c99ec86310ea1ffa99dc8b10ff14ce6019801aa66f0b3c15353358fee4cce45787d4a6630ac4152478d915e1e32997c75f0eba146c35c47fd911a1ff2996c4272657001c421932991421daa993c091020d4c9601481fea6434c841e1484790ea211a991c44b084d4c8641f8823915e208a98fc75f0db14c76048811d020d4c6e1009319800e4c5e3ea88af0ec54c56048801aa62722c4417531183f209ca987c4cb050a189c33e530d87560e9c985c2110465) (ReplayFast.packedGroup 6 0x155c9df8add15b62b9434d8359037e14dc60b85810fd22b5a2e0c1f3159e302c26993bb0b8217aa355c1f306960dcc1d742b789a6157437f841d0c0e4f4456f424782aa07bc9bb8197027604f409785410ba217642b0824701be073c3f1828d0d562b0c3f382b705e60bfc6a44ac386f24ee215bc7e715860adc3ac8d8f02c63522355c34b06ea4e7215bc2b717aa0ccc6a4869b0d552b0e69f81631ad91f9e67a81631a1d1f8e0f78be319b633744e78cc319c21a6c17f85370b02337c66b82c9885609369d48574848f06a412341b183be077402a805100a604440f7801f03620bc412687e315e62f4c5c483110632073c62082c918bd1f8e178830f062a0c5c5908ad5158a1f9c5a6424d83620e8c1c982f103be07740288053022207bc06e801f049a2bc456489071586037c0e78aeb17961f8c19e8aed060e4e1a5e5c75516052bc617880dd06220c2c18c8af1170e0e8c1c99386970f0e8c1c9931096fb0e6c1c9832495e307bc57880df039e30dc5c382c9187d2bc65be8bcd17b62f3c5e5833d0eb20d9c3f147e7839e0b2619e87590fc509360d88315061e0774085801f0042012c00e814902a600449c780d31f9906c60ef81dd02aa01540288053022607bc00f804b059209345798bd317124ddc0e885410ab6158462c8c5f0b0a1d640d8424d8592077c0ee815500a2014c088811303de042c011801f0042012c00e81971592037c0e781d101c22bac1268af68dcf1a2c300424d82aa065c5648fcd02aa065c126837915de058c57d424d82aa065c56193d527ae2bc419b81af0f821f143bc877d102e21e43f3824d002204ac06880d30516450c1a7847708d24f3c2ba8afc849b05540cb8ac3120e4f549eb8af1066e134c0a5937d012609348a180c11bba149c57a87530ebe39a42c4838f15fe1b9c2e6424d95d2036c12683c90b2a18dc23e4ddd8516450c1a780c1075e146457a8e5f1bba16249b58afaa7af0d1c192537d8aae134c9be80d3079210529eac14902a6004406993d38792450a9c8c5b10bd52b669c88ad8a7a30ec426985b11ca64f1c2f5842b0aae0f5a9d7c761275d4f3e2ea85d7075d4e9e1e4859508fd1a1e3b08686a723038c0708acc9ca716342c783d6981b1a3c9b442c9981a077c02a805100960b24588cad501be4f1458642c9a74e0b2256ccad901be2c42728c817071d0b26164801103ba042c00f8021003a4f3c7298e5127214f3e010801f0046077400e810b059200448a18c0d02a60f240698fce85930b249d3c04b274d4e5e1368238960b058c59842c9981a077c0ee805500a204440f780dd003e008400e939715aa2b1406f81cf03a22c340a482c9160a394c72842c9851a0d040d787bf0f821e0c3bc88c9102e09cc1088b2f16a21d549b182c9071d4e5e60681dd003e0084025801d272d4f1e26993c70bd54e5e0a4814b1ca6042c728938f01b63f32728ce51272d303602593a718194ea627a84f719b31a4c2bc4c0d809605540ef81dd00aa007c010801d26ee157c08580dd181a4f145f14c0da6ee157c2ad85e30bc217440fa93a902a24e5c7e680d1002a024c1f684b897c7303407180e117c5303660680df19b14f16146823aa75300449cd939181a23f325ebc3b107a9077e0aa80dd2752077a5e8d391071d077e5eb81f102aa014402980dd278a0df45e88aeb01c6077c57b4bd1a78a0df41bd8bd0a79b07e411841df8b6a077a9e5c6890db54f260f881dea78f101c25c53c582aa03749c953c3a6de1efa9e0c78111054ee610882e6967f2cbc5908bc9167d2f5e0aa80dd00962f5c9d4c39327254e1e10a8272a6770dac9dc47a5a6761e926c5c77b114906c60d88c078b9a1f0445f887897af07c40aa93770ba2077a5eacd8b1a1a350c3ac82b68fc74e1c0d74769917e1f8a2e0c59315bd07760f781130222014c02881c30b82077406e815507264e4c3b48ac9062e2b8c010830f159e0c24568875917924e241cd832497930d7c15b476987360bc4011802100060004188831506160c645be8bcf179a2f6c09e8bd70d361534169833b06662f240cf87e90f6a2f543b485810f4a14dc0b442d38eb20af44028779102e228c1c782d30dd11fa60f9859d019e06fa0eec04b0042007c01181ef02260444029805100aa070c2e0824703ba4ea43f44ae790f22b8645f886690ff1dfc43f85cc8fd3070c028804b0042007c01181ef0226044402980550b82091c0ee8ac115ce0d440f98ac91206241406e801d026a051456d939b15961f941d7829b15c2301c3f48ad70b3a4f040df47e98b0218f43f453c1817e006a9ccc5d10971301e025805100aa05540298ac915820d449cd8acb066a301a3f2c75d0ebe1d845728ae315c2160c1a186970a9a18ec286824d10d2229c3f24ae7838601440258021003e008c0f781130222014c02a85c1048e0774564939915cd4efe2a0855d0aae2b745718adb05fe1a6c2c18536a77b161c31f87e9849a11743f488539102214a573c1ef022201440e185c10096008400f80230226014c02a824703ba2b3c5738ac103e62b545648155021600741d7829305360a345658ae1159a0cec3ad80e315b24eec60b81bf0afe16642ce859f15b62b5c572869d0c7e093439887e7112a230a60bc1f30376305a9ddc5b115bd4ee617986d3276f0e3c9b19391902a4dbe46588c8982f)) (q (ReplayFast.packedGroup 6 0x17541d683990b160d142e6838f03a60784602413f90c21d846b3875d1ad6179c2ee8af30c7618e46498d51027e2bd45768487013203240678aaf174e07bc143858b068a243c3cd87790f8206da09fc7611ace1d746b586391aa218ec64988610ebe35a45098a150bc60eac1d383a1060a0bfc5788b3d19fa4ddc09f825d02524e5257acdff0ebe35a46ad854d0eba35ac34b87530dda22943bd879d0ec2359c57986391aa218ec649886107560e84577825d121f02640648aaf03de243a579c8611e052bc61818305189e01dc59e4aef850a0a1c6278075155d2bb643087611ace1d746b583c915d3354431c8f02921f133c08d48618ebe35a43ae8d6b074e0e84430890f0c063c1434c82c319f92b66380832a921f1d7c6b4890f0a8e3582487c90f0ec21d7431586610ebe35a46b585e30bba175456c86950d2e356c29484670aea359256cc8610c6e1d7c6b487611ace1d746b587530bce0eb41d58ad9174e07ac2c5834515a21cc41c48303060a22f44628c4f167a1de43bf888f0f8e19fc0db84cb099e02646a68aaf00ee049a56cc7610eba18ac330866310c218dc3af8d691ace1d4c56c86ed1146229445587790ef61dfc45e88910f622ba459e81ed0312012c5628aaf15d70a1c267867e95d31d746b58753027a04ec6ad8cfd0b062b8e19f873095b30c1417f8b3d027633f2568c3450b161bb439888a3159b22fc45e4ac58bce0eb41d580c9024d2b0e3ee882b90ea20aa487c7610eba18ac331875f1ad235ac5098a15074e243c9d08cfd0d323b0a487c68d0c0123263c087b290c31d7c6b487610c2e359a3f2c06f00351e166ab85ad18091c6e2ee83ad074206fa32dc1bf174d192e318871a8a6f0e841cc8f07065110e6046842485a71d843ae862b0cc10b2627682b7800e2184446876c848f179c2f1803300561072032c00700ca1d8c0efc8af0f0907762c981be83630ddc0f14197832e0ce419a8b94832f2e3c1a18baa8223301c0db4055873217540f1405380aa01440298111022607bc06e8023004200740ee81df036207cc0cb82f1074e0adc1238ac915e6038457b82c915f2192c2a085d10bb2157457d8aff02c62bbc57e830715da1a6c29b858111922bd2164c4d3074e155c1644247856e07bc1878309062e091c07082d3169a1d645be8b3e85a70c5c184830f05e210e43f28b19166a2c9c5b7854d0d360b4c19d833f16122dc418b8b6f06122cd449183a30736094c12a86df16e6033c32d86cb07ae46fa3f2c16316721b7c5c48b3c88730c5c184830f08722cd45938b6f0eb22f245be8b408873155c18483a702c62cc426987e9166d091e18b8309061e07bc5678ad1048e2b8a15bc1ef062a0c2c15b80e1087231240b18c5a88730c64185831506220e9c2af843909a61fa46388163189910e66368c4318961d645e48b7d18a10ade18c830b062a0c445e68bcf17b6091e3ac8bc916fa4e220cbc1b103be07740aa805500a2014c088811303de042c011801f0042012c00e8247032e2b2457980df039e07440708aeb15ee0adc21c87530eba1d7c6308aff028a2c1457c443986a224240f981450c9617442ec8afb02c62bbc57e8379026a0ebc14581f3049a06fc21c842b01a90ade0aa8aed056e1d4c3ae875f18c22fb457f42b795da2bcc0f98155056e2be432585410aba2bec57f816305fe1a6c577853706f2160c5808359075e09a4173464b89a60b263f48afc856f2bcc2ab8aed03e605545818afb0eaa058c5778379056e0ebc1458ae906760b2457f82ff0d924eda164d1430a4e1bfa15bcaf306620d541ac8ae918c24ef49e98af4832f05540f79377032e04ec09e812f0a8217442ec856117a6261c6208c5918be316c070869b05fe315c29b8c5d0b020b2462a42478362077c02a805100a604440898023003e00840258247162200740258021003e008c089811100a6014402a81df0362091c0f981dd02aa0adc1a887e50c9617442ec85e30aae243c1468acc921f037c0aa8ad9121e24345618b168c970384578864b15892c162a68b048c971f9c3af86df17962cd45b9864b1cd52f2e3af8163167a2ce45c4c6c922952c66599816316c92b161a881f3051a0ebc1bc8ac509a61fa45b68163166d2bc60e880df02aa07bc56c8b15028a2c4c2a18af10ea61d743af8b1b16322c1634b858315cf1734573850c95e3134c3f48b168fcb4f143f24acb8b9a2b2c3a64ad78b9a4d8c565d36f10ed1f96481890515b21f942e885d90aae2b7c561c135003610e412647e589a6051456d8adf0fd21f949cd8aca8fd307cc56142b7803a012c010801f0046044c088805300a201540ef81b1048e077415b93c50fd12b369cb83ae958b2d743f38b049587164c9c848058ef2201415e47e981be07cc0aa81ef01ba2b6458587e90a8217442ec85e30aba155c58a8b1916260bfc34d8537162e160458788c988564f1c8a147e989a6037c0e781ef0fd22c643ac82ff158623243ae8b1b067e2f72464c1f3119217aa561c593162d23262d88b168f071e0c46493628fd3134c06f81f301ba1d7c37f841d0c0e4f4458b42b7803a012c010801f0046044c088805300a201540ef81b1048e4f1415b47e7851a084411c47e397a24d9215bc15503de042c06e8ad9056e2b322e0c8c9119622ea15bcacf181607cc15b8ae305fe17042a085d10bb2) (ReplayFast.packedGroup 6 0x1a6457142179622085c77083f91dc52df63b0875f0eba180c35c85f50cc52dbe3b08b6f0c462df25b7c76116de36525e9c7ad114e21ea3bec77d0f3d2f3e3158672979b0ec430283cc95a3062448781b68f0b2b4433587851d752f2e3af8b8e97574cf41514ba79c923b541d3839905d63c34168813e972b1d7c1d3839905d22e3e34486d89713062c0948178963307e41194b11842e0ff458841378ec21d7409b8b191bad2bee76a8f0d074e0e6457d47858eba2e2431c863d0f0a32fa5c4c7610eba375c3c2813696fb18a463b4b6f8c4a318a5a6c75f0eba04f409d81b4967f1d743af8dd90ec2375c2f385e3083a365c31180591bfd2ce63668dc4963318f465f41378ec204da588c3f71ddd2c263b0875f1baa2de463b8d950c5201746ff41378c7218fc65d41358ebe1d7409b813503692b0e1d383a12755294e1e38867958608023d1c7810f451b0e0e18e2c8cd719ac3c2866b0ebe369c3ae8da90ec236942ee83ad07560e9c1d08ca70c763c0c31186251b0e31a411d804b00ea01bc55b86c3176206fc3b08da5156e133c335875d1b52329c31d8de106860a043a9809901aa294c08d80930f36219c3bc88bd0e552c163128eb6960307ac9d14afd8bce0eb41d58075024d2bee74582e9059e04fa335c66b15f31d743b088610ccd2bde1e18ae9958607fa335c7610ebe369c6d280990cd6012c5298ae91a3e0bfc57b8f051bc6188c3128d8718d201d403b8ab716b20a1c267855515e92bde3b0875f0eba180c35d85f50cc12ba65628ad18c060b4a562c3a7155f0e841614a538ebe369c3ae8da90d321a5c68f8d9d028a050c5d88b5903d6162c1a281b70aaa0c140c4890f8f8222fc3d5466b8ebe369c3ae8da9121e1a643358d1e921f1d743b0875f1b4e36941d583a7047631a43128f050c061984316862f10ce3c22448c77d112519ae3ae87610cce02643358a5314a21d7c6d38da90d2e367409c814502862ec45ac81eb0b160d140db8555060a1f043bc87ab03122bbc6348057156e02e400d48678e0217742ea85791b4519ae3ae87610cce00c443046678cd617b4333486187560e84129478587560e8412a46c3835208f431d80a301b6384233fc23b0429196e3af86da842f37e46fb83f51bfd074e44a8838836b1b0c2f786bc827f1d846b3813f1a9a132c3af8d690c461d746b58785192618ec3a982810cfe224c3be887d103622443bd87ad0cb62184785869919fa06d459e830503da085c2a88145030a074c5d347858ec2359c3af8d69027e353431188610eba35ac574875f1ad206d459e830503da04fc6a685510ec2359c265878515f6033c0648ba7155e0a1c487879d0f3e1dec3be87ad103621f40e981868fc31e043f04785836a2cf409f8d4d009601645628aae836b085c3af8d6910c20eac1d0878510ce050c09e8cfd174e0bfc0da825c90cf085c3af8d690eba35ac34c88668f0b1d846b3875f1ad204fc6a6862310c21d743c28d6a836b02643b08d670ebe35a409f8d4d0c4615443ae8d6b0ea62b440da8639155e03246a8465b8d2a085c3b08d670ebe35a409f8d4d0c461544430875d1ad6179c2ee8f030c7618e46498d510cb6121c04c80c9019e2abc5d381b5060a0bfc59e8867828633f232dc527042f1d846b3875f1ad204fc6a6862310c21d746b58a151ab61a5c10b865b26b21e16649863b1e05196e1ea86071e09085e6ad85dd0bce21843ae8d6b0ec2359c09f8d4d042e3544243809908fa024c3af8d690c46284c50a8f030c76324c06480cd019e2abc5d38af9060a0bfc59e8cfd0262006a10bc63907763b9209fc8610ebe35a43b08d670eba35ac50a85e70bc604fc02588671aa218e410b8d5b0d2e3c2c20e8607079b00d41eb421795ee0f341dc88610ec2359c3ae8d6b10ce354431c8de1098e161c09f804b0ebe35a4509875307560e9c7818625189e08e410b865b01322c0422e8afd109a1de443c888f0b9a1e1455782870cf51e162f383ad0756049407d80f70f09196e4338d51027e012c2f383ad0756049c32d8aae96031d846b3875d1ad6219c6a8863910c20eb4008809100aa399c7188c05038605f47244af7827e012c2f185e70839219e09f804b0bce178c9c5886695e700c400d48678ec2359c3af8d6915ee313c3128303027e012c430875d1ad6284c50a87530bce178c2ee83a71ab61a5c2a685830dda228c3bc886715e618ec6498ac5155e015c59e9377025214341dc847d090e024c066801a95e71d7c6b487611ace2bdc627862515e52bfe049801a95fb1d7c6b48a13142a155459e8133003506d63ae8d6b068a162c3b08d67099e0a1c0f7875f1ad21d4c1d681b495f31d746b583450b161d846b384cf050e07bc3af8d690ea60eb434b854d036b1bb445188a50ef21dec3e0879d10f606d408b85cd0396037402a8c0495ef04fc0258aef87560e9c11d413f8ebe35a43b08d6707560e9c09f8625189e2bbc11d4af18efe225c33d465b8ec2359c3ae8d6b0c7221842ee83ad07423844052865a95df1d846b3875f1ad204fc3128c4f00ea2abc03b8b3d15e22bbc2ee83ad07422bdc57c8afb1926028c32d4afb90c20eac1d0825c95f31d746b588610ec2359c1d583a11c2218ec12e8c9295ef1d846b384cf0ebe35a42aa81ed01322bd608d8aed8f3a1dec3d6818883a705543ae8d6b0ea6))) (q (q (ReplayFast.packedGroup 6 0xc140c3804b024e2af402b8246821f1d840b68d3b11462a14543875f1baa1d741d583a707420e64087939d026205bc01681431c9636fc3c2854d02260c0c17c8c77027e01dc1758d9500361a2461b86070d71044e1d3816f07321d7c3b08dd50ea61ba436282eb0ec9043e05c87610bce0eb41d5810f157a062c093410f8ebe1d846ea8dc50a8e21e43e6875d1bae162c0f580b90ea606d41c082f9027e05c40c58c2f0b5217340eb8113021e37920dac8a30ec205b469d875f1baa37142a381b5102e1d746eb834503d61d4c1d08399071e05bc37486cd027e05c461783631699091e5778c76836b02e43b0828304fe31dc5698cba82db1d843af8dd502da151c6e2416d8ebe1d846ea82ff0eba375c34c875311461bb43d5816d16f2091c3ae87611bae1d7c6ea8699055202e45428a8707560e9c1d083990cb64e74725802d036a1e142938133182e006a32dc75f0ec2375415481a90172179c1d683ab074e062c0948127157a0294335865b04762dba32dc5e70bc6107401a83c902a1091e3af87611baa0bfc3ae8dd70d320d142c580b907560e9c7018b010316379411d822518ed05b617f81eb0aaa061205cc75d0ec2375c3af8dd5013205b45bc81ed0aaa0c14123890f048e1d743b08dd70ebe375405c8d3b0d3219fc5428a870cb6006c09481351c95196e3ae87611bae1d7c6ea80b91a761a6405e80bf1976199c33587850cb5091e3b0816d16f2091c452cc2f1033056c6e24765967204fa05cc8190eca1d8463b8ac501722b0a40cc76510321d8463b88a5150a179c2f1841d00960854562869511552abe0f68ad091571d7c3b08dd502da2de42aa81ed0ea60e9c1cc80b917da1b1417548198cfe05b403f8b088f5b0a0c43540b98cfe1d841238c2f0ebe37540b68b79060a15540f68a850eba375c543875307420e640aa8129030a006c3d6877b064a20646c1833906c60e3c141827d157a02e465d4765874e2abc10c82a90ec2091c617875f1baa05b45bc855503da1d4c1d583a707321a546058ac30eca056409f82eb0d8a2fb43eac04b04751d963af87611baa0c142aa81ed0ea606147208e371c8a1ec4014877f040222ac3ea86e90eca1b143fb8b3905452b0e3b08247185e05b45bc875f0eba0e9c1cc860715861ae434482eb027e056459c4c0b8f0a1a5433f875f0ec237540b68b79060a15540f68a850eba375c54381550252061400d87ab017e1de45e1814b0b160d142938c0a98a31d7c9e54b398ebe1d846ea8b391c9d313e3af875d0a2e1a3435c4c3f871e061c40c8af5914e1eb233fc3ab074e00ac11d802b02da2bd2123cc4902da1d845428a8707560e9c1cc867f187e0bac0b9801b0056091c11d8b08987f19fc45285d5075a0e6417281e08cff31244528761150a2a1c61f801b005619fa487cbc30b162f544878184989b20641c7467f87560e9c33f4c49875a024402a4c3f8baa0eb41cc812903c122963b08c49187e2a1c54293410ec21d741d683ab07320244452827300aa33c461780df157a02ec05c8c4b8cd6199c09b8eba989305b471f876116f21d842ea83ad074e0e640f082e7185e056409f4c3f82da0eac1d3802b04622bd61238b08914b1d842ee85d50122024c70d8f070af23732435c1ed15e91e763d688a70f391f060f688a511561dec3bf879d10321ec408b838f039e061229bc5e70bba1e1499786030c0e11f2169c77f10d505b604c82d302da00c43b08a850eba375c543875f1baa1d4c2f385dd0036024404987c1178607ac2c5834517aa1f0c3e3877b0efe21a4462816f187e1cc43c2863708fa37141dc85270a8e14346df416f8eba1d846eb875f1baa1a5c34c8dbf028634ea0b6c1550ec21d746eb875f1baa1d4c0b6812f02de04b46178bc31b8a04fc36f85470d9a0be41b48e6b1e023b6c0cc934b1b061ba429b88ad05ae20463c08810988709cc339480b9196202a61fc761075a015461783a1073239a40cc8b4d864a360a169c3ab074e0e841cc82d327391f063ae87611bae1d7c3e08dd485a700ac04c8761150a2a1c169801b0eba1d846eb875f1baa1d4c2ee85d5025604cc098812f1b7e34ec0da8bc30b061a5c19f8de317aa1f1c3bf8dcd118a20d62bb87010e590b4e1d6875d0ec2375c3af8dd50baa0e6404881e5185e0b4c5e187c1827a2d3405f80bd1b7e19ac3338cbb0d2e196e31f8f0a85a707a404c875d0ec2375c3af8dd50ea60e842c5834517aa1f043bc881705a632ec32d8c77060609f41c7836906c604fc9bf8d828cb71d7c3b08dd500ee01c46ca8c3f15790b4e3ae87611bae162c0f4809917aa1f1c3bf88c50f821de441a879b068a024c048804b0ebe37543a985e70baa0eac1d083990172030455e866b0992046c08a827b050603846788c771b6209cc03b84b9042236541ec82550aa2100431b82d302221cc42f781cb0dca196c7354c3f8ec21d746eb858b099a1d4c2a881eb10f217342d48dc4986f1d743b08dd70ea6179c2ee85d507560e9c60b8099018202fc05d809319762f0c55e847d068609fc0f5858b099a18dc6e685790e021cbc45e877904761e6c025811a982f1d842f385dd08fe10cc6e64c0b8ea6179c2ee87c1117a2f543988099180f18dc2434bed860a1ba40c488ab17c722043d84bdd812a006a5edc76104de19ca5eac345036d2c4609584f695c7) (ReplayFast.packedGroup 6 0x2aba05dc0bb080602e43ae8753075a179c2f185d50756104c2d6867d099e13042638abf1b6636a40918469097116b6025875d112622542d68b7b031610c22d6c7af1152377c777875d0ebe37643a983050aaa1bac0c385391b8d100e05c875d050a0a1c63c8075157d02ee3ae84310176062c5bd40bb8eba1d7c6ec8753060a365c2a8804b086205540f681870172132c3d9882111060eb42ea839901761734201850b83c630c2201ce2d0396399205dc0b90eba365c265804b0ebe37642a8815503da0c140c387b3104220f4201817f15162a341d685e7075600b4094807b0036048c05d80931b52112477c44318eba17541cc83ad03ca30c47168e4703863992217c89703ab22043d041af850e133c08b41318eba31240488c310d86399208dc23b18f101b63ae875f1bb22a2c54680b90bce178c2ee8785023601b409885ed0bde181c301843108fa104c01880931b2e006c311812b02523bbc0a3ceff1c8e14cc6e341318eba046c098806d0ebe376405c85e70bc6104c09ccd970c463ada098c75d0ebe17742ea87cd0a4e1ae434585771ba5046e43087850d2a1d743af8dd915162a3405c83ad0baa0e6404c8031018203240678abf178e0a1c267811b08d2006c09481e1186204fc34481391b821af42a6813116f60c1459f804b10d504e6094813f0d8a02e426782870eba1d7c6ec8753027204cc69e8b7b05fe0cf42aa87c10dd1046e3c280c10062046a09ac1ef01c216b408b87990f3e232c44a87cb0f8a07541bf81ae82371d745458a8d0bba175400d812b0aea374a036c78500da00c404c81350022024c05f80bb02363adc3ae875f1bb21e1405c85e70bba17541d583a707420e64312862318f2365c11d840900ee11f40a5842f0c5a146c19485770e21046e34a80b90ebe1d4c1d583a7028e2f145cb8a9d05020d0c31d81ef099e19fc45e87790f36223c08d8aeb0096189411d8b8c828f1e1434a80b90ebe1d4c2f385dd03d6162c1a281b7102e1f0c31b863b0ef611f465e88690772149c9d88cb0826b142c1d9869500da00c404c875d0ea617742ea801b026a04ac0948147103232fc5cb834503d6162c0db87c70efe231439687010aee32e240cc3990baa0eb40f080b90eba206431d8c31179604fe3ae875f1bb20e9c1cc82eb1b8e04fc36681631c9d20663af8b8f174d051e3af875d0c062df421781470bea1aea40bc58b17aa1d94398450b81721d740fc85f91516270c5ca842f0c76142a089c7610eba044c33547d3876600bc20483d28f9b181c62747818b160d1439881b30ecb231429bc8810f8d13be34486008863179c2ee842f0c02181c243406d80da05be1d083990649051e09c8147003505b6303860081eb2f0429b8d8080db17742ea876500da15e41f5816c80db1d942ee83a1075a06fc07a83b30ebe1d742f385d507561a2c38b85ed0bf218d431686b90aea120c12c84ef02de0fb400d806d024d05b61d083ab04a602e43ae8d85193618ec0b68ebb086210ba3b2c7110eba1a2c38c471187d6360221ac3b3025a1a3427d43eb9cb23b441918e9081eb0eac1d0825301e90be63ae85dd0baa15e42ba862d0d261c5a09bc7810fa503d617c80950bba0e841d681bf07661d843af875d0bce10d42f685f50d7203d433393a707d903d604a83b30bce17741d683ab090619ac0b78137024e03d477d8e1107d611342048ee4886b02542ee83a1075a06fc2f3842f090605bc07a81b4885f1d843ae871085f317741d083ad037e179c1d5812305f2025c0b7842f086a06d2388c6030cc505be3b0875d0cd6199c09b816e8cff1d745e387530bba175439587010af22f0232dc40900f914de0cc8c2c8a17314457d445586464cfa17cc7610eba0eac1d0809704b218bc3018661085e06d63b0867082df0eac1d08e1104b2043e0878a9d015a2a9a087c0a5014e2e5a05cc7610bba0eb41d080b9021e06fc5e141138cce04dc708410f8ec206d46df8e590226043c0aa80b90ec2179c2ee85d5075a0e640f08c2f0332360c6e685790aea1c4417c8b7902de14dc28c8e151dce3bf423f844d0cd506d6089875d0ec2375c1a2858b0ebe37543a985dd0baa1a5c2a68dcd0af215d438084e50e5a23043bd81b4848f00b400d414181c238c2089c7611b9a1d743b08dd7068a162c0f580b90ea6179c2ee814105f22de40b781b31cd21f1c3c2877f118a1cc40898c06836b21a428541418ec205046df83990baa043c0aa83ad03c230bc0cc8d83038e0e8456c81b482831d841cc85d5021e05541d681e1185e0be45bc81c302de0504123809508661e147194247848e1d845428a8700350be63b083990baa043c0aa83ad03c22292123c761073217540878155075a078461781991b06071c1d083290e0206d46df813310322de20dac75d0ec2375c1a2858b03d602e43af8dd50ea6179c1d683ab0d2e153439688bd118223143bc877b0efe1eac43c88690f8e17342868bd508aa19ac2158db1098612fc55e8d95024e2bf4039804b18ee2de4181818882db0e841d582530ec21d746254113868a162c3a985dd0baa1a543038c4f1069043e3ae87611bae162c08787790ea61d7c6ea88bd022618dc5718d3b068a1cc434a8ac4822702e47058ebb0ec202e41d083ab04ba32ec1228e72821f1d840f580b90ebe37542f383ad07561eac0878b790aaa)) (q (ReplayFast.packedGroup 6 0xe3a3b1c81b071d0a263fa8288800f1d8c00347758eea001a3b3c767000d1e861d89338823307bc08c41d783d2075a1d6c75d07591e7e3af93b488631d74218443d83ee10f21eac1f707a909661d8825880db0ed40364135867e04d2115c3b1045506be0f781ae879b0ec41e64797876e2c423c2c3b11ca507760f981dc836307c40d8477f8eba4e0a3bdc30f2741049e0fb8126824b07dc09243d387620f4a091c1f7024506fe0f981be887f0ed421f41e583e207920f0c1f103c10f461d883d087af0ec41eb44f7876e13da27ac3b709e913ce1db84f28ef31d6c98743cf87620f3a1f6c3b307d913e61db84f889f70edc27d443b876a10ea221c3b50885084e0fc821288830ed422047478eba1d1a37fc75f0dfd08560fc82148dfb1d7c37e46fb8ebe1bea37cc75f0df11bde3af86f683c707c40f147458eba1d123a1c75d0e851d063ae87408edb0e3c2e693c1103d1d4e40a838e8e370e3c410881e8e3312d41f747138122047406a4711823a040a265c08b09951bae46587ec8d8704b417546bd8eda001a08dc75d023507f615881fc8d37223445a467f8ebe02e46e8862518e919f63b0875d0172372c3818d7a8bc7023c21445c58e124d6c276450b992e1c0c65b44cb838600fc077800726521e5a241c1eb0602062222ec05904fe028c435443d852a048a20cc193029d105e20b85e1083110c61ac8744880713642c785ea87ff1d6c33e43d589c2048a1d6c6b70b2e1d0a15ac75d06261ac437d4153868a1cba0a6c1530016053212cc60507a508ae30283d6839f18ac33b41b58776131422e41478a960eec1ff413f83de02942c481b6827307ac1a080a3036d04d63ab85830d3a1cc2089c68d076e04ac28d84f880eb0c142aa85cd17a60612036c09308790156036803100aa02443ae8a8b151a0eb42ee85d507420e6400d812902560c940f08d8518620fac09f868f0e2e1c6431a857480db01d401685dd0bce01b4089848708fe18bc02a80950eba2a2c54683ad0baa0e841cc801b02520c940f08d8518620fac09f811b8d1e1c5a089c75d075a17741d583a11b522be412c8cbf022602b42e240758eba0eb42f383ab0742049c55f807504a61d746d48cbf014e044a03ac5e700da01542ee847f090e18bc03a84a9036901d63ae85e7026a01b602a80dd0eba1d7c6ec80b90bce178c036811b1b82153409c86230c4a365c63c841b00ea01dc0258403157e2dec0f784cf02320c145764139827201b43ae8a8b151a3bbc01a81470035046e036811b039e04e43ae8a8b151a074601a801a839f3bbc3ae8147825204ac0a3411b80da015406e875d0ebe376405c85e70bc6188c3128d9718f2106c1e480750096100c03b8da9157e2dec26381ef023504e6036805501ba1d743af8dd901720eb42f385e30bba0e8404881bf178e07ac75b86230c4a365c63c841b00ea012c2018077157e2dec267811b860a1554576811881930f441ea8605090501b603680b90eba1d7c09c8dd880db10243ae875f1bb202e41d583a704762c1463c40558eba1d7c6ec80b907560e9c02a80c900da38b431186251b2e31e4204823a80db0324036875d0ebe376408d80bb0a1504c657483c482370324711806d1c661d742f185dd086238aa064c11b0eba1d7c6ec80b90262189463c80b907560e9c11d805508121d7403a8abf08060324025875f1bb201dc5bd8555060a21ac115875303de062457887b0826301b47828e7b0eba0e9c1d082c31da60ac469e411b80aa0f643ae875f1bb202e46cb84cb0c46154408d8401107222543d78ddf02622dec182818882631d740988d3d01721d7c6ec8d970c46046c6ef8dff0996154402a83d9080220dc453887b0ea60eb42ea83990316050c09d81e51c8e37045e38c3103a216142e64131823602e43ae875f1bb2365c3118dff005a377c0368f051cf6132c2a8805507b2100441c88950f5e20ec440881d15162a343a983ad0bce17541d5839905fe1a6c15a81891b822dec099818b0036079472381311862073c091838f050e2afa08dc75d1b2e0eb42f383ab074e012c0928abf00b6046a285ce331c5a1b9471a44318a5214146e0422b81321d742f385dd0c6e1c6c2438bc7014a36a210bc303045502ee348931e80ab179c05d85e3083601543ae85e707560eb405d8125157e1d7c6ec80b91b2e188c7168dff021a383a09ac5e3042d01563ae83ad0baa0e6428580550bce0eac1d680bb024a1d742f18031026a10c410bc415042e365a09ac75d00aa2f1c04c80b90bce0eac1d680bb024a2afc26782870ec217742ea84b91b6604d40cc8dd31b0a15e43898670886311a40a0c09301a501563ae8a8b151a10c402a8c3102822bca02ac3ad00a910c633f80b90eba1d7c6ec8d970c4604a421841418eba179c1d583ad0176049455f80b90ec2175404980bd017e12e465f86671b5236cc31e81408cff179c05d85e3083502ee3ae875f1bb202e402580bb0c4618946cb8c79080601dc03a8b7b157e0c142aa84cf10d6026405c875d0ebe376405d86231b2e189463c8075157e01dc03785e70bc6104c036867f158a1c6c0a9467f81321d741d685dd07420f246d480a50b8b06fc5e345ad8b0a2aba064c04b0eba1d7c6ec80b9075a179c1d585c50b7e133c2638abf1b52048c03a80730192031c04c8c7916f632fc5e383030682) (q (ReplayFast.packedGroup 6 0xe645e7857487331d741d08399064a192a1d3c5f90bfa0c9438b40bb81763b420b7c11d00f5046e1ff8891115102ee08d80bb1b4e3ada08dceb702363aec02a83a70bba1c042ea85731b2a046c2f38db10cfe19f46c8816f0c720eac23e840915dd05be3b0875f0eba05ba335c3ff085e0462285c2cd05450f2e6bf8199177d01566c780551d4d05be6e786171b95015602a8d8f0bba17541d0839902de3b442bc832b0cfa0eac1e58d910c323ada1d5c75d0cd636843818d7080ab046c75d8d8f0ec21d742ee85d507560e841cc844b00aa3a5c30382551d8605bc76887230af20cac6e5863d0a1505be3ae85ed0bde05bc38b471380561c4a1e5cd8f0236179c2ee83cb08f9374642185e29b9b00a41e14dc98a0a0f126e2c7fd0545363e2f785ed1ad23a7c98f86111d9134d60188cf18be617c49a040b98f9a190202ac0b90c720152621c09502112f6e045803f26a9198e0458afa896b024c234843e874f1d842f385d5074e12d4318867109722f6c306860f1d0912d61d386630c1a3bca1d3c663096a310c05d83a6988712d42ee85d50ae618743b0875f0c32372225ac4b50d1e369a5e7c693096b0ecc31884b5179707e430044b58ec218c4338876107560e6425a863118852bde362874c8db700d41e946638e02186430e87610ebe17742ea85791b910fae01483c6874f3714784411b82363ada17cc02915ed046e6d3862b074e05bc08d8bcf05f20fac3318ed1261a19fa331c16f02362f2c3b0875f0eba1b6c2f786910cc63b4433f877b1d863abc3af875d19e235f434c8d7e99e31d7c3ae8d351a6e33c469c43eb9b4e18ac0b7811b07d50be60b78d8f05f10e9e1d583a707420e649c0487b804a21ea6e2c60b1e2136fe014932098e7180c300467f8cfe1d7433e8dbf0c4a31cc3818c529b7f1d7c3ae8dcf0e0635f26d8c3a107320caa6d3c60b1d91364e31586009b231d746b78d930e0636426d2cce10cf5368e3b083ab073209cc25786709b1f363c6cace9f0c1a3ada6c7c62f1ad1361e0fc91c09b0b0ac4529c02914a5360e1588baa9ad31d8425386709acf1ffc1534d6181161dc26abc82b1aa314146a6cc37078905ce0b981e09a932b343d94d3f885615ca43ec08510f934ee244842099e31c0c9a54ce19122234266fc62f012611bc21f4bcf8ec22f3a66ec62f087d335e18686fc997f06fc1a8814e997b16342bc4cbb820232c61be81e299370de4649c30b05d1228e12f88a28f271e4c4244c79858a085263bc377064931b60138c0a98c700fc6054c618d7a1ee40d04c5f806e302a62cce611cbe0eba62bc5050d49315616782a298a3136c34343c18782209c421889d08490b5629a82d4989f13541f44c4b97a21d3a624c843084d0f061e08c3787e20fb2617c02300721daa60bc44b078d302e3b58afb1086220a603c2a701b71ff435e40d781b6002406b4bed8d2613da5eac49f15c52f4e015807e978f0d4c3a34b97972e034a5e2c2d1054d2f0e30591d2974f182c97a42ef88120fb2176c2ef07260bb25cbc35504a92e5655f83c6971f182c8c54b8d8c0e145c1eb4b7d8d262de628c879696df0f0c441c88308492d3626f855708252cfe2b3856d0bd52ce628b8b1189ee2c2600583d6960b1a4c27d4b01857e1afa57ec82307852bee55f83c295f310a49b984ea95e318c40b64aed85a22b0a575c4fd09d50b5616a804502d52ba6017840917ad2b8e20283e8914b087c452488f8042223a56cc85d181e05aa569c7d1071d2b460c58ac5805a01fa561c2b105452afe4118006957b0b1410c82148dcb1b943514aa78f4e1af254ec18b00f12a1e01b8770921f1dc43ff82a291971a2c45fc6310e3d22f62b0814e916b1a8c3e587f6916311dc1eb48af90020a8a455c4d505361a1a453c225114b00840ff48a3858a2e02450c429113b12241f7489b88524dcc276489588120f42449c489108610a2447c0390ee122361378212910f12d41f4488387e212241f448818d161cd438e487d806e043400f876b0f1e02ca43dc2b110f30a8c43bd335040521d601281fe82db0ec4345816c90e3062c0a5486990fe234a430d37509d92166274934d078d2146153884d9002212241ec489085120ee2938607079920e62c78576822307ac088445d899a1172064c3b1019101d60f68074902f07ac40b4837867a2c022d6c54f0b591e060f58780906b07ac9b044838a9e120a20cc02d0831051e26281468cb700bc32d41b58b0206d20a9c75702a520860f58bd490270c249dc46ed8eb21bb20d9c1eb036506de0f581b68e9b1d543a6474f8eaa1d3a3a4c7550e911d2e3aa874a822b07bc08a46e98eb21ba2395c7570e55045e0f781168cf31d6c33c418983da06220c1c1ed030506160f68184830307b40c0418783da061a396c7570e591cc63ab87308e531d5c394472f8eae1cba33dc75b0cf51fce41087f28fd720843f547c990421f223e8c8810fa10a2640982888eeb204c3ba4801902620023dec8130f791e4e40987928f7721d43dd479190ea1e4240fc89510b1207644a88508fdf22543f7481b914e21c240cc8a710d120564538836901b229c40647f5917e21323f6c88d11391ee644687b88f9b2284443478f91421e3a3c3c8b10f0d1f2e457889a8b9b220c2e647c790fa17323e0c87b0b991ece43c85cc8f6321dc2e6438f903a) (ReplayFast.packedGroup 6 0x7c460488690bca0e940f3838f1ca22f8c566935918a6015c2418d7718521bfa9acc19b26ba21b430b81f7156221a49949359099e35ea9aec1f1181207cc9adc37101e921b60f9819b175207c4604839f0bbe0cf41a28d0710da0f2a9acc1f5168607cc5d481f1181217940f3838f1ca22f8c5668769185235dc2c2854f0eda071c0c2535597c6154c9ae4c298d2a1abc1e5858b0e59185e0fb8ab1050e4ca46bd419b83e22b7c30b819903362f9e2a48c2297b307c40f9836501e9066e0f88617033207cc0cd8bd917ce03d25dec30117792f9e56f830103ee07c40cc8aa3066e079c3aa83651779066e0f88617033207dc5518adf10d2079c0f9839f0bbe4d6c0cd8381060a0bf46148bf52652309c26780f50d6e1b1461185a70e9a234c43f932f10db1ac43a346b78bca0e9437e419b8c2e06640f8819b06c20d7c5f38bff04220e941d482328337185c0cc81f703e22a8c0cd828726b1066e30b819903e24d545fa8adf03ee2a8c0f3935b066e313457a838f26ba4ca461385370e3621b4463819b073e177c9b087470d2a1adc60e858526d54d560f3861703324d6c19b8c4d15ea2b7c9aa8188a6d7062409f850d009a014457d53618c2e066443481f1073e0ea49978c2b02a618ec12a8be0a6bb01640c4535b83e21d6c9acd329184d4d560f88617033217a41d493550eb61a1c61353558c2e07c40cc8adf03ee2a8c02c8c1300960aa419b85e503ce07cc2f4838f0a6e04fc1cc9355271630729aac1f303ea13f40a64bbf8a6613b25dec05705063a9c0c4461783e6185c5df85df073e1d1446587468c2f07c40f98b8506c62b7c19c9355177a0c140f981f71536079c2f483a90d0e2eec14384cf26ba07cc1d485e90d0e185c5dd535586721d5c0f881f3170a0d8c0fb8a9b15be21a42f283a503ce17a41d480f50d0e1bf437f8bbb0d8a1a54143874b119a2354566871b0e5a0bf42c18ba1269b1ad45db534b8f82206c29e5341977a0664614532f8332162c6154adf83e207cc0fa8adf03322b1a434c5df073e1c043a281f703e207cc2f483a901ea3b645588869050e4ce2434c1f31752177c1cf87010e8a35fc2c5834503e230242d783710eaa079c2f483a910d21c6c46a93630d8a4cbc99cc6871af54cbe0f381f5168607dc55885e5074a133c3b685550dfa35f2434c1f1181216bc1b881f5168607dc55887550bca0e940f3830505fa35f468393291af6133c37e93110d8a35dc9b18d790a8621a2994c5e907521a1a569c15905ee2b4c0eb4ed983e207cc381875e9d1311a401984b5088239643b083d29ba3374442f4e3f9f9a38fa6fec1ed03d214cc0b44c6183d607a46304def9d1237f41108dee9d13087c1128e889cfb3b641588e7ca63f15142d285cc97a7048c5e98124a6230c4c35a86fea61f022c3ba530d88ce110297ac2e51c15450e047889a9f9b0fb426983ee9e23070c0b34c738d1231ca786c68f0c5a1c7a785d3a509d93c2622084d108853c1e01783d09c07008c7014f05909210a2781c7fb10be0a9427582a91e0313f40a84eff84ae26ba458c03311613bf62038bd69df700ac98a4ef989d64d6c3834ef399ba16c42204eef832601e2773c00b01a538363068e0c90eb091443a4ee583ee07d4015807a9dc714d499f4ee1800638ca76dc533059a4cfa76ac1f703e20412769c1f703e23b4625481049d93086403c4ec3843e0be275dce9f01a53ade74d83f71be93abe0c28ea795ea313274fc0311c113a5e1cf839706553a461a2872c9d1712bc0824e85874a0ea411d4e7b861e0c1c10a425b8bde17d41a783530cd1095e12b839d04b51e761828555030e1e7408c4e738bd217942094449888e11243e047e786121f9a735c3050dd10efe1df84e89cd3155c1f64e678af216c41f74e6589d239869a683c4875b0d4c1d64e5f812209ac081837b1701396604a84a9087d313e9d78c4f0d0d394e39987169c9f18d48e04e4b8c663926257843e9c8f0b7c5c04e458a6613a2720c30b042938fe20e83ec9c6f16443a24e3587ea0f0a719c5051bad38c6325871f0d161d1a716c6711c5719dc711c2910d0d386e22683c29c2b352439646e589d61d743724e118f7a2122707c10d00c5382e1378b80890b4a741fb9292890312142ed84809c070fdc1e14dff862e08ea6fcc31502e937de2d884fa9bcb15c45824de3861a335c37f86d718e5378641388430871377e2328407075d37762da86769bb30a4c1a4832e9baf0f1c6ead34d09d5373e01a814a9b97146427b48ab8ce619dc45582129b6315c42204da786ee368e2d981e0826300a40984d958ce203ec3394d91861a1bfa6c7c12d0d2213da3b4c3170dfd09263b4824899bb119c66e4d698abe05e25e7c1b90062052259fc5610dfd2bbe0ca841100f52b2e2b886930882004427c48678b1e165427c485981b2034c14a81248fd317640dd851502a2052c188937680ab015459f440380aa100a3b0c05527a11aae02a87e88bd7015435543af80aa17aa197c055075d0cb61968391065d02ee3bb932480ab02ec02a85f51ad236523afc3cb1855015605d83b500aa1d8431986730c0207e46d1475da68a227a33fc801054919f601488670789179e2d78371159517761b8874e8bab141442c43ab8b5e0dc43b643a1a6de1d3a1cccbaf183206646b840bb9b2a01542ee85d50176))))) (q (q (q (ReplayFast.packedGroup 6 0x72402681190f3207349b78af6809b07d40f98ac703ee2a6c02c8051009a2eb457d83c91dd507360e281f300ea2ea43af83390eae07c45c2836303ea2b1c0cd86370bca0e940f3879b03aa2b341c7872b060a1a5437d8d7c839301d40f981f1170a07dc54d80e11766037c5cd8e5701ea07140cb8ba9033618dc33783cb1b4a2eea0d6c15b177104fe0f9807517521d7c0f88e57027e06b20e2c1f103e6395c3af8075027e2ea20d6c1f300ea2ea419c8757032e07c45c2836303ea2b1c72b819b0c6e17941d281e70e5e22ec46288c726de1c6c18282fd1afa2e8407a85af0e9a21fc362854f269a1bea0cbc1f300ea2ea40f88b8506c607d456381f7153625244a58e57033618dc2f281e70b9216fc26484cf07322eec32c86470caa1d7c0cb81ad0e5e231c38d82f7060a2e946f18d7c835b395c0f881f3027f1c0c07a40759cae01d40d681c517b204fa0e2c1f703e2395c03a81991546066c0f9875b0eae2eec61586550cae306406b80a51bb506b60fb81f11cae01d40cc8aa3050e2eec0cd827f17c2195c3af864b0c2e3b3209fc1f11cae01d40cc8adf17ce07c472b807503322b7c0cd863703e604fc18282fd1afa2fd407a81ab0ebe4cbc76c815311764dbc0d685a7184506b63a686c50d6d06ae0cd85e5073e177c15a86b11e1a1d0a09fc1f703e2395c03a819915460cdc56f85e503ce07cc2f487630e3639441c78891118e4d7c5f19355182604fc0d5876d0b1216141cc8189090630720d5ce5700ea06640f88337033618dc2db867b177606ac3af86170e5d06ae0fb81f11cae01d40cc8aa30336195c09c8be0827f07dc0f88e5700ea06645518337033618dc0f984c9099e0e645dd865917c2028c12440759cae066c1d281f703e2079c0f9839703ea28945118c0916862ac40d581c5071635f43ac855500ea03d41b885af039a35ec315813f1ae619bc6698c7304f6037c3b18ad30fde3504131820505d104fe0f38e5703e230240fb8ab103ea2d0c1c58d7d0eb215540e281ab03e6066c07a8371039a35ec2d7813f0c6e130c07081ad04fe325c32b875f0b1621fc4628730835b1d8c3b6877d035a045a03ac1f516860e2c6be85550eb207140d581f7156207c46048e5703ce01d46bd8287099e07240e6407583e2302472b81f326b60e2c6be8759038a04fc0d581f71562066c31b81e703e6117438d8075118e325c0518e1301ae19543af85bd8b161cc222ec1f516860e2c6be85550eb204fc0d581f7156207c46048e57033618dc0f381f304fe325c32f86590ebe35c407a858b0e6213242d78d48871717941d286ff0336180c5118a252651071609f81ab03ee2ac40fa8b4303e2302472b819b0c6e079c0f9838b060a0bf46be8d0701ea16bc0e286b10d6a1d7c6bb858b0a9e1cc440b88c50146029443f8c970732133c32c8d7a838b07d45a183051afa0bdc6a085e51b2104fe0fa8b430bca1a5409f82f7060a35046c88d7c827f07dc558813f192e09fc0d58e5703ce07142e385bd027214dc9ae838e838b07dc558813f192e028c13f81f51686395c2f281f103e617a422e8d6f038a16fc2c4858510d60e646bb848380964e2a0e2c1f7156207d45a1813f192e028c13f8695035607c46048e570bca079c09c8aaf0f8614dc02b8af518a606143b481c51afa1d641c7413f8d2a06ac0fb8ab103ea2d0c0f88c091cae066c2f283a50cbe1d7c3ab858b00ea0e241438d7b0dfe19646be8d710aaa132405281b702221f0c0e38af5030901d632f875f03ee2ac40f88c09033601d46bd86591ae21324052813f0efa045c06f80e1090504fe0fb8ab10336197c3af80751af619646b881ab0f8a04fa03ac75703ee2ac40fa8b4303e2302472b85e5074a079c03a86ff1af9197e0d581f71562066c32b865f1af635c4052858926221f140db531183ee2ac42678287033618dc6bfc8910cf506ae72b819b070a0e1c1a081ab067a0d1464b8d071afe195c6bd934103ee2ac426781f516861794435854f0aaa35dc9888d7ca68307dc55881f516860e941d4804b00ae08ec629533983e607dc54d8ba91cae066c13f82871726195c5dd4c2783e207cc72b80f5170a0d8c56f869503ce0c7c76c83230d622e8417e8e51100e0aea5ddc1f103e62eec0cc8c26a6531adc76ac6891b253abe3158c729afb395c7578d7c8ebf395c0f881f30ebd3abe0f881f32681385616789fa8ee70ac43b984e89bd3024c2204c2d8caa19c2614c69109f521b6143867a8337066c72b48699bd20ff4731461798121c0c61645dd81223b52180c8c90311066e0cd85e907520c0499c44839ae619bc66943cb8b5e1772180c1f503362d0c1808d7d0aaa0c1430b81f3175207dc55881f11812079c1cf83a9050e133c1e581cd0682095464b43cb83ea2d0c0fb8ab103e230240e4c1c9038a0db41b4879d19a6350402580570fce314a0e6c1cd099e0a1c3b6838f035a07545f181af038606120e6c287039901d61438555060a0d1403a81cd839a071c7574075868a162c26782870aaa0c143b681c500e90c0630b819b03ea2d0c0f981f7156207c460488690bca21b4241830105fa314c68393291af603d426785af0ed207d45a181f3175207c460481e70d2a1ad43588d77079616142a78e148c2f066c2f483a90eb64ce2241c19b26ba21b430b81f5168607cc5d481f71562) (ReplayFast.packedGroup 6 0x50c2d883af03ee385c03c82190cf94e7623d83ae997b16c465e532f811e4132709d32f1c25224e44983eea73742e430590ba910720ac42388831b994e5e4158d4c9827184c60953958442087c7975391812611b41d78499087d4e3e2258c0aa15b42cc28290aca71712942365389869e09529c3c2c306a2052a9c1c1f303ee03429bec1a903494dce3ff9330a6d7011c3b85361868e0b0a6edc0291bb54d7673d82c2a6b70c440a5535983d20eaa9aac7230e0d1f660dd814a8f9b1f343ec4b3f90022cfa9a6d33d09d10ad62f782b509fa1e5c997d32f21094d060dd80d8a6770fbc99cc4890bc54cbe282907ea653036c152531f87ee2bea988c093087e1224417c4ed105e0f9a986c84907ba1092985c2e1218709b45c050ab869a0c9284bc373065d11b6231846ca12312941f74ef386e63bca838c5ef20e141ce20683eca0e339a427b5067a78a2e02681cd0307b633fa6fcc2d91bf20852832d37f064a3bce1ba8b809dd708bc10a4ee586fa19da5f5ccf917d6056c58e4ed98b664f2276ac5ef0bda19c432787169da717cc2f885ef0bda1744735c6e11bc61b626b7cd6f17e605645934d6f82c6057456742b59cd60ad40188d6e9d2306ec0a84e8583ea07cc0a44d6f825617bc3cb83ef1f9a13ec28a8e690b621aac1d781f502912f66848860b212d2ce684088af8c16421a1ccd0650c16419a16dc28f02490ad67358bd9167235bc15a8ed1056200a47698d6f056a3b4415882c5115e3a4401483eb078a11141f88e8505b60b94170812b1dca0e64109822d065e06e41288bcf00e2035a1ccc0310bde0e6403f83870db13b4e10a8219040219f43ed87ed0d4618748404ed1a11618348484dc5840237143ed48af915e20b2748ce912156182c8524e918c2218348614e8984a2093c1974e859d0a3cac18f90a49d0b18341fb8f2e9cd736c4709ce1320fd39863bb880118f139461f88e609c2741646ea80291a9937f61588c789bbf37541e24ddba666208c3e58201078a18a43514db19ae641ea6d2c7dd1afb1ffc63ccc79040135ee41493431c8935ce30690809ae30ac401484e90ee6216c9998823040618fc1f54c79843231e41514d6fa152183486042b5856a417a6a4c865105a13a41ef83c49a0f102c1f44c55808a3072626c58d0b2a1102615cc1d184f21942764c238ab21bda60ec08f0ee9306660c86130c1641c260cd0731827183c8614be185623152273cbe109cd2fd6018814e97cf024c24d8463087d2f8642d882307d52f665dc9068977b16341d74bbb905a35325dcc60f21012eb66ea8d4c974b183c8574b9ba6661fdc9984b85811e4cb259fc20b0545142e158850a96730ee43044af78c1e4242577c0db26612b7e16286e30db92b4e22283ea95970b143704ac78a661152236c46d075d2a8e2bb804c95370ac4436c323269120862378608902f0a44139481399be1822405c4a707dd1fa615b84ea87571d541d5479b83da2b4a3ccc75526751e060f78bbc8bcf07a42f3407585ea01d23afc0931d111d6e25f931e8e5710146ef470d80621fa235bc345102d073614381cc8d6b011c6fe467b88ce3bca32fc129048d192e01a8aee82df00ac0b746478c0e2ce230bc7570f01065e35881968b9b0c5c09f45c98b163a422e3c62f261916fe3038035046f149c5eb4235846e0e8c11a457d812a3b422bdc12d09f5120e31a8db088bb18d456544318d1e1b820a9c58b02a510be2c5882087330de4409438b812a3b4a1c4c55d0ed10e1e18c8b3e870b167c218431f80460ff41e2430589ae048a180c3b317950ad6306906484930e541d182e6839b133c08b842f10d907162be85cf0af506b61348b8083570b945c0419b87360e74985419786a60c4c3a185d90dfd04fe2ac86fe81eb0d34386874280eb0dbc2a4815d0da6081c0c382d710161ea2028c3010b99013672b819b0bca0e940fb81f300ea252c4a48ba91536013413f828717262eec32980511afa1bfc76a86fc80a301d402681f303ee2a6c0288283171609ec5cd838903e22e140fa8ac7072e155407a818702aa05644098ba481eb01d402693390ebe07cc0fb8a9b04fe2e4c0cd8e5717520a1c5dd8659175e161c1c386370f562b340e2872e80a307cc0fb8a9b050606b2026c1f103e601d45c281f5158e07dc54d8ba91cae0e941d4804d00a2070c09f838506662e840d58d7d0aaa03d4124818681eb07cc03a805103e22e145d48e5701ea065c0e5836307421ea209fc1f103e6395c03a804d00a22e1407a8755032e072c0e18ba906c607d456385e5074a079c0e682b51afa04fc3a98c4d26de2bd43a681870d8a153c37d86af176d0ad62aa8305187d07360f9807503ee2a6c0fa81cd158d0926025805704762e2a0cbc1f300ea07c45c28e57009a2ea41b181f5158e079c1cf85df0e020c7c3a1869501ea1d546138d7d0aaa0c146268d8b032d01460fa81f300ea2b1c0fb8a9b00a2073602b81ad9716012c74241979cd6182c376405183e607dc03a8a9b032e04640ea81f1170a07d456380511afa06b43ce4051809a07cc03a8ba903e22e141b181e7027e07341c7833300a107360f98e5703e21d5407a41c98c9e180209fc1f503e601d456382fd00a306ac5d0404d832e07cc03a8ba91cae07c45c2819d06c607dc54d875f027e16dc2c3858307322edc0e280f50c96)) (q (ReplayFast.packedGroup 6 0x506e405941980a64962a0bd16110165056029915ea827115ca08c24510f9503e61b8afaa81b12a41f7540b9bba0782a04c08f264550060478426a7f315d438f53dd88964dd2782c08f092220bc7825301825244328bec37703c1014e306805324792af6095923a8bab14cc2ea405380a64eaa444c129025643fa029c05327b5204e09490fc8ee704a48644501825243e2214c4ed07c610a2245d0f9025a49221f0c1292209014e029848b07c21834280471382564922280c50102564afa280c6052801014e029848b07c218548f3860523e1014e29980530916011c1f0860d0a020ac43b9808f177e450c42f885b10ca0b242488843266620040128021084e0a8c22282c5042a08640fe823d0e26181493c47139fee41e43898f768ee745cc302917c8a03204c303860526010a8655e82a080a7014c1f0848b24ce1814923448f9112499a245c60d10c24fe48b2808f27ba0ac430a853309da450c42e885f10b62194245848f181e210c99987cb10021ad421393310546113c18e8321058a0b1c28081fd043208548f745018562090431f87730d4214043ac876ca7bb18349ee53c7823a4f1c0b753dd87c24f7493d540785e620daa02c3e509d9500e095812921b10f861f080292755500609592f2a7ff183493c53fda33e180c8d053f18c0649ea413d3451b490f86413860d07c12226301926887c30f840299265111214140949165011e0adc880488982524f8c9f8808f059214cc444530d8252435a430c12b24dd0f863e693f9011e112c1f08029025604a48cd90cf0a6621821f0c7cd27f2023c225930d084e20fc1f08afca6eb023c9ba93fb8a0a13aa9fcc05327e53f7e01480271fbd4fde05a87910fb94fd609591caa7e71834932530d95f61dd498653f1808e44029f7c08b1fa94fb6303860320394fae3069100a7d3183c7f653e78b6a07829f2c245262d4f8e8bf860322f94f860959162a7bf115c12280b4a7bb181c1f3405380a63c2a9e9c0870ee94f167ec802723294cd613788aaa64f01e41ea807e84530a5c3434053a75608a40128053262318347ff4e03a66a0a9244cc8c9118d222689b860327b908a63e6812900a618341148fff2202021c9b542298c1a18541148607111108a630686150452222693d91ef0c830ac46d2422991121f7430686150c06492c7ff910124f24c44043804705561dd4003882d0f1a091422b81ff0c82373470180b305061de411487e111314c4e0438770a6231f746d28203258b47c41228fe4a45702143b8517b8f2a03aa89cc1a70f761ffa785c60d2479398e1628e0a9c8b183493d4de98c1a45ea6d8c17f02cd365601e93d29ac318348e9405380a6209e09593b69043010c6b040538252014a409d2c50c064b0a1f3c60d2495014e3068052877f2e04184821280a7014c1ec93c51b62185423483bf241a12bc413826f111a4c9c14c93d682d30c8c78540539b2a1a5430a85ed102620842448de90b6244042f68043077e026429984ed10ba4c4c3ca8c0f07ce0fc4722808b038620c441980ef01d605ac0b491ff00a6133413d82c70aa621aa722c00b002245cc73183d117ce313428f83ae9b2b4c4427e80430c2a365489c85331c8a2174409922b22fe122404581c310654c466ca913900860efc00585330bda4b1441093109b2b0efc303924a905f010c98743bf9b2a0efc417483982524342417c60d07bf04a486d43bf9b2a00442f683df087e12241ec88390a66010c1df882ea7bb04a489c4d959b2a4f6e306918b825244026cac3d9107200a43e688318a66010c8c547cd8c1a45921efc3d91072010c3e683f107ee0fd430a83dd07be0efc0148d951062462e04582c89b2b00a46ca9164a1970aa41004d958016022c0e186bd0ed61d9c3d3936d106605a40758f6d02fe042c03d43bf87be0f741fa8043231604a48a390db0116070c419885d077e1d9a419c795181e36523e6c44507b220e4021860d0f9a00a46e68afb1052022c9a184ed0a6620c609490ca8f9b18341ec88392316118c23785ed002204a48a390db0116070c299883109121f34221483180860f9c418883326da1e9c6cac0ef114605aa41cd3c51b623924231846f002217b425784431b2a20e29d4c129222520e62f68011088613949d48838a74b14149d253d987ea3d72413c46308de17b4257882726394f5e1098b81061208ea9ead1af044646129e9c0471e714f169e28db0a7a304a488a4d718a0a35c26efc5051bbd437609490dca79f0ff411282f88c3701ec03c83f104320be230cc6410c4e4c9205cc61905f2373430d80b88f9b17b42158827115518860af933e8c33188430c93250f9a1902988c3d107e24c429e5c2e504294f1e09780d29c9300442f68db1104239229e2c0110bda39229e0c60d25254efe40088b8a77b183495b53bb808e14cc6154d7b87ee14146bd53b98c1a4baa6bdcd7b07894ede306926ea5cf183497353b58a0a4ec604787e8a75718348ce518b8c2a18348c54d95802217b46ca48279c4619c205cc0b9104d36562d98109020a388c6ca53a98c0638ae2f68e2b26cd20862348820902717b425a8812a74f12bc9d2c0110bda4e8e21f84451bad337e2578cde856f011c15b8e44989331244134e13852a095215ac2b51b62384c095803120e20aa41dc85ef07da0fbc27b84fb1f9a38fc1f884fd0a2a) (ReplayFast.packedGroup 6 0x114c70886950172417c0458087011e1864a06812b24c5417e2298e110172417c01f812b1d81417e15880290ee2369409591eca09f02e49f04fd18eee20046fe4e11817204ac7084f4d823a004498e810309660782777c08f24713b5e9f892789d4b183c92c44538256114a631d42924b51286047938e88a7318c752845309413b5625983ee88a702e42298ec18e3241fa752cea518c5128605c84a09d4b02e440592629c23014c92b4c6380a602e492b44a1a4e2180c93944538052112c63140b981723842121c60f2339044630791468173090c08884530172023c85484a09cb7014c8f444a180a6412c38c9152817302e4121811100a612840228e5b23dd128605c8505005204440298771000e0cdc3ff84a09cb70ad48fd871920d50ad628280290562376c3fb885b1dae001a05ccea50c06044422982b5011e02e215ac02902223a9430184531cb63b04029804505693b060888ea50c0647ca72dc1111d4a180c05cc0b91dde455a121c2431c2304448ce860f2305090e229808d007e044402980290eea1dc400387ff048614145dd84a18942376c30782b123f5128694e850b2429090e229808d007e00a475286030222090c02982b5a0c24e42121c24322fd04462298111056a023c8a042b582220ad4a11871920b10ad615a850502223a9422984a103864ecc20f9193063613942f785ed0646469438f8ed50e2e16c4297c5910ae912860889140856b044405c93fc84f738440d341119d4a180c22980530222023c0468089056a1c648af411184f6417c1f7848908a63744014827b0222417c5dd8777100237f41f784531d8200e401f8ea51e9a396c82784a109660f042268fd120e614bc1d7505f88a6044413d8ec1007200fc014805327f6216c4329333104620041e383c51bfa111422683f1001600448458f8b278e402a76bc4e902ca0a8a760c02900a61dd43b893b117761f743ff8dfd22dd09ee752860308a63b0476b905f1d4a180c13d4ed7a0be0444014803f066d0446752860308a614140888ec1811e45a2297c00b002204740dd847b01a50446a1885051d4a180c088827b8e324212088d4310a0613fc28280291d4a180c229803f0eea1dac43287b702223b5c8b881c304f50446014803f0ee250c428184ff0a0a36941578029007e1dac3db877510ca3a94301845322d23b040e184ed281e06842978110a0bf3a94301905ea16744e41534c4998920f1a856c60f24f13a9675280290172467a846c60f217d37466e893fa9d4b02e475294150e32420a837c08f20c31dd47eec84926753bbe30793e29d4b50542298e49811a00fc6a6c7750fdf212445043378eea2eea13dc4ed034e0684297833707da0fc413d8111889a111c0884663875e187e25883ee88a7187c229802910164662229c61f08a6202c331871920c1198e30f845310161c6405c84e52162423430190ad21662eec158877710020804151850b04320b1410a906e891f002c1178eee88a7187c331848f08a64582247c0b90a0a123a331c80b0c3f02e40298d4d0c3e00a401391c323923f743018e488c3f35340299255242e02e496f86030cc64e943f7921701724b7c3018663274a014c752805309960ac43ee87ff113e505c35182010a16187c90a52df80a64e9c853521780a61414a1480530172429c02992df0c1e508490b4d4d9a9a014ca19c029232d3536a1880531a9a457aa18c0530a0a5054a14c60324b9505605c805324b54e4690c92e18c1e4b829c5c61d0d454b460438fb6a30b453c854c60f22c93eae307929c856b0ad47d54ed18c1e4a82442c60f25a11fbe2578ed08cc7014c9d390a88c330ad47d74453a84a2eea097c60b253d02e609780b923250c76225942882df183c8c2412f88a600a422580b9063a0fec631800b0022198ca008b85107e00e441186191b9a08f412283f11eea3fd483b816f023a04bc06846638172456a30cc8231b9a2214999861888a7114c05c852b901648e2229c0b907f7014c91b4321a71615bc2b49390863b02e491e427b807e198a121c60f22ad02e6229844b286202e4121808f280250a41e08841108a000401480270a06183c3ca87b907de1224130c71920b2070c0d381a101d603bc18e8321036e09ec13087ef0f89090e8a080b908a6112c0148c630e32413205cd43108a6014ca0a919708965004422934309d6140c276852f0a561ee441f8823011e00a405c8dcd170a3a74122824307f6058408881a0a863114c225941922ca50a4a17c029233950b60d38163054d50ae3dc81a6a853500457ec3ed107e0fc457e4c63811a318a419c83324c94e2e221938b0881509e1bc8272a83b182c92f54178996369282fc05324b93a96257905e9a9b00fc3f4c08b0fd1132e9a284ea88a7505ca0e84cb2332114c419c60f23d5114e0298ea524aa114c38c907c88a700a401f808b038650943b88767105a36941f782af091220cc2298d4ca84b00fc98744cba82e132c405942380a6465a265d41d1016132a229c76b0f6e140c27f852f281e068422b84530221132e26580530c1e47a2265c63700a6132c83d94218bda4cd2265c029007e022c3b88da5055e0aac3f485030ed61edc9878865038618dc02985ed00223a6474e84cb091210fc22284ed034e02e457d875b0642090438d44cb8bda132c12f88aaa83f0c8c930541da4ca))) (q (q (ReplayFast.packedGroup 6 0x498c756927704ce1dc49b9917884cf3aac1568155007e30bc83f82671ffa113444184270ffe21143dc92dea2f304443b8876b181622dc3db93c69d7f023c9314d57864649da617c0391ef9224e099811124e10f7e9f081339016224c6ab8c2f002e02e400c86010d1e0ab40e283df1d7e000c0149179065a2af409951798052005c05c92229d7f4f8c00b80b9003218043449269002e02e400c86010d12055404783ed1a9a0fc4022803f265e45e42268ebf210a47cc1339002a65f005c911c0190c021a248d043df802e02e400c86010d121a3c1ef800300463e0c1968f87064604ca1efc01701720064300868927c649a41ef8f82a05f183c8174f9b8c1e3e6a099c50527f64ecc6bb8865026620045a18159054d46064008bba985f005c05c80190c021a3c344811125024a1454d8c2e9aaf355c3158029185d43764008fdc9aaf18cc4498d570c5643727a6c0451e9945e66df9400a1bb0ab486e811124cd4376088808f1a9a023c7ee87bd10024b7c1919284a0ab1edc3fe942c87bf023c1ef4c2f8222467a449c89300524502449c893055a202c6175053862a4dda617cc2f0e324372617c017017200643008689185e00fc38c905320aa394286ed161218f02349974e51a3020fba617cd4d0eea45e42828bba912718ac088916687bf224c61742ad9ca200a4a0181291ca2000c0138029002e02e400c92230c021a3c34482ad0052183c86d42ad8d8a431c86e850507be0c8c43684eb27660ab442f88650f6e20040d282a706d20b5c4078537085e3be29f8c8630a7d2a6e2828a9aa44704a491153858032005c3479384a7c730dc6ef50758c1e4402551c3970bbe0e7c1948aa29ca341d40949223002e02e400c86010d1204a488293e307da141472852238222488a9f1d3fb22094f1e383844d0d6e0692911c62b220546062448af8a2b30a549c45075825243fa5b7c61324812bf630992ee9027438c16891f489970a94151832322120b348fb4421905a21245b741118222108429544a1825243da088c12b1016132c93184cb27c2204c0888029094200fc76048139112132e57e811120ea204c26582d10a6a108422a8d710172202c8ac4839811600fc0e188390d79456600c80170c0249b43459268902710844058812a0eb108440591608997108457e84cb167f202c93544cb822200a405c8019002e1804344842109962cfc62b44cb8996108400b80b90032180434781110052456428282b107de4f8c436922307da12a409483f120ea43d41e2942510594566210801701720064300868918af202c93444cb802e02e400c86010d12044401484cb22d22cfe28282b107da0fc41e2867d167e20b2265c0170172006430086890d1e04448ac91810a0a0ac439184cb113e315a8c0c01701720064300868922d145668c0850527c6456257ed3c715f94f8e088802927a30ac47308bbaa78f108408880290c6618c438c881324da41f49d4c323274f022c01f81c328561af257ec4210c664582210c44b022200a41f7848915fa108282ac50520a9232646488d4a62704a4871530d804e4c4a90bc129227534ee094913090b304a487941119016044241cc7a702d509ee2cc885884c314d4164411184f602e400c8017022220e498690c70896023c9ee940907da0f0486e883f108a0fc428188230f721ff41e1802704c20c8c1ef88418c621b9a130c08f242e34ea088d14104f646642258111011e50241f683c1108220fc42283f10a061e5441187b90786000401383ef0912464c0478260a74b0c8c153539da6c604de0eb813711a94e463079264a677184c95251cd8a4a1b021efc12921c1044640581110c1e0f7a088d1cd022134ee15387ff108e34ec1f751cda39a183c8d751cd84f602e400c8017059a47349ee9409108a183c30987fd054e0c8c8ee8631181a180434591e0a39b183c8e650c78252431a98ec041181509ee13d886096df112c0478b6ea6031a4c9b452df834e057c153427b825602e400c8017280646b48a2860b101647549fa8719181a112c047906323ae070c191827b084d4726046907ea2ff023460543218c6a0c828b8c037261d44e6305916a9ba3182c8834d57802e02e400c8c0c8ee71c843b94abd864646923b9c2a90d8102e609480b88413023c2258c488173082405c805321f50826104915b041202e41f78d57041202e455e87732752180c9e883ef091237426abc4a726011dce10480b90ee6202c98047738ee600a418e4cf18c164aa23b9c209017220e219bc041271d082605c8773017244e40478cf122e200a415891c90a0a355c19b87dd0ffe369410082a3041245fa678d139017245c4014831d001600441f0860319e2440a8b8c0b922e1485e0d294070549485693a92058c1649ba8fdc2d91dd5472605c8888a2ff002c0088cf121c545c6005801119e2433a89cc80b0172002c0088cf121f942a6020930e817304ac05c508b859a243a830c60b2481417e307926ea09f04841974f4d859a301a229d1ff0c16481205cc0b908a6466a239c4732739397e30790b88c331114045800b00221862229c12b08a5123e30792a688a7114c05c923a84cf002c008811d1cbe123c7a68e8904ce0344708c1b9065d186606c81a90341114e229869500523844827905f008a142c3ff87710c1e022c043808f24ca503430c505fa09e) (ReplayFast.packedGroup 6 0x305c8414261912e22bc01f82611789225e93e8c17210120e6310815f112e2a6c29a82d10e3220e484446219066057c18e862106363b4c38c8ee3265e420a771c68f09ca18b430f8f0d0a5f14bc38b4ed3863a225c0fc83b3250a1c643158c7321124a2401f93b482bf057c5d6c3df24c92156345862d0c060c020afc71902be20cc0fc83b320fa18c46068ed3274d057e0af93a924d9057e83e8833065a13940e281f90766055408a8ed504d6078485b815f0106021c00d80311ff5057e191815f181205840b18c06906720cc42a8bad1ca747d430591ee975b20cc77188558c420c8c18d885523ee1a3c5d6850523e64a7ca128849281218c472991f0a53f1c6483448558c420c8c047804510aa30749d882a9109213f428294090c1e49fc93d8ed724f21a3c6ab4ed386361a3c272871f0e2e16442ba85d309623b4c71552238ba215d282ac34906490ad627382b5284a4ea4432884920aa18849fd94090636498492e925b0d1e1ccc845c62d0e2d30ae3998714856b4e1482a907b232e1884191926124b20c6c04782b524ba1a3c318826f185541566bd925498571c5c39988aa8c43023c3108c2b0ed6415435e4621811e18840d387b70ff6217c153816509d918860b086209af7202c273880b1af536c6045803f0ece303c27e81c3274e0aa414f8db09c1f0ff41128e0e9af7465c8458d7b011641ea6bdc6331af6422c92c82b5076a07e483d925d27521a2427793a724c20c6c38b86ad0db1422e3198d7b04d60554843c09504de12bca0581089dc706744494db19b62053a732c60f260d375629b81b69af7202c9c2415f88aa057c1644c17807e09825eec6111f092f1694393b524d52a6e945889724d5067629a8b3f0ffe2f149a8819c85ab4c64452419d808a0b540ce8260848f0ecc1234897811e0c8c7ee87bd10024b7c60e4855808a422a429c50505621a8c56f82a29097021c96f81689013022c0e182cd2165200e9df87068fd707e43d1c3b517b91c9e39993ac8cf3184492045d58c2249aa2e2c6110c1a49f2273d25f07e7182c92c42c78c22468a144c5312345045608a8631058e0a221d5c0291cc90a269118289059704a487d4289822a18c414482c78c1a005c00c80b9022a4704308927c8513005c00c80b9022a470414492230ee50a269e380b9022a488c1448841058e421c92e42c7a446497a144c1150172006400b91c084d70b841358b80848307a40f68166822b04543e68240849718448b54241a44604548af41c79baa305a08ac115038e183493f42098c224a2a0e3c1152446498208ac1151e1608220d1c63309dd045608a93db041104561208209064614cc276886510020a94023816910be22cc3db845505960b1c77185c50e0e0cfc08a82bd100620249b78537085e068c0e393628483082412593db0646184454d80290a66011c27684550b8a0b2442e885f10b6219416282c70596021c60787b711664ccc41188010d6a1c1c152833f042a086499282890e4e18fc12083eb1b9a20d427f83f30756068a144c33f0eaa1adc0d181c726c6233456681350e62161c273424b85120824125931285131854104424b86463b6c113c60d23dd05a601393d2822b14cc276885f11661edc22a82cb06463b8c2e28707022a000c0138169034a071c21793c326c5045629984ed10be22cc19187070e4a4d544328801054a0cfc2e28755008e183442e8c0f0d6a115416582c71db6377c2ea82c9183a20bc6bd83f3010e116c425885510a61bac3f087a30fd61c6c44b8265044e04541258679051108269118209246d1dce94f860b25390826911934d278e4ecc01492230172006400b812921f63b8c92f8eaf09de1a2492d863324aa5024104877310894ece9d993c7a446465a9d9d223153649729c2cea523d11dce27e87fd0d360a943b987069dc70b44771537385a214d441c534d864648da99ec53109d9488e2729222a65f50947ee50af8c1642ba728c5051ca1488e099852b244604cc8ad8fdd0e3241dc8c9802928494a86270841ca44704cc25052158c164a828c0c03f10b302343b841338266216490a4bc3978647528a3c61323452cfe29a8b3e9c930c241744b3fa68a13b242cce490c26392442c8045244600a4099914720de2cfa8a3c13322d5216672486131c9204cc1028859242d421e29a8505269a2bb275fc2990465210600c80171081392675f81550266044405c9147244639248f891f5102614d48c0845523e61b9c8fb415f82be05a2724c02902663ab472482d10a6a115441c90870e324222843c11101721c6484186e7210939267568029022202e494192870dce4a2c1918e4924d650349d390869c9300a47248719210d42de38c90b6a447451c75f81330e32468c82c8ad985a214d4276803f03862b628c0c0290a0a460457651479d7e04cc8a380290e32202c8b08e49209945e60468d4c8dcf006400b86e6971f2e3c8c7514ba346182c8ce5147a296182c8a34f4d8252433a373c62d0dcd3afe8c581330c1630ba756c0290a0a4f426abc7330d8130be09491069127183c93e4883864613ac99e933690b3183c305885887bf182c9354267806e41ba099c80b0266099c014919a855b070c0d3426787be04cc05c8893270a099c6ab8ebf055a3d348f642678172224c9c283df0266355c75f813307be224c05c93852336)) (q (ReplayFast.packedGroup 6 0x132c8f58de50ade47b41f583ae899707e48a79183075617f42f982a906421b0439991f10896023c213883f1046132a1f5c5d3009e139454d85748643013c1d581f91d02460c2f980130bf213f42c685270a3614848f391ed005213ac6eb885b10ca111441183c507e20c848f887330cd219841f591eb089a3f941288575009e07e48f285fd002e17e42d98717229e4dfc0af817d21c50fae9d1856f07d50c860fc91830052013c74080130896115c76991eb1fca16c419083af229e47a424e882f20d114760fc9183001a17cc00985f9047a036433492c4809f147453c804f09fa07e41d591830a4e146c8f391ed005213ac42d8823078a07e430e91ee809f07e400985f9009e11048f585fd075617cc28e86b9001a0f5c8f38663089647c439991f70f96479228ec04f1496204c1d586b103f2003402785f30a3a0f5c8f38e4f0aba004c2fc844123d63a04226844b1fca47c433084df0826187c1d781bb0b41204e0fc85fd0a3a003402785f307ae479c00985f9088247ac1d591e50d82198c22591f10e6647dc3e5d14f065a20a2331c04f149514760278a4b07561abc727855d03f2004c2fc804f088247ac74085f30a4a149c8f3844b23e2198426f866308250fae26a83ae809f07e474085fd002e111427d91ed009e1f2c8fa84810a3a47ac1f58f0d10263b8c1d74f0d83f217f400b84fb23da1f2c24091e50bf205f40bb830b05d20dcc38f932e90530c8c511481383f216d40ec83ef20d247a4248853114a90fae1d5801703f2279c1f591ee8a3b004c2fc84431e1207e42fe801709f647b43e58481009e11141d58e8123de20a440983eb802e07e41f581791ad2063c1f6930723d10fae35283ab03f247942fe80170be60b1415187ff10560fac35f830705d206341bd817687d70eac0fc918309fa14741f548299052279e37a8561110305e40bb885386f60ba2414c3af19ae16d40be481389560eba3e5c1f9075617f436c86ef009e3a041138e4f23d2136433146a5875617f42f982a90a421afa30bc56106321bf21f5c3eb23cd12060fc90e323ca47d417688130a6a28221f1c22723d1013e1d586950afe16742ca859b26260f8c4a48a7b068a013c31b8481013206dc29b88c50e5a1c0430b86a3865a288a30bc1f923ca0c8c8a7404f8b2a167400b800d03f217f427d91ed2626479c0a5859b14f625242f983ab0d820aa48f284450d2a460c2fc86170d6e057c871818b1ec2013c152831b064622048fb404f80521ffc3fb882b261a4ccc6e6804f0401132e6e683f11c9d0f8e2ec85cf03f23a048c1846b08da1f2a1d5ce4f07e207e48c191f323ca0ac41f191e70052132c8f6850507560f14416882910021fb442986a289971a940fc918307c6479c0148e4f07e23c348f991e505623a042fe801709ee13ec28a851109fa050c1d78055078a16cc4168177229e200426546a583f2460c1f191e70052393c1f891f323ca0ac42fe89eb0d4a13f41e288290fda1a8c37189f70db21b248fa485383f2460c8f282b10bfa214c15186cd23e91a960fc91e523060ac42fe801709ee279c28291ec87c71a9498a81f923ca005c7278f0d230647cc158800d264a27ac0a8814f0abe1aac1f789e507c647a2992c6a5262a4c4c0fc80170bfa13dc8f6934d05860c1c1898311264a05e436e90e30a6a47d29a6c00d0be60f5c7278f0d03f23a048f291830bfa005c00985f9069e0d441a983470296157c1d7871723ee07148a7867b08d20c8c8f88fe5048a26a298ac1f90bfa47948c191f3056217e44f6931505860d4c1a3871d265f288c8a7832323ed4c560fc91e50bfa005c1838313062205e498a8a0aa64b07e48f285fd002e0c1c1898311141205e498ac6dd10254c4e0fc800d0be60f5c8c18785116211d43e5cfe504ae47c412289ba8d4b148c72785571e1a07e474083af0d4a10246d846a59c9e0f240fc91e5230647cc15885fd1ec2008435287f726260b143e586e110251f2e00b817d02f216cc0a189ec8d4b13f40fc918323e64794158800d0be6004c2fc93330f96080c352823d0e4219a48f8863f048a27847f2814501b14c4e0fc91e51586460a983c1f9230608d47b083f9044a261296fc9dd13ca0f6c4f550b78b6a0eba786c1f91dc747bc0fc860d1f9a47a2769c00d0be607e400985f9088a0f4c8f3843f089647aa113c1f9044d393e0fc83ed1b63089c8f44d7b88d20f4a613c1f90035225e3078896982f1c8c92d479b86d21e6a3ccc5a70f31179e3aa85e697cf07e42774bc5876a393a386c12b0e191ade3ab86b68dcf180c373467b8c5e19ea323c68d0c8d2a6e3198be6912f45940afc15f0c1a50bc310815f27764992310c15f0c1a50bc0af8621022a225c0048083012a4dac15b919d21021f743ff8db118f1225e0af862103f20ed40238533022a006c613816900623ffa310c15f0c1a057c15ac61523dd057e44b82b50c4207e40af80230052009c00e8003022a3f647a9883920b2070c8ce91991ce207e41d983b90c163f741f691a30f7a1034205861f034e0ebc18d8abd0c624704771868f0c121cd438b4897856a0ecc0af801d022a18840fc801b0052009c0498fd890730ecc98a48338c1e3ffa310c15f0052460c0af802904850ad6a19815e84c33d9c3078f9882bf35ec15a883302be023c18e862110721c6413088552506) (q (ReplayFast.packedGroup 6 0x79c1208e390d6a1f940028ea9023e3b140c582d90292067c0a785210b3205dc3d285311d320fb41f7840b216d1e960f6892309d2309c42f87b70f4923661f68e9885b30b1474680051d52047c7628e6f05b2381c01282a905461ffc415934509d214c474c83ed05de0fc41e28e9290b707b40f781e91522236477d81e30b662a5a16cc6b5033e090471c81ed03d6079c0f787e505b20b7c094818b0f2601e4547822d1c211f9608f8ec50c2639fa16ec1ed03d607a44818905158202dc32f414586f6392208fc6b5033e090471c81ed03ce07bc16282e505ba0b8c7468e7f0252062c737811f028a38740208793152a1f942938a9a8f2704843c982c1065d1f960f681ef11ae01ec03c88d90fca020c6308e54828b062c0f681ef023a024446b88d90cbd047e0f38e7f031639bc0f681eb03de381c012885b05520b04151832f0ffe220470e811f152a05145474881808248aa42dc1e70252062c7378e7f03da07a40a785250a42216c7588233044201fc03c8ac909c20f540ec83ae90b704a40c5839d0fe51aae1aa832f05261aaa35ac24100961ad20cfc2410096067c35ac009001a003c42d419f848238e40cf84fd0252062c0a7814b060e0d44161419f9d7a3a340cf86b48f272f3c82746b5858a3a340028ea9268e0a8a355c29500f109060028ea9058a1ad4355808315263a4c00a80130d6a00b40f581ef11020904022803f1cfe38743f58efb1d42381c22684270f2602c2120caa70481220654988811d252b3e72a815f1d192a4e17789008d6b045474986b505de3a6235ac6b50a664d42355c6ab03f2091c480ce991197183475846ab858a39fc3558ebd1d1a01141208c0f0ff2142c73746ab858a39fc0228241181e1fe435582a905463a32355c0051d5200b474686ab02a2149c749815f1ca9217630a8e988d570b140028ea91cfe01141208c0f10ba1aac1628e7f008a090460787f9054e0c6c72a832311963b2a355c02d09d613b427e8533029e3a640ca8fcd0d560fba002ce8d000a39bc1588ebd10f31a3428d87968f4b07ac0f48083034239520eec60f1cfd067e1588e6e800b0b1474681dd076e07b40f581e905461ffc3dd88791d96240471c87a51caa00140cf490183da07ac0f4818b1222197c0418e55033f0c8c0cf4879858a3a34016812b03ba0edc0f681ef03d221e471c818b122205245678a930cbe03c405b8de5012d21e615187ff0f7607b40f581e90f4a395400281a083bb04ac1548e8d076e07ac0f781e9058a39540ee813b12020684043808b10f2381c70e811d11b524063db87fb054507767468e5502560aa41db81ed03d607a416281dd120221e415187ff0f7606820eece5502560edc162814506a213d42c981dd17560dec2d984f703c209342fe80930cbd2eae0f681eb03de07a40258903152221e477d80b70342387442d87b5007e303c0b34a9b80523a4a440c0291cdd21e6043808b1c0e3bec70e485b9c72197c6f9446d81264e0c1d7846d2681204e1839096902309b472347a585461e940b347f38292053c2cc81be8f9735bc5f542ad81160ab2215c58f085615e2352c53502d74d440b5466382064f9c083451d8666147230ec81111a9147617d8752890316d407c93c887d71fcc46a43e5853a048a1f1c37905220cba1d5c55d0ded0c862588670844f4d5c6c8843082cb1a3428b84f6813f18c438a409b83f20f8c7e6804f81360eac0fc804f0a4e479a027c09f03f2460c014816503f2013c04f85b107de47a41f591e50ada15ac8fb832d229e47ac0478323054a288450e87ff07ca1dc20b2c1f9230600a402785b1013613f400985f923da0c849d181c4813f013c04d858d075607e47408521075d026e30e83eb009e07e474091e5230617f400b800d0be6004c27b91ed0902204c331822723d23f341f683af0d560fc420187850b2214748f3802910f2080c3ee882b268a0f0c276841d031601cc87180d302ca3f9498b809b013e236a331c1f90f9512060fc91e5002e17f427b91ed07d6013c33185b10b660fbc0bb91e921c6120429986e109da0b145d5466383f23a0430e804f002e00340a58593075e17f427b80130bf2393c20184d3087e15d230ec5fd002e13dc0fc91ed075617cc00680170bfa132c15f861d0db2005c0fc8481031a220230ec3ab0bfa005c0fc86ef13ce13dc30e44cb917a1afa1f5c3ab002e003415483eb0d4a148445e43eb8cc6216c0fc82a9009e3a0400b800d002617e41f58403087e134c1d786ab189a05421f5c66310b607e426591e707d647dc8f282a9009e0eac74085fd002e00342f9914f065a0c8c50b8a9b0d82054450f8591070a0eec1d7846114352a6e2c6851b0aed198e0fc83eb23ee013c8f285d10b62198c1f7914f065a47a41918a21142e0f6c50e485b90260fac02783ab10b6163428d857290b70fac154804f075617f42f986c10b2215e2417c08910531134213481383f2013c2d887cb87de36c2331c04f0b620fbc2e984cb0825187624091ec899707e41f582a9009e0eac74085fd002e00342f985f90b7e149c35f86c102a20f5c2ae8385080619542d8867087d707e4154804f07563a042fe8017001a17cc19086bf029e15841f591e717ae0f5c20185b107de0f8a1f5c1f9075617f42f982a906421b0435f800d002e053c2b08737009e16440a88e8103ba) (ReplayFast.packedGroup 6 0x55e551804701763a542228775105a38d475940cd9cae022c70f80c1019a021c7044141806211b2060ce950282030401480231bd903060a085df0bd202ec23f8e9500620304048815703ea07cc008814b09fa020c2228b9482af2fac55141418bd207dc2ef80bb08fe00ac0fa8e95154e01ec008807904320fc40f98e8502960aa427e867d1ce1033625785dc81773a5405d8029004e033470281f703e60c02066c0bb004e00740fb81f302822f7a05dcaa3073e0ea40e6809904ba02ec0e1825302ad02ee12e81cd019a02ec2b8848308ba002427e8085154600fc3ba882d03ee07d41e283f100f621a22b8c0bb1546097401f81cd010a0e941cf83a9072e31642b88aa30a66202c72e4571872e0e7c1d283a90592316212ec25d1cad07c629981f084bb033405d8aa304ba02542b88e290c42388212ec0cd0176120c12e8b7f1c51097605d80cd0c6a10fc25380bb154609742998b7f1c4909760e6808715463a6c0f8c0470591073670480bb01263a7c060416985524ca20abc157153d02ee05d8e5682af07dc0f881f302ae2e0c0518aa082af07dc0f881f3015a029c54c40bb81762f2c0b48849010e20a475140d78c061c9a05dcaa3008a3a0405d81cd154600e46fa8009017607dc0fa807b0e3239ca05dcaa3007e00e40238045019a07dc0fa8e191c4a379c7138e1702ae002403c807b04320fc405d8e2f10aa035c700844d1b9a20b454d87772195035e008800901ad02ee551803f0072379c0fa81f7001201e410c8e17008e389471380bb1795055e551803f008a386401c8de71c2e011c71280cd073e0ea40fa8a951c0211345fc885504ba38bc1228b0702ae2a7a5fcc39f005a4d7454d40bb848a02ec2104beb807200fc6f34bdf805238125e5c1f703e60c047044b7f812a392a54fc1f703e207cc5ef8b7f014a2a7a5d5c02d02952a4e0168c26819b07dc0f980cd152638240498eba95273a3c0668aa303ee07c474a8ecd1cae009c19193a71526387a054c0a90ee12b560218770954f00ac5538a94959318b41d893789583180c6c94a3f825628fa54dc5e503e6177c0fa8a9b02992a9e17c93829547257471d4a9b8a5204ac7424a978ef6018a54ac1f703e600ac069490580520802098c6050cd103060fb81f32706030406940d783ee07cc06b80d3012604c22b8c39f072e15c44824a93812a3a2a180c30101ad2a3e0099368947f07cc0fa85191b9d28ce233825892c7008410f931a92bf4cc401080da89e3248c5e284f092bb04a40f881f502ed248e2eb8aa2922b303406648bd917a35140ad8bf8917b05740ac8c108ef71e1c3b3461b9d8e182c75944f18bae177c278430183ee07cc1cf83a904aa094c30d830102620ec4302803301a6004c3bd430183ee07cc0088ee68263186c1d4839f04a609540fb81f302620c040698013002a1dee066862d122a1802278c57509e11936006800f0c010c061d4839f0062094a098c61b07520e7c129809903ee07cc75d8e95047a07cc0fa80090c9a39c40a58eb303ee07d427e830102621f7403d882b063e37d232ec0372632229a098c5e503ee17a40fa83f1083a3b24098464d87520e7c00482550c063a540fb81f5004600a46f680790ef63a12180c301040503362eb85df0af2033230dc2f9073e0ea412a825308f23a5216ac03b05a90c061548e84813f1a3c04f42f9873e0ea4060825281c3017454a40cd9d2e0132060c0c1019a0384222839f07520954237864d0cba0be2070c3b9047a11142f485df083e11f423f86370c9a197432c80cd018222f40708e70839b07dc0f881cc81c30c0404c81f703e2248c30d80e1039b09bc08140e18bd20ee42f28415083e175c0fb81f109723adc4b188ef147e28cc07081cc92472f2c20f8914922f00f498f49158bae177c2788cd90bae177c2ba44f1873e0e5c482430183f20ecc180801b022a3aac1cf839709e122f62ef85e90772107c23f80cd088a39c411e83a5073e0ea41cb88bd1d0637d476183fd1d6522f611e861a85f308f473c861b1cf20e7c1cb88bd03f20be41d983010036045477a84f189e22416192804c85f337ec77683f705f2089477b461b83ee07d430d48bd9bf639e47438ec307fa3bda456c18d0a42052a42fc8471141216e28f88b11dfa0eba28fc51f0a460eba3f2c55911791f862268c488f4b156427b47938ab613da3c8ceaf0d0d1b0e0f4815905ee3a9c0c046b586f605e49e446ab82f207822ddc2f3053e0aea24bc5a70e061d342e0872c88030f6c20043ff87b6125a1c6c5cb071a0e0c2dd83ff19c21d3a21ec02d0fe5102e3f088ac87cb07e417342dd922a245c00d42d989ba11fa120c29504a5079e460939f0579067e4ae895f0035047e27a84f30d221b0a058c0c5087902be27183e4800b090471c818b048238e40cf800509fa04a40f681eb03de07a4162802d029e0aa47378e8d05461ffc3c8811f12062414548801b05ba020c7038025016202bc222823d048a3ae4301822b1d260eec2268ad51d421384317809507ca199208fc2c5033e001427e82411c7204a4016814f1d1a0aa415187ff105639bc16083070296079c1bd86ab065e047c74980291b8a086403f807907e21e4c14e83c31c0e111422b844d1d723a84301862f0cc9047e016814b0c0e0f5c0f681ef0b3a32fc06388d710b500161208e390252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45a4282872322e90d7e2ed85d90b9e15fc0f081e301f2062c1f78a5714d610543ad8a3a84631d5c2e781f905ce23ec051827f2006159c0cc896b03c2062c0b88231141626541af82f51069159e7e985051fa90b9e0f585db0b9e15fc0fc8127031601c417381e1132a282c4b5827d06be0bd40cc838f0a6e06ca039c0df013a003400b814b06220b0c1a383030286004c06c80730ace1a5c33a80ad048a293c8d08723234919d633a90068d2f28a431f8a1a8ceb3fd41918fce8afb1c8c801456780e617e42f98143060619a4006809d002e052c18882c3073a176c4d789c10c721a1c4df445b935e029422b845111c6048c5bf924680e717e42f98143060619a4006801301b2037c04e801702960c44161839d0bb6116c4d789b520020294471812700e626ac1dd924c88b717e42f98143060619a4006801301b2027406f801702960c441618347073a0e442ec81f908b6286c50f80ad207640748098ff10d2e141437d90351b1e0b9c7e582cd13f5116e2ed85cf2002028c05688f1024e0d8c0c5819903c2259206fc09d001a005c0a5831105860d1c198839d07220c0c0a185f3002617e44998949129a251449c858f0f0a1d5c06c8669128217a422d80df06c5116e00685f30f0a159c2b486df20764074282903486c715348a440df9282003400b814b06c619d449e80df0dbe40f4191901286c74b2c191929481bf107c4a0857f03f217e4374893104fa1cac49781e906c6037c0c5807305ce236c49b84c9014e0bd422d881d0ec5037e49785db0bb207e4093841511b615f405382731f7a037c49a472b8bb617642e781e103c6062c72c84148d2f28a45138697143d0c0e04e8017001a0d4c2cf830326b60b0a181c5910b36027400b859f06a6050c2bf800d0d2a1ac439a82bf0606052a33ac945077625022a6cfcf048a459a181c9bb14f2298c52589490682153405681eb036e1f0c29b8d8b103214341dd8a3b06060c9c33a8a2286071d641ae83950dd2265413e8303071d1ba603b93cc8ceb07e40fa82750cea0c0c4ca8077046919d63ac81f9071e1ba41af86c505d2282a30dc0a3014a26ba0a1c61b0286166c2cf873d0e55186e1a7809d002e00349d083a306221f6412944cf872e094a0d7c5f90ce9050e0d781430b3a0a562c7894882870d3c04e85f30d2a050c2bf8017001a004c1eb82410376186c069814b128a250431b8295099e24f20d7c34f013a17cc34a81430afe005c00680130352052c0d78a7b14ce163c3c28a4f0482186c0698637052a290c267c54b077606d42868819109d0a562ed85d900e61072120c5f30bf21d7c12b41af8352050c2e786b7085e18dc3e2825727121df430d8395052a0a2c14b858f11f6274c53b81af01ba037c0f1896a82870d3c2bf85f30bf2026412b824104a618dc13a83a3052e0b0c34a873d0cc216742c7894914ee29ec47d8345099e1cc46bf88c2813b17cc2fc85950b2e050c04c809d04ae0d3c3afc661052e094a0a1c75f0a4a050a3bbc32505b91d7e2cc85950c6e0274395c61b04ad050e0a1858d0b32165c2ca85f90be61cac33493a107260bc41898307129229e449285550ebe29ea3b0c3250e391d7e2e7842f0f862bd40c2815503c2282c0ac896a8e5716642ca90010c37003400980d322b2036204ec09d0b1a26ea1e0c45708a2491a04ec00d002616642ca80d90b1a165c2fc8c4d09fa0aa42ed85cf0afe149402685150286186c2f4872b013a02b4122809b2332465430a83c1232d1cae7ec834101363fec7fe8ff71fea400c2258a531ae2246c10e821f0a922aba30dc5f90be619a4006801301b2186c4a08727a0021b7e933844d2499186e2fc85f30cd2003400980d90c351ace05690008c4315243d9461ba00202b452545e9929a18fc4a045e59eda3e8c1678f8c8bbf07e40028def1cda088c6f5443d87de3f342d881f6817b0044004818b029202f41aa843c8bbb005454745d7802e014c300406f85ca0ecc0fc83ed042a006c0378e3f0aba1b7a2b8c129031605da28fc22d045e07d2278cfa11eba0ac47c644878d1e22fa241c4f7197a13ea187c39b061e1fca240c5b501f2135c24081e3072a0dec5c4812488e70b1c8cb446d9406281400d4439811a124444d440389a6137c9b343e3945a28bc30043af8bde07342bd404d809a147a1d4c04d07c50e96026885a873f01344094397809a11ca1c5c04d1d110cbe026875e865301346ec4301809a1caa02ac04d00a90be6026840284bb01343b041f7809a0eba0fac04d065d07ce77085051891073602683ef0b623f3427b9071177904fe17282150dba0c5c359813e82af36ec6de87031aed05061f88bd6819b0ec43038be6818318b46c3404d809a186a05dc4910871013605d85e50bae177c0608607009a033402982270af2202c74d404d873e177c05d80c10c0a181c3a38397009a027c19440cd817603041d2839f0c0e0b0c05d80351d09030605d8a3f12ba0e941cb80c105ce10c449140c181760ec40fc84f10d22180431980bb076207e448a40bb81760fc41f68156817703040ab838b154602ec01f8e1e8177030405d814108de033474a844515f600a40138e0482833a5406085df0bd202ec24385e505f2175c0a04157818202ec74a82f90bd2177c0ab8487012600c49c141579d36033406080bb08de3a540ab80271c19) (ReplayFast.packedGroup 6 0xf6c4a144c787de106a182c6f10dea003418b8313061a0c6403c807f09c215fc35784c7060a15f62938412860b01cc006807f00f213840fb804b002e0e8c2e781490352176c4bb89c9121a275c3ab833f07de16d4259830512aa15f41b4827d0d85176e1f785b11416265453f892500ea29aa263c073001a01fc03c84e103ee012c17889db122225e44fa84c70826173c4e389eb00ea27da2e7c719170d131e3ab891103da276c2d1804b002e07e41e484090a2e27842c3817913d605742a4818715ea16843e08207097a131c4e389e50cde27c22d0d0e721e614c4875457f8632003400b8313029d15f64d180c5126915a60fd88368acf07e472445378b5216bc53a45158c1e4aba288c5f90ced13e640b867086af17f400b835688eb224c04d445b8bfa005c20ac51109ed0f0630a925e86c7185404d43578aae13da1a0c49f03ed0c4600b81f902ee326c0be42e78bfa005c27b42b383f243cc307913a848307e40258057048109460fc804b043e090611a8978847f215c24a423183f208d2114c9991336188c4c2421ba12207da0e3ca5b07b6290206cc6b503c501ce03980d883772af451140738bf201cc2cb858d0bfa08c206cc5f900e6165c2c680d90bfa1c7451181bb23260c8c8a0407380e6005c00683110bfa01cc2f986c101b2005c00680130bf2468410d8151037a16742c9914104820f5c22084f90cd246548cc919b27ba467a0ddd1b5157a453206cc0d9038d050e1ca832481b306ec0a1863700e600342f980130bf2166c2c8859701b2278422083d704ae269412282e6838f06ec0398017001a071c11f89e0838f01cc0dd89f5028618dc2ed86390c7e27c411489a483770c0c0a180730bfa17cc15882b3068209440e386c1043606ec80141c785660c0c15881430bb6173c27e804d0a4a145492792730052071a0d9c76503650d060398017001a0d02159c073002e003415983418b2e0c462cf815085670c0c1588073002e003400985f904a20acc62684410b260542159c0730bfa17cc8e6926884a301cc00b800d047f16742ca8150843701cc00b800d1d2106ee31b824508a23bfa06cc00d0026167c06c80d306ae384a0a1c0730bb6173c00b800d002617e411f81bb189a16542cb85990b1a1494026814906220ac491f9239246a17e42f986690cc20a5c15982b10136252453d8a4b0d32113453c8ff50b9a0c6412889952702086c0a14311a4d2493c525844d12921adc53d430390de026a0ddc23f00e617f400b800d0be617e40a881bb037a16742cf82410d8219a417ad23f05624a0211fc073002e00342f980130bf208fc0a881bb037a16742c9859f048227841eb84410cd21c9a14ad23524a60c8c8ae423f80e616344f6421d8692094a106c3570cae054e14b825482870d7441a40dfa84e274a04ec21f04423dfa039c5fd0606054c2fc80730b1e1c52039c1530b1e29fc14a81530b1e0cb40398703144501ce0a1829506861d5c10680df02a6163c19685fd060602742f980730d720c4c34a857f0e5a231c51181f906ca026c76591a5047e1c6c4a4821d0146265475f88fa852b0c0c0a9858f14f508360a9858f060629ec10680df052a054a106c20d02a6163c17a870314fd0bd60a9858f0d4508360a1834300e61a542bf82f48287054c2c781431375054e06f8303028602742ed800d0be6004c2fc83d70b4203643348153041a26bc4e0893313520c4405288e3068218e44df829d08b50d061a0835fa47e4a141919166868315a41e086de8623050c181820d1382037c499834502a626a4006801301b201cc34a857f0cea1c0417ac5c91baa2312106c1530bf217cc0a183030cd2003400980df01b202742d083d7041a25345278a29015a400417385690ce90b9e1888ff6841b0c0c06f800d0026050c06c85f90be619a40a985fd0bf21c5c106863f250a0b9c359894e85cf18fc38186b31271083650d8a510e064a1480382452349054e196834702860c0c06f80730d2a1c04192837702a6270449989c312a6172445d936f0795054e1a38303013a037c2d0832506ea0e541ae937f0ad21c0400680170be6052c2fc81430cd2004c06c83d70bb60b9c10686df1282293c50089d103d60d040a9861b0eae09dc46388f10e36049c17a8071131108362f480ad0136280410689d085cf0d1c181809d01be1684192837706ba15a438085f300e60c6c2fc81430cd2003400980d90d2a0aa42bf82e70bd20d040db87bf0a6e4dbc462835f0b92293a1afc63f151625c42d7874e85cf07e41b190131fe240c430a82a521ba40a206fc303013a050c2ce85930376037a118c7150659037e53d85f90be619a40098441001a0f5c4dd82e701bd01ce1818143013a17cc2fc807306a216742c981bb058619a41c98325137617e42fe871d0be600341eb823114f5037e80080df14f50c462258ffa846317e4009844104620b9e06f86df1495037e31f8a4a80e70c0c04e85fd002e00342fc814b06220b0c1a3871701be0274006801702960c44161834706620e741c88303028617cc039878511620f3423a8a7b1376288c3ab82e711f6028c118d0010afa401a039c0df03d60274006801702960c44161834706620e741c88303028617642e7857f0bfa004c03988670b1e29ec4dd8a6314461d5c1188099072e03440db87c906be25ac0cc916322da)) (q (ReplayFast.packedGroup 6 0x4961d1830500960494120825103f20c5c186831907360e4c11b83270b9e01742ed829f0ec5173e00b800d00260e6c1c9872b12250906025830504a201cc189831907462444120805d11ca2774092855d03ee0c9e2ae8ed508350c16128831306320c1419389110482017447284e113b90c1618c8313062e100c1828911061a276c128801702f227ac0ae863e89672e1c06e866a8807003403c84e100fd0c9e2e784e106320c3418b82510966005c00681f900260e6c1c9823708060a7c19388e900ae0b722e7c319061a0c5c12884b303f20e6c1c98237053e173c02e872d142e138c9b383268b9f005c006801312320b7402d832711ae138c9b34553923a017451844b39226176c02b84e111cd0c160fc80cf050e094427882211ea50a1e7b18f6f05623d42128c0cf050e1bdc1288313062e25e4067800d061a0c642ae807f06090d9e89790d705624432182c907002e05e431c8f331e720ac47a1425184a2033c37b8287861a09862fe86e084a3012c18b8319120e005c00685f3061a15742ac81790c7226141f68bd704c20fdc1fc911e819f01cc00b8317061a0c6437a86f1019e1acc128897d120e0a1c18281f70b6a05d42f489930da6441a182c4d709a6238415ec05913090a1e18b831904a2241c35980cf060a1bc437a8073061a0af40fb84bb09ae0a1c269855313090af6483897d002e16d40ba85e913261b4c7a2428784a20c5c4708319120e033c18282f107360e8c26a84d113320a1c2e789891332238400685f3002617e406a89750cca029c31e8f1e84a31acc06783050de21bd434a831706260c3418c82f107460e4c12884b3057a0d9a3b0c72d11ce27f450782830aa6189c7ae81fb134e173e435809904a50af626b84d30e5a1a642f9800d09a20f4c26a85d3002e07e47e681790b9e18fc15785e903ca04043618a090a920af2361c2d1059a3dc2259c073002e07dc2da81750966244c481892102c61792259c07303ee16d42f485e50c7e015c2ed88e7083612cc092463f83f21b0c7a045e583f218fc2f286c39e66088479a463f83f208dc31f90cd044a43b231fc21f0c7d0946039801703f2276c48886c303ee16d40ba87cb13d61b4c87990df04a23d12361c4d709a6135439689dd0d8627c2359c0cf060a1bc437a8317061a0c644cf86b300e617f400b81f903ee16c42da892d142605d427d85e914ea12c420d85a1148e017434c82cf1e891ace06784d307da1aca361c6270bc91ace182830d062e1bc4067899f09ae134c1b3872d0d3217cc00684d107a607e42e78a4714261d6c2f245cf83f23d7c7a88759059e27f21b3c0cf09a2135c25d83190b9e246a15ec72d03121eac3d7880711220af41b389fd0ef2283a1b3c72d03f217943ad822111da27346f883670f0118fe11182cf23b508de9ea821f044a47fa067c017001a0c4c18c839b07461acc11b88d7123a130c2e7891b0c7e242c12980cf02911ad602d89188c7f0c6411b86b3123a235c26185cf12360c5c483831312220c3448983050de21bd42fe85f303f207ec31f86c1271a0fa448c805b0d6a1b0a31fc3190626005c006863e8b9f0c6418b89070626244418689130d2a005c00685cf0c7f1abc0a745cf91ae0a0c0f782f107360e8c4958757067e161c2e7890b04aa094c31b80990e62230c463877d0e36045c1b380dd170e24322e7c445001a17cc00985f9047a07ec053863f01aa19a47f04237846e1acc18286f5002e00342f980130bf20c4c18c839b0746053c29386af083a136426f866104aa03543f94237801a17cc11b85ce8e4f08847aa45e583f2179236fc7270eb21d6c36f8f6c8eb708847b283f51ecd1d667ac93d91ead1a6634c8f548b9f07b435983050de21bd434a8017001a0c5c189830d06320bc41cd8393029e146c35785cf0eb21cb43ad89fd13ba290c476875705061d843b1c325142d1d865e4829f0d311d6e3968073002e00340a4814f07d217f42fc85530e4e0c940df80990eb61c743b088e9143a130c3d6476181361d7c7a982211e9d1d7e1918f868eb701cc0fb84fd0bfa005c0fc85f90b6605e42f487171e8e3d1479f8f3111063cd23acc97d12f226144ce88e10aa60cfc02c81890f56201c2dd83251301173e00b800d029e146c1f485d302f21aac2f485cf1e6e1cb44c6898507b6264a396c05700ba23b2359c3050de21bd400b800d062e0c4c186831907360e8c1c9814f0292146c29386af25420fa439687590ba6138c26e83e90bf217cc33082550d6617f42fc87610bf2004c21f80730ae91d6695085fd0bf2049c06283250e2e1aca396c9131222241c00b800d00260fa448c87270e570a7c3bb47278d86121434c46fb8bfa005c27d46b3864e1acc4ed897913ba01747a986990136088436fc2cf1f451a660fc86988d671acc4be898513020a7c2428f891f160fd47c64485890a0fe41fe928c8d873d548d483f9235d1ace0fc86b3135227ec50b81fb00ba3d5435acf5f059e3d42359c1f90d66176c02e829f135607ec9ea46b383f23d4c0fd89a7053e1a667b182211f191a5e4bb81fb1345176e4be805d13f909860fc85db0c720174130463992fa05744c9462393660f6c4dc45cf8bd2176c2e745e98bd228240ac89688bd3056c0ae895a8bb7446489283fd1e79173e0fc88bd130a28dc2d090d5043e3cf22bfc93d128e) (ReplayFast.packedGroup 6 0x1e8e2d3875506d61b4c7748ad68f171ab425d83a30df11ac63a187450d4e2b02324c59b0c921d12161c3130d620b0a3c4c3710e99117e22f81f6882f3de41dc8f53013607e47bf8235082e08841fa89848a471a2c3018d5689970104793440b876e4d5c6c9840b08611266345862d1855120624c8ae2881717cc2f885ef0bda1e946f141a1868e3bcc0d681a086833e143058f7e8547112c6df842683bb18cc84341a19cf607d20b3c60f1efd03ee5eb80ed8bde1e5a033c1eb03d2068202fc05f120101862f980530035017e02f8e9303da07a40308e3907da10242038eb11be600e403387890f164db43d38167058a077471c8df3007207b40f781e907de08545c0848904be03ec0768e1d0202414c548406989620d02030c12900c1019e0f681ef07e2102c033406180be3a4c0f681ef00c205e40bb8eb1058a00146f98bd507da0fc420383ef0b6a3a340fb82a30f16019c1128e6e80cf01a400080668547017c74987fd05460aa4075c0350a46053a030ce5500be3a4c0f781e9006a062c265806103f239bc6f7823512a2238424083ee80c337cc02f8e930762006c041817d01d6381c0308e1d01fa0fba030c01f03da07bc0f48037100e1d9c244878707d20fc403040eb810607ac0f781e9012203aa265c18b1be6017c74980351caa0ec40f581ef03d205c475884cb0036020c3d180eb9c3a00dc0d087b50f2a227407547a383d607a43d18ea103421ee442288a0899707a40fc85df046a254202fc8bd1be6008c08a81ed03de017c04d88cb1d320ecc1f683ef07e2122426580690f124db442187d71c3a503475085e31ca91f5e0f781e9006e201c0758e0701062bca265cdf30817102c73740a1837a07d202fc85d117a37cc08a8acf1c72230c75e8e6f03da008c01d81ef043e017c3c387d7114a08f448282a90ece020c41288bf09fa0ee43098ec507da1a241f88dcd088a028470380311a6a035426592a0918722f46f985051cde22fe01d802303da07bc10f805f0f0e20941e283f107ee236207dc4d701f522f60028acf171238e2205c2251d610bfe31893670cee0a44a1342178c52154417f840b042d22c63058f8e91270b8437048918052008c7a94429908e4d14214488384da22aa435c60d1efd21a61da8afe90b71a4c1db9368909f4a2c305927e906b184493a48298bc24e6240bc0cd070d1a9616886a4902716cc6584807810a00dc086917b0ecd1f660e0817c8f9f13ec3e4c4f707de3f342d8858d1cd207da3e2c2f702ba0612310c1ed0c410e7e1a3839e8f8716c426881f683cf1a740f381348f7f18d40b6439187220e7413946f58c1a454a290c68b0dea148458040fb81f60b6a146c28d04e60e4c11c47ad860e0ba41c882c28f37206c46747818bb20634378441d87da15c40bb818d08391de617281ab196205f2332c6650cd21cfc35a47779ad238fa16fce4705be0df40ba47658fba2412270c07f00f213842094763a70e053a3b0c39d07460b0a395c2e502f20e1c36e46f3a38a0ac496c413f8bde04fc6c746f1997e052a0e6c5ef039a13ea361c68d0a3613da35ac29b061207d2359c29b0f221da234cc6310ce519ae1bd8da2864f12fc193464f8b5e039c9ce43eba6c60fac131463f8122078a31ec40907d1176e28985da8c73088498d45db89e613d42f78b088437129c57185130a1e086a194c373065116f61a285bc8b9f16ac2e3c4bf10fd131e2a583bb15cd0bfe17f86ec8977193c34344b38d5e1bfa201c403175e16045db44038b0a16246cd43ff863215849bb43278b4a0ffa182c3db02ba14fa128d19724b609147fc418985fa06220c0ccdd0c0a171c12e8a32824b008c0138f14819f0c342fe80cf024a174437086f6824b049403981810483157426981f683030c4c186818113b60c64489812504a201cc00b800d062e0bc41cd83a300fe1f940fb84bb09ae13543b04181824a09440678073062e0c4c1868319048207dc25d84d709a613542018137030223944f883050c4e2772182c28303f23db42598207138d060634c801703f20a1c1668326826f1cb435a88d6824b0944039801703f20c3418c8305024a176c09b8699030207dc37986c3064f05e431f4181824a094409b86990bb60c1406781f906260c3418c85d1064e131c31f83e9059a0a1c96f8f66826f176c092830504a2033c039800d062e0c4c186831907360e8c03c807f0aba0eac0fb86c50b4619ac34381cf170e03dc06e811d04a604dc0c0891d14be26cc4b38755067609f43cd418185e206042e781ed02b218e22e7c92d1216240c3aa836b26ca0cec13e81e917a1060606e807303ee0c9c2d182f10302242c2e781fb21a106060f681810c7325cc4a9875506d618e20c0c36903ae1f3c57a8180826f24444f289f712ae0dac9b28159026d176e092830504a2033c00681f9062e0c4c18683191226276c0f685db0c7a0a1a2edc319061a244c0f6831313b60c1412880cf001a0c5c2ed863d80f201fc1d5863d0cd717e4338463d8d8a280c178839b07461a1c0e78a13170e03dc3aa811d12b6094c1b889a70c734d9419d827d17a1176e186831313b60494067860f09e10a16142827d137d0c9e00b8178824b0c1412880730632012c12081f7024a0c9c46b805b098e2462193c30500e609040fb812500960944263872c8483005c00683130fc9))) (q (q (ReplayFast.packedGroup 6 0x234c46f81ef10fd09e64ef89e913c627e44ac854b098a16042f3423781c60ec41db82e2840f038c1d8800f03ee167c1db82b90032050c0a8413981c60ed41d88287001e050c22483b707661214209853d057208dc186813903ee164439e8e230d0e084c14e89ef132e26f403e81fb067904e618684850a7a038c00783b30762104c14f807d053a0c6425d83b70572081c1da82870892050c2fb813906f20dec33b85b113aa27bc4cb8a4d137a29944b68a8104f20cec17d84c50b02152c9ac429f890a0c3434a80e3076a0ec414383b7057208dc29e82070766492c1a9829f0eb10d4e2d183b107660d4c3068f9086a70ec41d9822507f226444c58edd1dbe0caa18cc0e307620edc24282b9028600640078319029d0c3607183b1076e1214171c2b90032050c0078387029d0ae635785970a510a1e2cd82e2846f121429e820701c60ecc1d88413001e050c22482b906a60a1c37f823705220a74109807d07090a1e18c830d050d08de24286870e7a07dc39f80e3040e17dc37e8237075219dc2d88a4d0776299211bc23701c514f618b829b0ed2045c37e84bb04da14f45c04449852e195c343435385720d4c0fd89e90776278a1a9c9b7077626c215cc9910776262a14fc3b107660fe41fe91b6850f085400783b1076613841c2835312f504e60718143001e006411b86170272053a11bc5fb0dc1088e4f78a25053e2832103c0e307660ec424284130286003c50c89df044627fc14f8207070e1da42708987042a08dc2788727050d081e07183b307621214209814313be286411189ff053e0ccc3578a35040e0c5c14d84bb2186045a103c69507660ec420989df13fe0bcc1db85fb0be217dc1da8987042a08dc10386870caa195c39e83e3135a07dc0fd85a3234e39d415c91ad235639dc27f939f0891081e4c3800f05220a744e7807d040e3d8a111c0e307660ec424284130286277c50c8333001e0c3466b86ff14920d9429e89870a9e0a5c148829d135a084c03e81fb233a460c1118f528a9f038c0a189df0a7a261c17d8a391492169c34a86c50d0e195c4d6936303f62014466453d861a0a6c25d82e1022d121607180190286003c3f24353842a0ec41d983850eb20d4c48443ff87620ecc4db84c713210d4e1d883b3090a01744c1829f12fd0b0e3aa8ad681c7038c0a1c3530585038e07180cf002e00343f286fd096605441ac814f07fe050a23ec4ab1c590ffe03981f70c3e00342f983cd17ae1954628841b0e8a0e540c583e50861050e03981f7019e1bf430f83590966168c37f84130a7a16c4255814305c7195423e41438bfa1b841ac80730bf20b8c3438745028638c2171c695019e1a0c25d82e307fe001453f8a4b14c628ec3aa832a8a7b17f420181cf07521b82274c69703f6254c4e189b306da193a263c1fb070912f614d823289771a1c39f81f4880717e47164385867a1d641fe83f7238d06262a78188867b3d5c8de8223230d0cae2628581098d065e3aa8c4a82731abc6114117862e08ca07ac75506de169c3b640e18b02152c3e3881d0369016e02d80e11565016e02d8057168d02060408cdb18762c4c6688be51552016c0ac8f3d1e820fd479d40e381ea038c3478139073a0e8c0cb86ff0bb2045c3a3419781c603d43568c0c8273038c07a84bb1819038e07a819701c61a241c3813907360d6437f8559029909f63aa85a7098a2b5a09cc387032e04e20e4c8c9030f0dac3a841398e86165c2cf814c821f1e6c29e40e381c6043c08bc6450391043e343839d0e81038e0cb80f50d8a1a5437786ad0d5e1e443598601072a09d41ce829705220a743228649070a38dc336810f0eaa038c08b8c7d190a2e446198ca106de07ac19e82fb0fc5045e2018baf1a36319c13e8ab481c7100c362832b09d2045c071836506de334a071c75526ca2334071935f175204e4558411795722ecc6918c6b014e061a071c8d10efa4dbc25e81170ad22e2c55280e31879045e25e8ba11556332c071c0ad01c6045a2b4c1fb1cde1472274c7550d8a2e4c64b8c8b186a32a40f583650b561e0c28e43a18c1e4ba2087c403021e31a45d883a11a3d043e0878cb91a722f040c38c7487432adc653827d85f607ec0518836830f0bec2b440f58f1603d437e86f90bb21a9c30086450d0e0e7431886b081eb1e2c39086e307460e6c178831906260c5c18686870c8a195432b86010d4e0eac37b85d90a8215643a180f5079e1c04349870b0f4a061c1d08d3918ea359413e81fb1b020a7c73b8bc8874307b459e8b2d16062d140fd829f1ce9061e3d384e9030e0e842e186d31cfa3c3a2e1c1ed166d0e8619d85a70b8609f43cc8d410eaa0d941d0851c8b871d542e1874f11a6235438d82770eba319c2c08c6e8ebb1d5443f85cf098a31943378c388b870d941b58c46830f170c0c38c448b97131443f45c383da170c2e58b1d16462c941dd87a2830f09f42d3869f0e9e23543aa871b066a2c7c02e81868d3f0d941b58cf2830f169c3aa874f119e235457a871b030e0cd40ae8cf289d331c469781fb1aba35e414f91a7236246b428284e90eba1a7a3d3c7550f4e35146878b491ada316c0f6827d03f62f223d3c7550b4e1e9c67a8cff18822c841b5833504fa07b462547a798ba0cec13e8d47169607b43cc47a59972327c6598ca5195a13141dd85811922) (ReplayFast.packedGroup 6 0xae46558d271b12339c17e866f1b5616ac25f9365058623542c3858b0e3636645da827f1576045c063826f015d0c3631b831706ba0dac1b781f5061a07246ac819b19cd0c3667c819b19910a7e3aa8b65164e2d245b881350b0622ec462936f053e0e0c1b785cf162a19bc5ae429f8d8a4d8c3a585af0e021c0c56e8b6d1682065e6d38d8f0aed055e14d8687001e032c2ae85610ab215042e880b10c5618dc18b80e30c061b0429181170cd21a340ab819705760c345938b4916e204d42c188c506320a7c5b643198eaa19dc5ae826f0b9e07a46588adc861b0a6c31b8695057618ac30186690ba2176418685771b850c360f687550a820a6c2c181c91912343c1a1830d118a173c690829f1a5d0aee6e38d3303922dca0cbc0e3062e003c058829b0d0e032c2ac85610aba180c08b81570ba2148c36083ed040a1a3434a85410bb218dc0cb866f042209b413781f5066208fc18c83330576365c6e98db30ae6169420f83350f890aee0f687570b060c340e482bb118a34942d285c6866733f40e48d6a863307d419885a705c60c641998cfb05b235546b182fd0ae6061420f83358f52215c13e43338eaa07b42c1830d039223142e78cf68633352c0e48cf485c71b4c1b582f702ba061c30e82d6847f08fc1718b2f169e061c2e0830c85c7169c17188bb061a2cec5ba81870ae6234420f881f04fa2d82186c5830e610b8e2d3936f10ae061c5988b3707b612fc2b9841f092908fe5bb8b7b05762d8c2b985830e6216941ed84bf083e08fc45d41878da6061a16cc15502b605740f28c02832f18ac3348205039e0a7c0cb42bb9a2a07245a84279866207d41b9827905760cec1998c98857709e464683351a1109e61a1833f067232020cbc19704f20d0c19f8c8a84f332dc19d8d36832f065c6778b751ba632dc69b836f04ee07b417e87550b4e1d4c9b786cf26c5065e2a086370eae160c39888bb159a4dbc37581971a222ca46658d39191607b41b782770b4e1ecc13184cd01ba2aac414846f0245065e0e48b1716ee0dbc2d3874f0e060cb45a141578536174434386030a461b04346862b0cd21a542ec863704f208440e7829f1b6a0ae46568b671b7634a46de8ce903da1d5c17e85a706de09dc38d8197118e055c2de85eb176d0ae615c8caf067634aa15cc343067e321a14fc5d10bb234fa143c755195e2da467582fd06de09dc61f427985361a1c31586691c162e04337823b04f2048c063814c84f303d403d802b005e09e213ec3db097e125213cc47f0aee110a11bc15b02ba2fea065c29b062e1da437e8603019502c6007829b0d0e0c5c3298237016215043b480cb0df908de14d83170f3e0e24065c689002902c614d86870ca6003c18b80e3016208dc36086890dfa176430b80cb029908de18b86a90029088e6958d1717e2343469685870b5e13141614207970208ca065c355019606fa0e4c7d5040d032e06280cb00f608ea058c29b0d0e1964329800f0c6e0c5c07183870df21bfc2e686c50bb2174400a868f0d221b5c2bb823b009605341aa81f506ba02c40e485830b0236820e4c1c9044608dc13c8135117623049b78af526c606242d38b6c84f32ca40f68239098a344211cc0d11a5d08de11b9363119e2bd45ba81ed03120b0c2628d12846f169c6e142239ba634e409a88c115ea06245bb41c98392347c5ac82071b5107261118d1d1b3e2d5c6a781c90311088e68d8b55040f062444c81348163366c1aa81f506ba081c11180b1018a06fa111cdb51b7a03440f68b66840f161c6dd41db83d207b456d413996462c8413e8b2c81eb002403d4071898a01c2068c5a7058502c626284c9156502965ab84c5169d01c61dd8458802b2c646c9400f81c617c42fd80150d820e1c0078019029d00562e68525062e0a6c06886870ab20ecc1d88b4d0dfa00542e686950032003c07181f702920294038823a814b168c32c83b70bf60ed4315863705360c5c058813906620d2411d8717038a29341db83b5038a1b14052800501ea28941b28a80814b0edc1da81c514fa161c0528731070223049cf89ef04460aea09cc29b03ea04e413684bc814b161c0ed88eb1276029435b41db86721cc445d88c126de4e7c9b189f90b76285209cc35d0b461b142fd8637039e16c4370837305c208e40028a4d01eb252c262858901ea029435b8a73151a151416140f591fa23ac47c88ff068a125a058c5fb0be20f8c49f80f5014a23ba00ac00f06aa16640fa81f7027a0054058807b261608e200ac015096e076c138810881a30ec42fd83b3001e17c41da829b0d0e18ac18b80e30cd208ec09c82070d8216545a680d108fe04f4063807a840f0c5c007823b022e0ec42fd83b5070e1be437f838900f6224c2ec82d903ea031c1ad4139862e08ec08b8ef303ea0d2c068800f00320542068c0190762003c00a83b50b2a11fc0a4807101a103d649f86b71489038e0a180e30032003c3f28139065a081c2d180e307620edc15c853d0766104c09c83b5050e003c0a184490bee1c0438782370e66388c34382131bba09d41d1829d0dfa01f4362827901ea0ffc51a40f5801e01f410985fb0be217dc186829f135a0f8c4c389cf11de292451c833b05f607bc264854301e90a7e2a582e3053e131426688f2861b160452642e387620ecc4d084c713890a7e3aa87490bce)) (q (ReplayFast.packedGroup 6 0x1bf42ec92228313163c2ba85d308fd061e2ae84128307412c835904102be41b20bdc4990d1618b437384f701ae1ccc2918717068e0c940b28375039d05962c785b118290566894913109224122087c6d3021e061a0abc33d1f2e08847b2414785620914998802510ed04e623386051466155c1eb41198c0a119c66e867b0231047612083ec82330f3436d84d30099045e22681f281eb174c319847c81c3024408e8662819707e41d98133003502c618083d6815f062c07a40ab876e1a446c940a58c061992038c01102c90146208864b032a048c1168ac4802b0084543400f8f1a208c05a83c703523c02002c0e3062e0a6c3438637001e02c406585d90ba215042ac85610aba055c37c86c5015e02ac2d38119040a0fb403880050cde0844136826f0dc210c4348805103ca00540ed80a516662d6c5a38adb030e0f6c0b180c7919e206c29f40a585c608dc6a98bfb1a860dc425f83db01a2449c392912a802b07d4198801503921a7411f40158b0601440f283310b4e00549b188cd119e2b3440d872f0e061f2c29f832d1a0501460f1817a802b0cb434f400580e2046410283170df202bc05585a70eaa1b14065855d0ac215642a085d10c6e0a6c06381ab0dae09e4170801503ea19446ff804b000a01442c180a5022e04e41b7836518f6330c6628cc1098a03841a580ad173104e62c180050096169c9b182c3119a233c566935f15ea1cbc38181391a02346c6d38bef02b6060a09cc4c519fe320c1a58b9f015a10ba08bcb0b06de04e2052c5830eaa072409a88bb118a4dbc43f936306de2c342628b0e80a3169c3aa80a51626336c6638ce305fa161c2628050814b1d541b7936311a6235408b82770e360fac06e81e5014a0bf411140a596a602945a3411799463274052c5870b9501c6065855d02320fb410283170df202bc05585a70d8a15842ac85410ba218dc14d8147039e031c0d586d704f20b8400a86511bfe012c002807101ba05640528caf022e33aa0accc8d199a045e1b7827707d5029606585410ab215842ae83170df21b1405780ab0ba204640a3829b018e1b5c00a86511bfe0014052804b022e0622038c541014a169c2e8882903ca107c0ac807126c60dc41b78be882b334ac143815b183d01c64678af5119a1fd40c48d131a3a160403840a596d22d5c58d80a50b020dbc0684147840a169c337821104da09bc0a3836b030e0b8c4678b2b101a0bcc16b815502c607945724147967633ec6aa8d4b05b20bf41ed81850a7e218c3d44119862e12f208bc31705361be436280ab015e169c3d4936f26c60d740fa836506de0dfc3d5935f018e31fc66a86d7069600545ce86510b0a06dc0568ce481570c5c37c80af0d8a032c2ae85610ab215042e8829b01562dec6cb8d3d1b8207b408b80c70dae005430286511bfe08cc6d4804b035613141dd81890f561ebc57a8ae103a6051c2c085090a6614b472187c0822f19bc6d985a507b6045c3d4885710c60c9c182853f01ba35ac0aa815b06f20794618411783121f1402587e71ad502ae18b86f9015e032c2ae85610ab2150431b875701562dac5a88b2d0b061a7409a88c1118a205440c81170cde0fa45b185a507b612fc778887e822f0c5c37c80cb0ac215745a8855916d6150414d80c70dae005430286511bfe08cc5ac804b03560eec0a385070a664482055c757062e1be405780cb0aba15642a0829b01560ae46c68d2d022e031c36b80150ca237fc1198d9d009606ac2c384c5023216a46de866b1841046617e81ed00a1045e065855d0ab2363453486c50a8217442ec863705360c5c3378dad0b4a36f408c85871b3a194408b8015181a08443488d5b0ae60c1420f8873103e09f208cc4bf07b616940f687570c421ec4566885710c61cbc13e853b0e02107c2728572815707b43ab83170df21b14065855d0a8217442ec86370536160c0e48c8f1a2a0d0c055866f1a4a16941ed84bf0c421ec4566885710c61cbc13e853b0e02107c27285731a7102ae18b86f9053618dc0e48c8f0686032c2ae8d150ba208640e78ccf04ee031c16286d7002a18143288dff0466347c025820503560b8426281f501562fdc0f2811901f20e041b08aad1a16029c1a585ad174502ae1dd84c503da1d5c2d4815b01c2434c88580ab1b8904660f280dd01f2098c55687f103aa0462063cb81022d02be06585610ab218dc14d8317015e0aec6dc40af8d8a032c2ae85610ab215042e885d90c6e0a6c18b829f015e36dc69880c706ba0dac1b781f51abe066c67640c7996a05640638c2482b30bf419d81ed0eaa16bc9b188cf11aa2bd438d8189030a09dc025815919da1f9c6af40c785fa1d5414d80c719da19bc1be8daf26ca233c57a818502aa0782063c2fd196a0cec0f68277071e2f8c3ea8188815f18dc06585d90ba215042ac85610aba0a7c0f687550d8a0a6c18680af018e0ae46558d271b6a09dc17e875326de4d8c3a585af0e021c0c60d81971ae9031e14d80cb0ab20c340f686c50a8217442ec8637062e160c0e48c89068609dc06385b90b5e08e45f9827f0e5e17043a5427f8e021c0c0cb8d04818f032c2ae8d0f03da1d54362854105360c5c9b18ad711aa131438d8d1905ee194467c86d7002902be0f687550c6e0a6c18b80af0b0607246878cc90cde34842d584bf15ad02be0f687550536) (q (ReplayFast.packedGroup 6 0x98a040c0c700e6005c00680130ba6093c26a84db09c6137c103817101020e4c1cd826302a61d1c06a8253014e02b435a86aa815b003403d8fcd0159020612786850bf2135406381eb01021cdc1394081849e1a14271800d09be05c403d93cd040e136c2fc801309aa3f3406385fd0e2e0ddc040905501a6029c056c0ad04461cb478b41eb801a05c410385f9018e17f400b81eb0e2e0ddc9b08081029107ae0068073002e1d1c5e38359029105c6127820709b6138c063807304da09d40b8820d0e8e0d64053800d09b6004c27180d509be13547e685fd03f212f41c381eb04461b640cb818920723c841128fe282e309d4136824f09be138c26d84d51f9a031c2fe800d002617e438b871506ee4d8404090551b4e034c0538171070e3fe4370818925be405c7f182b1207d09d612785f90026136c26a843f0ba601cc2fe801704ea1c54361857484eb09b41278685018e1cdc2fc84d504e73b940fa426d840e093c26f84e309b613547e680730bfa00340fc801307460e6c067830b062a095436c818901aa088c131874704a6029c7f18ff3044240e2131c39b07260e9a103c681049d02b6103891c814f029c05689ae84a701cc2fe85f9037e1cdc1a58716849f174c06385f90ce619c42518cb0832f07e41bd8c928313065c0c48a6e832f065c53a86cb141108fe1bd8566847308e45418627148108e631286291479081e4908919040e242a11bc6231355015e02b879c815b029c0568932814f029c0518236814f236c0538940846f23c4056c61b015a238a111c99312ea26341038984843b26341938984842323dc47188f511da081e1ed82508237046c37641f3859a46cc11092ae836717242c581b283df43a4248904083d7003427184df00f9040e009810309ae04220f3c5fd0ac21b740fc80170f260fb41e081e58b42079490d8533244d079629a85392425015600b8b0506ae01520dbc1b70bd2240a0eac09b059e441a0dac1051411031e06386130135066e51586c9144d065e36486cd1425062654486d31421061e046923881c70fb42af80e2818f031c23a415d80aa2c120a1c37507220c92082c2cd0135038e039843c818f050c0639357019e17f437080730bfe005c071837907ca05dc2b0815d0b6207dc24d824d002e04140bb415d8bfa1b8406380e306f217e4855871e81c7050c06393570d3213540714143a6ae031c06785fd0dc217e40a1871f069a19dc1d49366828717f437085f902860de433b4143818e1c3c9ab8143019e17f437086c503f21c041f2815502ba061c29b818903361b140098a5f13ee253c4cf835926ce08341d489d9021213a4073905883134d5c2fe86e1019e0f940fc85710469061e9ab80c70286033c2fe86e10d8a005c00680130e02067c4b48973125e255c1b285a706b21d340fa936f030e254435a9366830f09d43aa83650a3a07bc2ef838d11ba0a744b7415d802e17f43709357019e0f940bb80c7028600340d48151020b158406784b2818f4d5c06785fd0dc21b1403980170bf21c0438b871506e60f940aa81770ac204143e183ef032e02040c3815d036a06245218a7112e229742a283db018e1e220dac92f128e05742bf893d0f121514063415d8b6e05720c4c19700e617e42fe871526ae005c37080cf0e2e0dcc1f281770ac204143e183ef0d8a1c042c58187031205762dc85a70b56057451b4189a6ae17e42fe87170e2a1b841b98017019e0f940bb8561020a01cc3e183ef030e162c0f581970eaa055436281f90e0206240cdc3710f12234c3e881d701ba0bfa0c4c96912ce06244b04187819e17f42f984d9064a0d1c37f818707921b020cbc0730bf217f438a9357002e1b84067871706e60f940bb8561020a1f0c1f781550d8a29d44b98a8b14be16a40f48757064a41541ce8331068e0d2c4e189f7129e162c0c48a4709b21ba44cf82fb03f6065c0f38a690792061a0cbc6370c76314454241898a8a0f6c25f817ba7e21ec20aeca5512ce297c2a285e6820b4d5c2fc85fd0e2e1b841b980cf07ca1c5482a85f30cd2005c0bb856103f2004c192839d02ba1a1c26a84e3020a0bfa0aec07303f21a649b382730b62128c0fb408186960c9203aca23033225aa02dc68b0d2a1c0431b87330a46180c31686b9062605ec1a78189032e196414b81f506ba07540ed849906ee0e7c0f285b109aa1b9c326860104a608ac0fc8073013207dc12085610dde279c103814b158a0fb4062805b13fa261451b891902ba179202dc1f3036a23340cd898f01022984503891f00b601d20f9c1f9133e284c09b86de836b1d3c1e585a712d1066e56687f5033606d452741e582f6065c3018523069e1a2c39986b906260a5c0fa862d03aa073a0edc62d0e661a2c38b41d586ea1c5a0e4c75b0eb106c62d981b0832f1a2c399817b0c5a1c5c0cb839520a9065e34585230c061ccc35c831302f618b433081970dfa17642e887170932087423787970ae9065e399862d0c061984291817b069e1a2c35c86ef0392133c291868b0c061ccc35c862d0cc21bbc0ea81c90e2e12642b6819683ab118423581f70ade12620e4c17b05161a620dbc1c10bd2058c489419b8b061ca20c4c52302f61a2c30187330d720c4c31683b507620edc8458197052e093c33081890336027c37e419b8bb2178423f419786261a2c1cf84990dc2) (ReplayFast.packedGroup 6 0x48e42508021007241ba14dc29b00fa02e4250803f1fba0fb460e840900423dd214dc07d0a550a2e01080251e3109fe20383ec829b4f242da83ee81d30c54720407d80fa03a405c860722d103a603e80b90c0e014c92e80b90e3204a403e860701d23f741f69105210a509420480211f0503a603e80b90c0e315a03ec05300fa4964145827f00fa053438c80e924fa2bb459f87fe851701f48c5427f80fa218213ec037050901f613f807d029a02e4405871901d20f7c13e83ed0fba102411c860b1f0909fe03e814d0e3203a413b407d829a04a405c860500a617b403e925b04fe08e47bc826f11062234070821910ea3fe213fc7db0ffa398c56141918bde1b820a6c14d0c1e06420a6c14d1cb509b639193a906464dc20a6d14f0252438c405814d04da2b0c3ff91eb04fb023c42f426d829a064415880b9058a0b4413f826d02c60bbc40591eb011e3f7410b87bd1ee2069c218827c84ff04ac13f880b243909fe09580b9011e085c1778f6a84db06440a682b101721814405826d23d6023c8a18fdd07da085c2448801080a38ac998827d86463dca13cc47707a106468f7814d2316142c4009165283649947ee9418829b053405c860724f5053605c860700a6183c90c812922ae43c40a6921f1fba0fb42048f6f004200e460e414d8172181c307805310164862074c2b1101602e430285ef01de03a48b69167209a4584391808d10be1ffc44f8ac315be1a82074c0e901df02e45ea861f009a202c09585ed04c641941a3834b029a205c9ab40e9901602e430282b1025203a407790fd24da070c9d4832326e21c8c93340ef856202e47ee83ed10023984204933100421d7a074d07d21123f74191867e80fb04a405c860700a617bc8af90fb24b2497483d82b1011600fc10b82851ef200947fc807d15da2b0c565925e80fb00fc04581c300a602e430285ed001600443fc87ff0f2a1eec42388ab04be09a407780e90912042c25a867124aa4ebc62894010c32064403e4277a2724592136c2ef0171095630391f2817304ac12a826d0172183c13e8053240e202c904827904fe09dc09490e522a200fc0e186a5241e0a2c14bc2ad0f7a3f72145c31b0646098c908427984fa02e413c427d84da0a5c13e829b053a129c13f82770516023405c9249007e45740e186a524a20ad45ed88a321650ad618d832304c6494a14fc60b22450a76244829b87de09f214bc27d0172004487c806f0527182c928428b8172491a143c08b050b001c3b893331af90a061cb866684ff02e40298719248909f605c8053248909e6307920a84ef02e483c4217842e223c3ee4275842e00543ee42738c1e47e2136c0b92469098e2f785ed0c3e14bc24342558172492a129c60f2495093e2b281f684730ac410b423380aa0ecc118c68b158108a61f785710316088e2da80d882e70dec0b9421d85ca05f210bc22500420802106c0371c1d01462f08050821f169c08742078046245a0fdc08f085107ce01883a483670d140d94067811e019a037c12900dd068e1da81a283db04a4456405d86e20172030c5f100c107ae0958414824b00a409241e98032175a0f3c0290789074e318832083a300cc6bd41c986120ca20e3c58f0f85065609683ae80bf017c754419184ae0a4c5cb4185876207420b8cb8106fa4e4a0a9c01104de042209bc60d0569046e2d8842a81a70df41bc8174818f07a40f68902818b003403d823081030c24119405d8b5e075a02ac073002e00340fc80c70102015402e81f7018a15842ac80d306f60ba407cc6ef0ec50316040807300ba07dc02a80c726ae02b408d80d3031a065406240d381a6017406380730bfa005c2fc80d902f203e208dc0d3010201cc02e81f7018e17f400b85f90abe35a406c80f9a2fa03e425793f881f317e477281e081a70204039805d08b607da062c1890ac208c40fc81e714de282451b89930bca18a40f9922c815b07e4429405d818e17f42fc85b3015a1c541bb90aa80ab01541cd83930102031c0398c77015a07dc0c881e080ab033c1cd8081018e01cc63b80ad03ee01542b1804d00b9029e09b88e1057a241a02ec0c7073631dc056808100e607dc22d80cf010201cc063839b18ee02b40fb80550726005c3558309001a029c18380f903c205540f180dd0a8205243f9811b0aea054c17883a302e201744838993130a061402c87a911c2215c069821c80bb003403f83ed03f204dc0628a3b00ba0e140fd890a82e3003403f83ed09e226540fc81c91475054e067800d00fe27cc488897913ba01743148f7e8237005c0638393073631dc05686ab060e003405387f319be078a02ac0a7018e0e4c1cd8c77015a078c04080730bfa17e402a82630e3e15d45bf8165185903e62fe85f30e661aea06ac60f1fe5029e1d180810d0e0e6c03980a707360e4c063801701aa0c2463b80ad0d55035615f80cf0d2a0e6c1d182550bfa00342f986bf01aa0fbc07c807f02a608e414280cf05e205c40e3811b0dda29b451e8a59124e22a402e84bf03a610020e3c5470aa228da0b8c3ef14de290449481c700ba3e6208dc11b146227944d9855303f6085a08dc2f10982046a0a9c0cf05e2241c4c689751336266411484c10502155408d40f98102155c2be40d58be6020406380730b6a14840fb40d381f22f4a056c5fd0bf216cc38f40a78e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x7e42fc8391170e0ea4338404f80aa0cb400b800d002617e405384e501be013c16e819f144228ac0ad85490cee039c08789fa81cf07e415c407f8606015486483232211013e02780a709ca01fc02a81f90bf20fbc1ab851107222e1c33883a901ce18540f740e7802e00340098a5508da297c48e8549021d013e05380df00fe0c0c02a807303f217e407385790ba6013c09180f481cf1bec05340df8bfa005c76c84fa814f01fc2fc80a71dca4e4a053c055038a0cb40538a22818b015419681c51445029e02a81c50606029c19191092112070c4b540a7813601540e2830303f2432482682cd14ae25ac50580e70492037a03fc07f018a029a091c249284e19da053c055002617e41f7844300e615dc2e885d3087e1444338829106e501fe00985f9087e0034053807b088601cc02a80c50aee174c03f8299024611bc20140f58bd20b340db8b34814f01fc2fc81f9051a19da03fc0130bf210fc006807f014e0b6c28840a7814e003403f8055002617e40628017088601cc2bb85b302ee0fbc07a8181082e0c0c02a81f9052a3e447b28f3b1db63e52062c5f90026110c21f8055065a01cc00681f90ad6116c0fb833d05f213741f4807b018a029c20b829502ae26021b9c41308ce4eba1b7c4db0ce10dae00985f909a606421b0c05500e616c42bc435d943a297c3818a5c86b718541ab435981b205da19cc1f906710d2e87d883920850cfe36c8d910dc104c63178130867718cc21d849b05690bce19182a48173127405c421b806a146409582f307ad049e10d8126849b015442d421b8a1e101c19f9071079d049e09384810696093c252833a824f17b42fa821b162103ee01a851901f5030e1a985190256163c2d8824c80d70a6426e80c300d6049a16dc4dd05b50d5e91b941f22bd0d4e28c812b09e90d3e28b868d09e50d360178c2686971204127843a869301b4019886881931464017840906922ba419f83d1019217bc43342798066144c13c4349880a3c1c2688ae2868b4df40a84343881e07da19fc00b00a62f5a19ec46508bd0cee2ed81f684b311c4207802f04b10ce63468ac0866b363c27e8c4886672124416842507ba0f0a198c84926450b5601082d4861b0c34928432f807e00e479342ff8c1e46f20abc157067a0bfc112920c86534b243079210864f4394307911e864b41b4190c60f21390c661228ffc862f184c85d43138c264aa2127c56b049d0c36305924a8617182c95f43098c2640fa183c307004a007c7ab43079fb6008478d43058052008c7ad427384e64a4a17fc21f06790bf679a8f6b02be3d2217dc60f257d019601b8064850317842e98280837b05440de857485e317cc2f885ef0bda39aa147c7390e6a18220c8cc4d0aae07da06ac0d505e103b6076828f0c0640540c88fff051e0bec076860520120bf430180530bde183c7f3872b0e323f147d8803f186e00a40f3882d0eea202c046900c85fb014c2f784fd0a0a13dc80742fb9ffe182c80240d58c16035217bc18b17550a3e076901283233ffc30680ed201503ce0c587f281db03b407980291fb103ce80086051fed03b607690011ffe1814079860f1fd103ce07690011ffe1814079860d203103ce7ec80ed051e0ac480086051b4a1c647d980f30c0a2164405901a81e703b48008fff0c0a180c02985ef007e3f1c395860b204103b6800860320063f647ff85f100a60ac498882f704320894110819115861ffc3fb8ddb09fa141417d80ed204e3c741098a93010603cc3b8818b1f9200fc38c8fb885f73fac0e68fec83230b147ff8fd905ee088410c82150c1606447f942f785ee13f417e42f781da40047ff8fd926220bdc1f882fb05fb40047ff8fd926220bdc15882010fb61fb49c542fb8a0a0fb481342f7856208043ee882b1b9219f427e80ed0c060ac46e2820105ee1f7416285ef00a6409c30590370e563f2417d8f1d111e1c6440591c920590bee5c0821500a617cc775802d048e1d8c04180770ee20fa401f80ff1f710bde02985ef09ee4fa2179c5ef09ed0a3e9f6903b0c0a407a079c00900fe01e4079828f07a90bc67f786132071073602981cc85c7015460642e18052302a16cc02b10d10b3e70187de858700a415fc76b10864c8a15ec34726fd0aee30186c10cd213f4569429b8a3e084a13dc5190a361822136d0d9228a4e9c83141438c0e38ac2f0822680db014c005801108d24d3c0e8814300da1f4c73484050952129413d81f68287014c197843707dd02e625681f680fb183c866405380a601f47a6405380a601f48c9405380fa014c8cb8719017103be8ee860b23c502e6095807d017245040e19058817305540a6880b017201f430285ef0bda03bc0a18c4f072a0e74192826d07de12c4297871e81df202c03e826d01de452a136c1c5065a302455e9140828717b43398155029a202c05c829b00fa181c0a181c504da0b345ff82b98492509a136d18d20ae44fc1369190828705540a6880b01722f5403e86070c0a17bc2f6800b03a6013415c82bb0aea16440a187168577055417687150e3e0d343bf83d107560aec1688bfd180a1b2460042bba3b6183c8c742b98172181c13f8226853702e4302919f00fb0a6c03e83fa856b12ac0fb429b853601f48ad429da556182c958429b853601f405c9077053a3dd42048886853b01f414d9077281a) (ReplayFast.packedGroup 6 0x1efa0abc00d10d1050e006818481570034055413d801a2b0209dc00d0815048e00681a28243003441c411d801a091a08dc00d2381043e00684ee821300345e24105801a3aba081c00d1b2504060068efa81ff003432f40fd801a31ca07dc00d02d903e600687a08037003400d40f7801a180207ac44b05c103c6014931b0416243a073c1cd0499038e158931a8187086c1d880c307dd037e00683b10c0a364a069c00d15e1033e0068ac8810300345c48081048d031e22580ba818b15ec09687c88173003411840b7801a2e0409483ef02fa006c07f85b50ef102be00686030d120ecc6c940ad8a0a00a415893970ec9029e0068607005e0ec40c5865f0252149c1eb8871029e0d4400b4081815e2b4414c808081471a4417286e080ff2afc18f4055805e01fc1a980fb0ae217bc3c285b300a901e6006802d0ae2062c32f8b8906f601e43d682e901e205241d180b7264d026e1fb81e680ff04b46e5407b869e191c13f81c707dd01d6346812d0f9210d2039c021043e0b346e240658d221f3a02fc3ef045203f42b8405d8c0a050a02cc1f700d2341a02bc00d05b10156208834280934d5c2ac833e802f167405f81be802704841168078801b0034307809a801b0034181805522ca0c8c93f400d801a098402b400d80aa0cb451580570bfa1b640248055065a01644e5827100ae1b1406e8017001a004c06783e5144205542d3805d03b2067c1b8939c80bb012402a80730bfa005c00985f900ba13ec27b85790ab202e421f836f049d017602a832d00e615dc51140598092015419685f904be016202bc04900aa0cb42fc805700b3017433b405780b201241818055065a17f400b81f906fa015c0aa82ed03c227ec2d982cd14421c6427d81e480af015419680590092040450e80f711d2130c06e8017001a004c02f8197015a08fc16e80cf1302289c141805680bf015419689fb00aa0cb45158a210da611d202cc055065a0164515405d895e0d845114059802e004c02a832d009201cc0fc805900ba27ec176805f0212040c25b81f7144205dc2b0819a80bf015419681f900b201744fd831105d9017602a832d0da6288202cc01700260154196800d033e0dc42d7804901ba0c0c0fc936311a61f4402e815505da04144fd404f8fa20172024c059009e12ac02c805f009e015419685fd002e00342f9801301b2031c03d807509ca1bec27b811b06d60f4c0518a21033e286c03f8a170b52131402f8055065a0034009801705ba15240328303013643ec82190c921f238f4024808b077a1dc43b587ff0f6e4cdc0d285892695028e02a807b014501fe00b800d0026031416e407580be01cc02c80df03ee01d42fe86d9002e0034067855901f101d603980550aee005c02f80d900ca0cb40fc82ed00ea17a40db892080f7202c02c406580be013c00b807a80b3017c00b806500fe174c65881770136013c032807f093e134c26b805f0606015419680e700b20b341ad89fa80ff026c02a804f00ca017c181832d0bfa005c05385b502ee039c07a86e100fe385423a40a78136013c032805f060601cc00b81f90972029c06c83ed06220bb412080f503120aca032c05f009e005c04d806500f7088c0bb4065809e017c032807b06060b341b081f9124a282c53582ed02b6029c2da896a818b28840ad819e814f01cc2fe84b9023a1b6203dc04f06c20154196807580fe288a02cc00d00f601541968017002601fc79b82dd142e01644744065809e13542fc867280bf017c0278065093601cc15a809b0abe0fb430a915e80cb013c02a806500ea028e1b1835680eb12c424f80e280cb015402785fd002e120c062405f860605fc027848900aa0cb404d80a300be034c1b080a714460c8c767926d211249dc8638041021e038c2d185b500ea25ac4a481c3027601fc4f682b1027a15c4531875f043e00848b8806510920cac211410f80aa0cb4511800d0be6134c2688a3b07a6292c14a83bd07764ec2071c07303ee12e42af83ec81a7028c04d8303009e0154039800d0be6004c2fc80df01a6110422280e30646422493b808b021e07dc2ad855f07da2f5c1ab8295112e081c03f818f0ebd043e255804e81c7013c05180df0246034e2d880d281bf015403980130bf2174c2bb8f088147013c02a80730bfa005c3c980a303ee1bec24d8578814f0c0c02a832d0375028e2fe80171bed013e02a804f014e028c06f80e314ae071408782e712ce066409e894281c7037c051805501c6071452b40e380aa45b48a08303065a0b9c07189e5075a0d72071c2b10a3645a206fc0a700aa0fbc1ab80a30606037c826849122c1037e02a832324da124484440a38bf2004c22180a7009e015405180d307de15ac2d9835701be0c0c2fe80170dc205f403f81b50a6614e493a40a38bf2004c21f80a700aa01cc0fc846309b6137423084d904ae19d41f48357035e0e440df82110afe028c11b40a78bf2029c33b40d380aa01cc2fe80170aee1e4c0fb40a780aa0cb45108017002600342fc80d30886204c0cf83030bfa029c4fd86e102fa058c0ea40d380aa0cb450e804f0bfa005c006801301a6067c09180e3144228ac28880a713f61b840be81630da60562091c0550d45034e02a832d021e288a027c5f9009e034c33b410f80aa01cc2d9857881a7005c0fc85f901a613e206fc677014f)) (q (ReplayFast.packedGroup 6 0x1ffc02980190c620b8c097819d0a164b1c07d9304825f184c90b40d58c2a04bc014802101a904be7688ba500a6010404587710ffe04a4420823080c7014c1264049825e018c34988791826012427b412f82c6022c09780630d260edc0b3863101ee065c158860f1dae18dc13d84f682c7185403183b71f5607340b14231a1fa142c934412f8c2a04ba110c51917d9077e1ce87610fe504be752806302371a4c08e81cd0bb903b617192f680c71854031405d8c620ec4171819f044e20a402e406380c6008475280ed05de059a076c02904a5035606a888505de3e6a06ac23701d9018e30a905f00c62ee204ec2a90569018e0318ea5011601043ba8849046e4e4408d83b9025e178c244848d09262e14227863d013a183c98d86bd0f72019c91e8eb505920ac406a412f8116010493c82212636034c17a411b846e4e4404580410eea2124856940904a503569d8854315cd02ce9d884fd07ae11145c240638082018c11b80b3006611e411584fd2762097c04580410ee21ffc09780d4816708dc03180b3046e046c0458041000e208c30792b70466354497540b3808222140ef803308f202ca0efc8850116010435e9343276213f402d92e127f6491208dc08b0481035691c926b17c249a2059c2e10455020698c887480c7018c040823701aa046c150823705b60b74846824508a2500441f878d266602cc0ff810b0432196c9ca411b85b6428c7da90a708a2091411882d5008a50047959045107e00bc3c69333016621d4085821915390356031823705b620cc02087710fba035411890ac81ab0e8443a822124c9018e040806301aa097c18b40d580c6020411b82db01aa097c11b82db046601043b887dd06260bbc30992f725fa08e47cf40d580824a6c09786f32636088496b40638102018c102825f01a9018e040806304be304a031c0810c0a08dc16d804111021ffc08d825f048e0b9c03193b109fa2ba40a08be105624c6c0cb82211f450506307829880c7010400381df0c0a4ec427e8ae90c1e01047c6821f021a00d40a08062848f097c097824684bf1a3c067424791021ffc020933b15fa2f84158863925d904be31680fa82370b6c02088810ffe18141d8811b05ce091c0978be10a160ac498d8221224a4b8c01a82cc825f0ec494e82e3025d091e1718246823722043ff862d02364b5494c8be1266e4b4c18d81da848301046a6423188a22e12040c0810642020411b82db008209046a680ed8c1e4ada040c25f046e0b6c11882e901023ee481683372069020611b82db040a03b47db8fbd089650241518849170a0fc462a803b1f52020478940ed8766010435e87752686212481793fb281203b481d868b0c6203da174cffd046e0ba416d82ed06064ec401d82f91e250c0e27e850500b63efa176c63701da0ecc02082330d7a4d0c9fd82e306110ba616d902d1f6e010400388231aa208cc819423184be0ba4176823085670acc0034231889a08dc16d8b85008200ec02282050c1e42fc797904704620a8a176c44d046e0bb4188831f00760c0a18fc2db18150c4611b82db089a4c72181cf2d05f3025c08e42ed9c660ecc176860f01724302176c04117090ba611b939085bb08dc83e421b8eea086a12fc25f046e0b6c3ba884905ba409c41792ce85bb0b6c35e877510924d0c16e902527f65024815902905cf016c170c4fd27610b7616d8775109220bc92a42db811e022c96842d98c2a495a12ec5051b090746019825d03a10b36094868f044e01243c042b99016465a15ac4fd068908de30a823685674c5c154800e8543183c7dd418f831e0d6214cc61326090a4601d84ca851b021c0458fae85072d7c0d2427d8562065a13bc03102ad09c60ac925c84c32e6c101425f808241ea08cc095023109260178180848f184c97242418c1e4ad211fc029004a3fda11bc60f10164962118c3f101010576096815c845302247e741f7805e006a0f0c0e9047501be8b09141045201bc86481e104fe187c38c8bd503ee431c826803f1a9a007401280211f9e3d2c23b804d112908b63478b788453461413b81e1044706ac172812907de05f42da8cba83db062c11140178c0e00d42df85270252050c05383d709b2106c2ec818d03da1bc40dc8016844713f43b142118d260312037c06f22b907961d9810280df1f3403740b78c624cd2057c44b066501be8af9161015e461413b806f228102be8c280b704ee08448a084e5038a02bc196916f06ae28940c4810522ed06be04881ae815f02bc0f2421b909220ba108d14104ee46148b0821122be01be014806f21921c64863904d007e302c22591668423461405b914122be21540f2420b806e45e20dfc47b037d07e6158802104f907be225917e83cf112ca0841e5a2b63ab48b440b783ca458a037c3b305ca01bc00480b683cb457413b87cd03ca457c0c2916683cb079402980aa83cb01948af41e18f9a457a0ecc2b1230236920eac7dd0ffe0a8448241c785620b44046890e837f01a41f741bb806e257a0dbc2d1007e243a0dac3b7067106be018801a8347098c171419f8762066e303810e83331a446e541978076258a0b6c1290285036638c816d1f9a187c0c680d908390626158850526910616088806482ef0734055416d8e3208a471f412180620482006c00d0695058e006930082b700341a44159801a) (q (ReplayFast.packedGroup 6 0x2b6496640f5811e0ecc345813d061a03d45ec8fdd07da0fc408d80290546509488940f5811e03d40af83ed07e20a4c30590df054644f2149d0db054644da07ac08f000603d4145d1330c1644d207ac0030516182c97d91d501ea42ea145c00321724bcc8e980f5807e03d2142c30b258109e628282b10dc90846905804923750506047814083cb02247f241cd81123fda0c2c6c70e1104b64059246824f009c03c41038256050a06dc0270fc1000e38c800281874a2456191a4815709e488b407b905e211442487b90ffa212a03cc44d264220ba03ac0851f9d01960749376808b022c8b040038006011409383ed07de129418040458186000e001880b008a4a3c03a8065254901d640583b30d2206140e68103254501964059214808b000c4058075008a01e485a40459016000c3488065039a079402240799016000c85740759016000c03d807521ae000c405812d050901d603d880b000601bc045828b04220c8c0558293025a01d4032807924424bbc0208aee80f304b403280db243e4cc43ff801500f23da206dc04101b64cda149d0e900821dc43ff933110f244ba055c80b00de01ec045880b000643f41f78075015649a40fc85711ef5084603d8003101643f4108926c8517202c00180290042446c02f8f9280f7000c405807b23310a16032937a80f704ac405806f00f6000c142407b825601ea142c0650646022c01f828b0ee20a146b3428b901600a495d860b256d01ee001807b00ca0a1401f808b0ee21ffc4058ac3039a1f3c126868d25e10a1640582d124d501ee405802900424af403d8f928223022c83e40e79fbe406c01291b8808b426408890b08007039c1428003008a0a2c03cc12d076601e2145c2930005051620f809680f315c45c48879028a01e2022c41f0186011413dc891003f3ddc01091948007007c17780030732000c02280292142182c84e401f8006011400f841f04f61c34733835284f7224482e80211e51007e00f8021004a3c4a00fcf25003e3eb213cc60b222103be14f911e8193184c73240c5a466182c9174003808a000c06290df0c16436a062c021018a0bbc7a280210c163d02062c02921f1000e02280c50006046c20f8021019209e47c7860b1f190326064828a80070a6c07780452346000c13d429b808a0314010802505360acc13c82cd1f4d09e6204827f07d209e403442cd8c163e92159c2ef1e450a6e022841f00de070c191889d0edd09ee20f82d100de078e0e18141864642ca062c045018a05040bbd2970c164a4a0a0c029023746cc30591ae818b0114062811b05a2494208dc003083e01bc14a81c3216503c630591bc818b01140148003083e468c168806f03862af4859407b849a014c08d404590f201ec0bb804480f703145b7807a818b01ec102841f018630648a381410562023402086130c1e03c49634045808a01ec0f18691018a41d20f1c07b040a306403d841f07da0fbc1f884890186184c3079303258e112c150404583c601ec5dc86910c1e2de4046804524960afc93c41e380f608140f18c190a2a460430787ff23b6142c98241e38c2601ea0cac089011a3eba08fc1f504d20a6a055c5b51022078a03dc0e7050a01ec457908100f709ec03d811f015600dc0ca88b105270fbc40884b10467078c2b84195807e08ca08fc07b023e02ac01b860b1f0a0bbc928411f80f600dc01f827b0156047c03a8dd0823f0234305910707da0fbc1f8848905421114226844b052603142fa83ef032a3e1480291fb20e6204425880590716078c33493530b22165c08f42938c161fbc8ef8fd1261101ee03d9061015501ee166827b01562164159807b05250b6e3059282859b09ec05582cd011a0afc30581b525050b3683088590567182c943864123450a866f083c284f7039c13d42998c1602e4918427b84f60a16095806484f747d430580aa833304ac0cc4261804e4f7a0c7c5d1031d094e1728b88848f0c54187420d804e0832114c23f2789017e094805e83df023c114413188ce04c2009c02b002504960928306801f009c007413b8d2204ea055c0ab23de01ec20f82ef00de023c91e9081233a49ec0fc8f7e838f00fc14240ab81560fbc03a848923de49fc925927b247a467420f82b100de0c8c2f1884703a902ae1db91ef01560ce4840924b04a607bc93c40ab883e13940e681c700ca02ac840824700dd071e91e81c704a7420401f9100838f42048ce910124fa071c93d424784a60444123910284a7122c14a93a6848f50949d3842106bd08de10d92348467182c88b423180a62102024c6150c1e012438c925883ef023c037411d9ffe04047bf405f80be04720d9c089043506761589104832f2e5427e850500b5059e048801a810f021c7fd416389fa016a07dc2b104c103b612284570565012611b804900dd0356171925e80b7497402d925a816b001c3c68775111611441228643262e02d415881b280c70ec40fb40498092018c30a80ed01aa0084014860f214a03ec84e40ed81aa0084014804910de03b4307812fa5ae4afc1778f9c81db183c01080290002014c00c80ed03861a941718fa3258e0bbc97140ed80a60064171812e81ab08dc02480d501da397c029800b022a183c852909d016600ec07dc2ef1e5d03b611b804901aa014c00c886f01f6183c30980ec81f7183c020811510b2) (ReplayFast.packedGroup 6 0x317a072d24f01724932062c0c50193023401b80211a99031620f802b068102fe01b885880fb07e493940598006466c001841f005601bc02c841f23da3df4024821f038a49dc1968323046a314a02cc0032336107c037800300b201f47608003083e00ac7be8021011e03740fc927311121b9c0aa81b124ed0166001841f00563df402c806f011e49c403e80531d82000c9378225002a1f7443a8bd51ffa02ae30f81f280fb000c20f802b1efa0164037808f1d82008406e81f9002a49cc3ee87ff0c0e31e401a81430a4e0aa404b83d7017e054202cc41f040a00ac02c8003060a01bc8f68f7d00fa3ff4760844d011e317a03ec00323360264760808f00060ecc00a803703f245c445b876b24e610843db9271017249dc19187070d6e069203bcc37024d00ae03782ef00ee00ac91c4079916a0a9203bc07700564e4203bc02b00ee47ac923815f21fa088c5d640778056000c931402b85de00aa033c0271c3500ae38c802a80bf000c905800305f501660019248805703bc015805900be05bc04783b30052019c72883ed1fba0fc43ba82a300ee010457b4077a4060414900406780522f64047824108a5017e00191fd0006123a02cc02b01de023c02c805f0446019c82d90d1007e07646a640678446023c1d980291ca20fb46a683f10546019c84a81052125019e1d9803f0341017e077802b00b2023c1f68fdd07e2103408d8bd9054600a4a12829d1ca201e431581f50c0602ac8fd8811023e1cfc07890170c16404202cc003247500ae077802b011e000c099805900ee057c033805f06460fb47ee83f10f7a20040d382a703820b140be807d000604cc04787bd034e0704162817d02be0ecc014818905461dd410790ef020a43c202fc15f018a017c87040c582be00a40478fdd0eea0314020860f2189031602f90f480cf00ac077805900ee031408b8c1900520c8c0af80030266023c1ec83ed1fba0fc43de8801261e019c0d380e5054d031601580590192031203bc0770006466a03bc08f005205dc19183ef07da12241f8831d0bc601e442287b90ffa1a6c0d293310d6e1c1a02cc02b01de016407a80030266023c8d2832307da3f743de8801034e0a9c0e082c5042a01dc0ba818e81eb057c102808f00523ab407a86c50446442419183ed1fba0fc43de8801054601e40d281a705e60a9c15782ab06d21adc16b8ef9101e140c6ea40f58052057c0018133011e0f64427832307da3f746a683f10f7a200403381a7054e0704162821500ee03940ba904281cb0b140e08029011e072c072889b15f20a8436a850309fe111c0be8e4d02f503c61c581bf0cd10166001805920c642f4014832301e2088c07a40f180064e6a02cc003038a03c48eb8323037a088c0a6805921b106f60018bc281e303c4111802902ee06c6191800301e905de001927681df00ac0778273064a3f743de832906460ab402f832681df00ac186907904463f7487c87bd052a0ab202cc1c3065a3022015c0ef00b200ac0bb81b102df05bc8d741b182be017c03ec07d21b505de015805905fe461a015c05901de00ac00183b3044605dc17182630636063c868829720b5063e0af90ce80b30164014818f009200ac83983b303620b8c18e82f1240106c602c802901de063c024802b00060ecc0af82e304c60c6c0c4805f076643c4082831d21dd01660c7804901de00ac8fc804920da41cc00183b305c6187c02c805304c60a3c18d809f0b2606c40de90e507de05f424482c510a2178a0ded3a7055a00743db8f02831f03bc01580030766088c0bb802905c6098c18d818f21ee4e9c83b41a1a226041488a418f876600a4111815f1d5a4414082831d220505de015822320e6000c1d982e30c3e01640298263051e0c6c04f858d20ca0d1c87c907902ee4e9a077c02b20e6000c1d980ef237646b48e981330c1e462411182e30c3e098c02c831b051e027c832858d068e09b40bbc01d037903be015907300060ecc02482e30c3e098c02c828f013e16342c980ef042200a418e82f1244903be18d83b305c6000c11180ef2522423c8878029274d03be111831b00a6023c00180ef005203d683f93a721fd03be18d8003223a426c0e193a72166007416281a102a100ae07780f101ea00ac08bd147171d00ae1868115031e045c01593dd23b2182c8f0402ba3f6204408f8631000600aa08bd1fb1022047c1ce83b30d1604f462781d3046500ae08a91a1233e045c0158fd881eb03c4186808f0766012407a83ed07e20a8c13c817708a509e6345813d053248a20bbd1f523de09e48f940f581e20c34014808f07da0fc4151817701ea377c0fad2ad0c164aca07ac0f101de0c3404783ed07e20a8c07a81778c620ecc34a868b027a03dc16d8ed681eb47ec408811f0c623ab48fd8115031e000c1d980f52501045e013811680270b7c00981f481eb03fc04b802b80561cec0c58763179e14a42c68595068e096c38e40f1800649d4001920481df03d407780f102ee3f745ec811b0052509405541d98052464a0bbc15f219e012488285051d5a0ac487686e521e503c607780f5000603c467892a681e3023c0018bc3051605dc014804905620764078922683b3182c0db90b882ef2e9c97e40f183b242ea077c0f500060a147ee880101e203bc0bb829b052503c607891be85372bb49284293a13e)))) (q (q (ReplayFast.packedGroup 6 0xedc00e8101009608a405493f28097012c70582c500b2001405183b700c601bc0418323054e18343ff9101023a00949b5401d813e021c05080a5003a00141db81ae803b001405180591c160b141db801d01534fac023806f03de0c8c60340a580b24fca050c0870332001204fc005076e027c080888d0432382c1628059010e028c9d5926d2212401c023802501121dc43ee87ff10ea030c0829284813f001404393ab0146063c02c83b724da06640d7809f24a606cc803409f805200948114087800a000c2e284e680d7040c927405980b201aa002c7190009013610280d8807b00d402680eb029639ec0504005807a001400c8053010e027c94d82e303a5027e043800500a6006401e8e0b111a08c417182c50432027c8e286f325b6371401480210c1604ba04fc005010e014c01e801905c620d2043c00500a6006401e82e3010e1dcc00c805305c619e2043c00500a600f400c82e30462382c1628087232e497492f8ac30ffe2cfc165408780a600f400c82e30462382c16282c70c2230bc9438d83177d0016043803d24ae20d405b806b007a001404f40918d1e037c048408780d600f404380a9000a027c33c8772813f2234705826f0c5a1a3c13586990d6a073c39d84b70e2a15d42ec833e800b09bc4468e0b000a00f2043c03d010e027c1378e0b111a0b1410c8005232e49741588dc5005200940e59244800b1a2c0ed86030e660af434c86bb0d02001204fc08700d600f403784e7232e4bd487d809f02be491204fce0b058a03e406982511ff221ec92e408780d600f49d580a90c5a021c03785c50d1e09ac067826f1c16223497a8699058a086434186b5039e4f5c39d80e1013e1c5c11f816520aa4eec6e280d70339021e01e80a90c5a4eac035826f1c1622341df82c5043201bc2ea868f04d64bd434c80df0d061ad40e7823b0e76038404f8717010e039c0b281c903e202941b38dc4815302dc01e40918c6222aa01ec0a9247600f4054809100de382c162927724c60c8c15381410ffe0704423933902a502a638c8091007a04540549245007a045491a925300de14042998e6308a902a6048803d1c160b140549255246e49848af808f283e050415381c10ffe054c423883c815302a40488f0b007a01bc70582c500a6002c06e8455064614c429982a70ffe211c9a284eb09fa0f5c222940121fa4bd493540dd9c160b14137803d002249b409491090a664eec083933f004a00840e0875f0e2219d201cc0530016008401c40a9a32e024470582c5234a01bc8c981bd05121152048c03d00b309bc70584af0c66310c6ee8172807b1c6401e404fa4760164931403d812200f4035806f038a0cb402781af01524b7430692f8809f382c162826f01ba081404392772476495c7fe92630646050401282a719a61ffc3fd836d26d622cc1328709009e1fc2054d23b06462892048c1e1007b1c6403581c5007a382c19682c501220d5c51281af24aa48dc7fc82a7109a20ba048c03d015200a4035806f111a086470582c5065a09bc0e28161034609ac97a81a5012206bc0708663144a042c1918f751dde36541fb8a96834b00a404381f121ee0c8c15387ff037e43f20d1c029034618440df87ff274a49020d1d239034649aa0b0c03d015201ac037820925ea49b40b0815f2211058601493bb21ed02a68cb806b1c160b1403791a5037a01bc0d880a903f61ffa054d3a5232500f638c803d03ba01ac0e280dd040a0cb40f9826f1c16223403782c50432021c054923724723fd401293bb21ee06ac33c40a986460a9c22a90b319a61ffc3fb85a906da09943dd934526661fc40d284eb0fa20b4c2c2854303ae1434299816103fa02a47fc4087811e021a01ec1dd00d607cc929926122da49b49219007011e00949dd91091c164bd4162928b0a620b24276933f007a21943af8801014e030a0f9c32d038a024407c803100360a5451241dd8e3211cc13592f503ba01bc0de9196836306c48e141e19ac247120ecc61124a1060e0c191ac83a7184495440e9805a03a473d822f158a10642ab84e0839703e47fc41bf811e211c9a28771280a178a0ded1a52326382c97a82c5158e433a0d8d1ab23a2473c0d1c53108a9068630892fe812b184404a418f807a011c7a3406b80d61faa0b5c60d25850256306913a80d70254257826f00d62dfa083c0470a6605aa035c10700d6084a01cc0390165060e02c91ca82f30b949e581ad03c205e20b3d195022a466a092c3230559007600e8167024906060d58c29102608720bec2c50fb105ee3468b7882ef149c5e641198016004408c818082df119c32341278066055a06cc41f03ee036438c81270042031420f802b04fe01940b7820b1a9a00e4821416f82520b940bc41278e32031420f806f1fba1ef4111802b00060ecc7938f37055a0c6c0d1875e80cb019407482e520ce4f2a06cc41f03ee05dc0b78059000605ec09980211a9a00e401b83ed07e2049c06c818302423f020bdc17702de00846a6803921ca04a406c4177883e07dc20f802b018a05d40b780211a9a00e401b8719208505d609483ed05ca1dda0b7c41f0056000c0b78f650266036417e416f80b2107c037802b018a088c0b7815f1e6d05be20f802b1eed031606287191671046e059806e822f02340fc40f587e22a5a078d003210a1134077c029011a) (ReplayFast.packedGroup 6 0x325201fcff9010a009417982cf03aa1fdc1288771036a00fc92e90fb03da376a034c00d1ff20094000802f008e01c41ab925d028e03ec92d823d08ce096409c81310456093c2cb833a808f0ed4026401f9ff2021492c801f008e09d492d82b102de4972033c00d00024982026c12b152500560068001002a01347fc8085248a0454033800922be0d5c0af818921f649740c580e91022047c160814f029213f40d4828309d5019e08a83b5152501367bc801f9ff249640259244802b003400f8f791ff2021400a87dd24b2011c11c925b24ba119c0bb401f8002003493083b5005e18cc7fc8025009a0924302811908ce08ac8af835709fa4ea44368ef921f60aa4390801f01e501367fc802524b6457c1ab93a9028e43ec053925c80970214012804a801b003483b800d101600ac7ba80c924710036006880b009a41f2022c32300ce0a9a006c80b008a000c0008069005204cc03f80370102013493283fd044a002c7fd8031019601bc04183230d7a09d400687b90139002e01b800a8103081406c926c80ff00ac04f4069809a491a033c17d034d014e0948276801702140054045901600ac10280d9013e019c7fd804500a5019e04281f901010196045806e80a72f540fc92690c0e02aa023c021010a091432e401f81ee19a412d80bc801b00dc03f400b821a2a5a000c001246e000483b880b247202947ba919300de00841334001801a00048cb800302ce000c029801905de011c0c190591ea600dc8a08f4d03861a9417191a280030034005907b00a6006400f80010596457c09581c324ae1a9406a401f80a6007c1269256803f014c00c801f01a901760298011096a11a40e88440803f457c9b982ca8017002c00880030196017483c80650056491c00f820b1eed019600880030016032c029810906190176023863100a600646c380c51759011e029800b002218d424083ef094a0fb40c880b0807b00a40108f90801b00348cb90590006466c01e919505724664015808d1ea6224401b8775105a35448d08855271e467a01ec00d232e02948a58bd50c620ecc347825f04fe361c30f80911c56224c034806504d200f200dc08527dd003600d804700ba0294006806702b605648014067809a034c934400d8286020c006815b1f5e07e478b400d8562050c0418035013e00840fc8067210241f410b80c50446003204fc04d1ef5017600d805d013e034c92e409f9ef241ec0a1808303f101760238ff90036015c92c860b00ba497a023c01b01320094023814301060294033804d013e41f40ac9084813f202c040c0251ef649a49328037021a16fc11280f480cf0ac40a18083006a02040fc9081044a37141628066810301344058f7a808f006c040925504e2006c01a907b010a009415881c721f6011c04f40818036050c04c814480cf08540d682470475011e1588695004a02640c580a08037011c0338081016a0294061803102ae01bc00d90791eee007c133924680370ecc018801b0106055c03780291d5a057c05b8855018205d40628f7b20fa45c400a8bbb0fba1ffc27e8c7905522fd40c68e3e8183410c79b90fd0182440a061cff71f5e3c5c756900310aa4004060880b1ff5030622580ee816b013c13b8ffc8103011c033924520f6495c7fc80811ef200dc018802902ae495404681170ed6210c8af93b12812058a040c04724ae020487d815f22bd02060c5808124ba004c054c2c1179d02069fd82b10052209a009c18b23f6004a033c04701020ecc054806720f23ddc04281f9002a03943ee8245114e492a033c80b004a1c040278ead0182057c19780cf10aa019c83e9083011202d2033c08500ce030c7bd4067804a001c41180b500ce3e041fe9278819f026493480f11f05030605b8855018205d40628f7b20fa030ea099266818343f48218f3703ce440a05bd269220a05d406240a981020296405802a81030094922907b010a02047bc80370ece1e1c10692588103011c92b924501020ed48af815f21f6029492e818b005a41ec0428025013247ec16f80b924b6094422b811f073a0b049938149043206a49fb8874814b062c016802501321a5415880a183be4c9c10c8dc5058a2e22040c02d20f602140129255089a020487d803f00c6065a040d255089a00b40128099031620448fd811f073a4c9c10c825d24ba0b040a784fd1bad012e01b877b0419011e02380031bca4952023c0470096000c92f800307e5012e012804b00060204922907b089a000c19a821b007e43ea040c099083e0edc01a8097184d011e0018047030243ec1168080813f07e47bc40818096000c1db924520f600a401f80070ee20afc99987ff24b603046fe8c62808f1a4c0238dcb00961a4c00183b7049a49147fc907b21f600c440881eb003605742e9863f1bf2020492d8c630d020e2c0fc82811ef21cec08f4081902200a400182c3066200dc7308f790552062c5e7811e808f0884023404b800602340479050808f0934863800324be491483d8029036e00fc15882bf18c50076002812b003a00141db8047035e3fd2023c005010e028c00e90f7008e016491c804b004a022411b805924720224012888d04321a4406f8081247d012e8c9801d810e0014025801c80c70094076404b8d2209bc31881e9027622aa00ec0050256027c70582c500b2001404380a32756)) (q (ReplayFast.packedGroup 6 0x6d4004808300a1003e00580070002005c0078ad50fba1ffc6fe80430eea21941da860d24f6041493e933d24dd003e0178060800f000400b800700ca003c021806724cd003e007806500861dd442480c727e5003e0328068800f001c0058001001e022c319804b00ae07a4348824a801f00049ff80010016005c003800f008600b4095827700c64c42007c00f01164572007c16b00862b543ee800f0256015a007c767181e004410c821304d2003a008c8751fed003e0168215264e0b140bf818b21f23c448ae40078022005c0058001000e4f040c38043001e019c951400f8eea02bc91c4007a476001c042923500363fd2003d3c1022a015c91f8043000e04547fa82450066115c154802d001d0046000803d002101ae04693f280d3010c30692b700cf1244995403d807a4edc00040618116458a01ec001001618cc0218017005e2b543ba876b0fba1ffc3c78dfd18f20aa4308860d005a00f408a8d4900ae13f40a8814f0352062c030815f1f9e09848b340619f860984881403d807a493a017c08b0096457400dc11500ad005e00f80150036002c0008017005e023420f804300de4c3c4248051171a111405d40178036002c000801727e5014e56a87dd0ffe37f49dc4017807e005c025805195aa01363ee87ff1bfa391200dc0150036000420f8f0500dd006e00a800b0036000401f93f2808b49ac082926880370004005801b00a62b543ee87ff1bfa0114973846702ee49ca022c04300a61dd44328ad50ffe1f740178611008a01bc6fe862b0762025c41880ff069a34ec07e912e808b119c575822a8037002c000802f008a006c56a87dd009a07fc101821905620854109837904d24c9c0c9818b05d649cc303812324c5011600583b1000201140378097106203fc87e404580962b543ee87ff1bfa01440178633110601142a681ff043208541098269264e064c0c582eb033e45a2022c831008a029c30381230129011656a87ff0fba37f402186bd0f72018488283e1008a4a22030cad50ffe1f746fe8611044e4a1a029c08301160924037404d863249c2025c28d00e9011e0428ffa807b492c066927c806702149f2400b8016007e78580008017002c000802110d500566b98000801700046b98001001600460378043261e212400a93f2801b3c1495c400b80161f34000400b8002010c04586bd0f724c3c416800d076a21ac008809b040e13f4222845d00161a3431980f70c1a171493f813f024a4402005c86b00864c3c416809b09fa022c103844508ba0fdc41087ff0fba37f49448323054e0b1410a812b04ee086400590028023000400883e7002f1a341da86070c6603da008c8210ffe1f746fe801107f249ea008c06b012649ec80182250015003600080111bd20004006801122ba045400b90c90c2205e48b54017822a09dc03a81f0802300040068011002e492400f8ffd009649ba00fc6330116010c03e86bd0f720ed4018809304ee0184118888917ce04940d040178086022c35e87b910421ffc1da8017003e18bc3018be7006602e40ec81150c220114945403387ce057c04a401f803e04a402980330c2205e49419413200900ce308817924a1007e04583e702be0454103910304ee115c7e140178086022c35e87b910421ffc0198637002e04a4022805303f2493c801861100963b5c00f40338116005c02981f9249e4a04a099002802f022c0fc924f02be4412008cf7d000200347bb815f022a3cdc0bc8bdc801b000400b800d0022149c303934f079a1114233854d00ea21f432e8fd6801b00342938607269e0f3422284670c0e18441da8633021e4a0ca089004801b00341588e44802345a431981f9002201d200fd28902124a1a00bcf4b003e3df41ec8831002e3cda00fc043050e0ac47c140158922178a006c8211b4900261db804c800300248cb80010012464a000c00920b20024405806f00020cb400683230006071400a822322950056037814d1812070c867400d801200048d24009801a002491b40138f721ff40224009801a41ec01983b7003e0004006800900ce01341ab806f012e004c014803d002a011c60b401382564e9c87d80a30316004c92f81b901522f3c17b925d055213f4730807911720612023d259248a182c06f869124bd00f692e817b2489007e000800d001200cc930812b24aa0d5c0378047007a05ec00f4047a74e3de405f87ff116e0a9c38486d124be060487d4033801a0024000803300ce495492c81c506ae01bc1968047011a05540f181c3058a05c46044047a1f6094ca0e4033801a495c033800d0012495401980211ef100ce7bc808d006e1dd443284eb1092109c2c082c90a864cac249848d017e22dc4808e9d0f662b3457080330b0202fc3ff87dd011a07e463c832b0a1a0a8c09a40338e0a1c1c1b286cf01a100260048033025609da019c04700120034019924524ae045413b4033806611a4303852707ad0176045876b0f6e0ad43f44047801a457c000800d0012024c1da941f008e013400f4047801a0004004804700ba015c922811524ad0176000800d283e007a023d41f003e00fe02b863300b9007e0458f790376497200ac8032661004602e8126801300347fc801524ae49640338001003e3de40349245008e0024008915f06ae0cb4074803f056249740da811324b6094412b843308ae) (q (ReplayFast.packedGroup 5 0x5ec92e82b1009a08647318dc4809b015400940198006004c026804b00a63fe492a806f00aa086400c835700f500660128003105e006441f84fd2666080443a82b100b5015644680008097004c00083b7009501360268013826e004a029d3eb000643ea016cffb048a499a009c02d000647a2005c00b0025013e005804e8097002c0d740498016049a021c00b024100e607c800b8016139402480590096019402c80610092014c02c80630092010c8f9806105de017402a8067056200e47b082171016005a01cc05900920184036803923d5019e02c80492305010e02c8049230601840218059009220ec01c91eb085a0fba01cc06105de0164024800b00aa107c03780391ec1014e029918e80cb182c031c05900c5014e062805280c701248f7406180c2002c272800523d2012600e805d00aa0184005811500c6012430792c9256a45cc19188090e324272031c00b022a0bfa030c059026d017691e860f23ca016600584e50009002e095800523da0074389923b00160b6202bc71900110156094812b20ea00148714053901647aa028ce5323d6113402883b30d1204f48c191ef089a026496293cf014a3d82028d1f3101647ac9ba914e809f0c8c045816900b9013602c8000809747b408a91e6808f185402480090e021c648cb804924c1010e1d9819a807f115c761403d839a491a009c0130d7900ce2959236805f02242268c6c804f11340448027265900b6001801e803b007c4058243003600ac01a860f003a3dfc01d8021005a181c08d402da47a49ec016827d00e6020c0b69100805b49ec158923c80530654023907c803f1854752401d8c1e202c932401b8006013a00cc08901b5005e0f291ea802b023c0884011803a0002007c0870001003620f802a8017000c0994005800a0002004c2430002460a003c003232d000600093ab002a007c0008007001a0004007849100160044004800700de2df4306805524fe0c8c3b781c32201004600093b70016000400785c50c1a10e429982532201003e00493f30001002600380010012003601483e68013002c01f8001000e00949884007800235cc00f8007000200340da8009008621640264009801a001c0da800900020194029400d8012001c00b800b0002003403593b7001e1244008400f822a2b546d282a900861dd4416862b07b2175401680530c061a2498580e9023e1cfc36082bb09fa0d541e282b702920fd40c5912c801b4924021800f15aa1f743ff8dfd277a184492883d91b4a0aa40068603020a1a2400c930b01d2047c39f86c109fa4ec4037400d801a01ba008c0432655003e04692468013002c0038001001e) (ReplayFast.packedGroup 4 0x3000a004c405800d0012004c015801b0002002c00380771ef5001e01d8007005e4662003c0990c260ecc10f8007001e00a444380ad07e20114016803f24cd003e13e82d5008a00b2005c3d900663dd4003c03b004d0006000800d002600ac13d83d9001600cc7ba803b000e3532005c06f00260034000802b04f6002c38c907d052200546a6400b8026003400d800902be011c000802b04f6010404590a9001644247e18031009d002e0058fdd24d900360018009002647b400791eb00a200347f28f610086008c8a7826720d1003e40580128013002400091e680130004009812d000248d420f80010026017c015804724a609ec7bb803b001200c4021915d009e41e2004c03b083e00f46a640018012004400e91e905de0002004c3d900220022000c003000a00240008056801300746d840018002002400e8fe48013000400e8db11ec2202c00b8009006e4a7a004c01d101647ac0128d4c80030004007801d00020064024801f0072010c0049069006a47ac04791ef23ca3d841128021006e038c12a80b2807300046d8401f800200741778db0803301bc8aa880b0de9004e00f8db08023000c002400f800600748f6400180720002003ceef22b5000e0098003001e028c0089237000e004c000800300963fe40128019248a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34921 : (runProg 6 (evenMask 217) (s34921,get4 s34921 0) p34921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h9 h10 h21 h45 h50 h51 h57 h67 h74 h77 h82 h85 h89 h107 h116 h119 h127
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s34921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3561,(R (R Z6977 u21 21) u85 85),(R u1 Z3 1)⟩,⟨(R (R Z907 u17 17) u50 50),Z4478,(R Z7583 u89 89),(R (R Z907 u17 17) u50 50)⟩,⟨Z1843,Z5255,Z1843,Z1843⟩,⟨(R (R u113 Z2521 113) u115 115),Z6030,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩⟩,⟨⟨(R Z192 u67 67),Z3763,(R (R (R Z7112 u21 21) u85 85) u116 116),(R Z192 u67 67)⟩,⟨(R u32 Z1216 32),(R (R Z4708 u45 45) u127 127),(R (R Z7679 u21 21) u85 85),(R u32 Z1216 32)⟩,⟨Z1973,Z5432,Z1973,Z1973⟩,⟨(R u119 Z2869 119),(R (R Z6402 u21 21) u85 85),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z346,Z4050,(R (R (R Z7337 u21 21) u85 85) u116 116),Z346⟩,⟨(R u32 Z1430 32),Z4950,(R Z7834 u116 116),(R u32 Z1430 32)⟩,⟨Z2139,Z5599,Z2139,Z2139⟩,⟨Z3105,Z6648,Z3105,Z3105⟩⟩,⟨⟨(R Z586 u10 10),Z4270,(R Z7487 u77 77),(R Z586 u10 10)⟩,⟨(R u32 Z1628 32),Z5063,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2359 48),(R (R Z5746 u45 45) u127 127),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3339,(R (R Z6824 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,Z6999,(R u1 Z38 1)⟩,⟨Z993,(R Z4530 u107 107),Z7610,Z993⟩,⟨(R (R (R Z1892 u33 33) u45 45) u53 53),(R Z5297 u127 127),(R (R (R Z1892 u33 33) u45 45) u53 53),(R (R (R Z1892 u33 33) u45 45) u53 53)⟩,⟨(R u51 Z2638 51),(R Z6126 u89 89),(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z257,Z3854,Z7135,Z257⟩,⟨(R (R Z1275 u9 9) u17 17),Z4775,(R (R Z7706 u89 89) u116 116),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2010,Z5473,Z2010,Z2010⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6461 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z391,(R Z4098 u107 107),Z7359,Z391⟩,⟨Z1478,Z4981,Z1478,Z1478⟩,⟨(R u74 Z2178 74),(R Z5626 u107 107),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3158,Z6729,Z3158,Z3158⟩⟩,⟨⟨(R (R Z640 u9 9) u45 45),(R Z4312 u127 127),(R (R (R Z7509 u21 21) u82 82) u85 85),(R (R Z640 u9 9) u45 45)⟩,⟨(R u96 Z1651 96),(R Z5122 u45 45),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2399,(R Z5809 u45 45),Z2399,Z2399⟩,⟨Z3397,(R Z6871 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3663,Z7055,(R u1 Z100 1)⟩,⟨Z1108,Z4578,(R (R (R Z7641 u21 21) u85 85) u89 89),Z1108⟩,⟨Z1922,Z5342,Z1922,Z1922⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6252 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z283,Z3876,(R Z7160 u116 116),Z283⟩,⟨(R u74 Z1352 74),Z4904,Z7752,(R u74 Z1352 74)⟩,⟨(R u48 Z2038 48),Z5510,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2997,(R (R Z6483 u21 21) u85 85),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z500 74),Z4154,(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),(R u74 Z500 74)⟩,⟨(R u32 Z1533 32),(R Z5006 u107 107),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2242,(R Z5658 u45 45),Z2242,Z2242⟩,⟨Z3206,(R Z6773 u116 116),Z3206,Z3206⟩⟩,⟨⟨Z724,Z4362,(R Z7530 u82 82),Z724⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z5186 u45 45) u127 127),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2463 48),(R Z5852 u127 127),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3452,Z6919,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z163,Z3703,(R Z7087 u82 82),Z163⟩,⟨(R (R Z1170 u21 21) u55 55),(R Z4650 u107 107),(R (R Z7659 u21 21) u85 85),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1953,Z5380,Z1953,Z1953⟩,⟨Z2781,(R Z6324 u77 77),Z2781,Z2781⟩⟩,⟨⟨Z309,Z3986,(R Z7319 u82 82),Z309⟩,⟨Z1404,Z4933,(R Z7784 u116 116),Z1404⟩,⟨(R u112 Z2074 112),Z5548,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R (R Z3051 u107 107) u115 115) u127 127),Z6536,(R (R (R Z3051 u107 107) u115 115) u127 127),(R (R (R Z3051 u107 107) u115 115) u127 127)⟩⟩,⟨⟨Z530,Z4214,(R (R (R Z7426 u21 21) u77 77) u85 85),Z530⟩,⟨(R u32 Z1574 32),Z5034,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),(R (R Z5697 u107 107) u127 127),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6806 u21 21) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z773 u77 77),Z4434,(R Z7564 u82 82),(R Z773 u77 77)⟩,⟨(R u51 Z1775 51),(R Z5217 u45 45),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2481 112),Z5934,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3515,(R Z6954 u82 82),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3569,(R Z6982 u89 89),(R u65 Z20 65)⟩,⟨Z944,(R Z4490 u107 107),Z7589,Z944⟩,⟨Z1848,(R Z5263 u45 45),Z1848,Z1848⟩,⟨(R (R Z2574 u82 82) u116 116),(R (R Z6054 u21 21) u85 85),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3816,(R (R Z7117 u21 21) u85 85),(R u1 Z201 1)⟩,⟨Z1224,(R Z4726 u127 127),(R (R Z7686 u21 21) u85 85),Z1224⟩,⟨Z1977,(R Z5437 u107 107),Z1977,Z1977⟩,⟨(R u113 Z2921 113),(R Z6425 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4060,(R (R Z7342 u21 21) u85 85),(R Z352 u67 67)⟩,⟨(R u96 Z1444 96),(R Z4960 u107 107),Z7846,(R u96 Z1444 96)⟩,⟨(R Z2158 u10 10),Z5606,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R (R Z3131 u45 45) u53 53) u57 57),(R Z6672 u116 116),(R (R (R Z3131 u45 45) u53 53) u57 57),(R (R (R Z3131 u45 45) u53 53) u57 57)⟩⟩,⟨⟨(R Z591 u10 10),Z4278,(R Z7494 u82 82),(R Z591 u10 10)⟩,⟨(R u32 Z1636 32),Z5078,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),(R Z5768 u107 107),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3353,(R Z6829 u89 89),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,Z7004,(R u1 Z45 1)⟩,⟨Z1014,Z4546,(R Z7618 u116 116),Z1014⟩,⟨(R (R (R Z1897 u33 33) u45 45) u53 53),(R Z5304 u45 45),(R (R (R Z1897 u33 33) u45 45) u53 53),(R (R (R Z1897 u33 33) u45 45) u53 53)⟩,⟨Z2648,Z6142,Z2648,Z2648⟩⟩,⟨⟨Z264,Z3862,Z7142,Z264⟩,⟨Z1307,Z4819,(R Z7716 u89 89),Z1307⟩,⟨Z2016,(R Z5483 u45 45),Z2016,Z2016⟩,⟨Z2975,(R (R Z6465 u21 21) u85 85),Z2975,Z2975⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4110,Z7368,(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z4986 u45 45),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2183,(R Z5633 u45 45),Z2183,Z2183⟩,⟨Z3179,Z6738,Z3179,Z3179⟩⟩,⟨⟨Z671,Z4326,(R (R Z7513 u82 82) u89 89),Z671⟩,⟨(R u96 Z1655 96),(R Z5143 u45 45),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),(R Z5816 u127 127),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3432,Z6885,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,Z7066,(R u1 Z104 1)⟩,⟨(R Z1119 u21 21),(R Z4588 u127 127),(R (R Z7645 u21 21) u85 85),(R Z1119 u21 21)⟩,⟨Z1929,Z5353,Z1929,Z1929⟩,⟨Z2768,Z6276,Z2768,Z2768⟩⟩,⟨⟨Z289,Z3880,(R (R (R Z7295 u21 21) u77 77) u85 85),Z289⟩,⟨Z1370,Z4921,(R Z7758 u116 116),Z1370⟩,⟨(R u48 Z2045 48),(R Z5515 u107 107),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3005,(R (R Z6488 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z506 74),(R Z4170 u45 45),(R (R Z7406 u77 77) u82 82),(R u74 Z506 74)⟩,⟨(R u96 Z1547 96),(R Z5015 u107 107),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2249 48),Z5669,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3232 u55 55),(R Z6780 u77 77),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z738,Z4374,(R Z7534 u82 82),Z738⟩,⟨Z1749,Z5193,Z1749,Z1749⟩,⟨(R u48 Z2468 48),(R Z5863 u45 45),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3458,Z6925,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z167,Z3710,(R (R Z7095 u21 21) u85 85),Z167⟩,⟨(R u119 Z1181 119),(R Z4670 u127 127),(R (R Z7664 u21 21) u85 85),(R u119 Z1181 119)⟩,⟨Z1957,(R Z5389 u127 127),Z1957,Z1957⟩,⟨Z2785,(R Z6340 u77 77),Z2785,Z2785⟩⟩,⟨⟨Z321,Z4006,Z7324,Z321⟩,⟨(R Z1408 u89 89),Z4937,(R Z7803 u116 116),(R Z1408 u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5567 u45 45),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3075,Z6561,Z3075,Z3075⟩⟩,⟨⟨(R Z534 u9 9),(R Z4230 u107 107),(R (R (R Z7431 u21 21) u77 77) u85 85),(R Z534 u9 9)⟩,⟨(R u32 Z1578 32),Z5040,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,(R Z5706 u127 127),Z2329,Z2329⟩,⟨Z3320,Z6810,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4444,(R (R Z7569 u21 21) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1812 u107 107) u115 115),Z5233,(R (R Z1812 u107 107) u115 115),(R (R Z1812 u107 107) u115 115)⟩,⟨(R u112 Z2485 112),(R Z5970 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3533,Z6961,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,(R (R Z6986 u89 89) u116 116),(R u65 Z28 65)⟩,⟨Z967,Z4502,Z7596,Z967⟩,⟨Z1859,(R Z5271 u107 107),Z1859,Z1859⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6084,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R (R Z7122 u89 89) u116 116),(R u65 Z221 65)⟩,⟨(R u96 Z1236 96),Z4734,(R Z7690 u89 89),(R u96 Z1236 96)⟩,⟨Z1990,(R Z5449 u45 45),Z1990,Z1990⟩,⟨(R u113 Z2933 113),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z359,Z4070,(R (R Z7347 u89 89) u116 116),Z359⟩,⟨(R u96 Z1451 96),Z4971,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2166 74),(R Z5612 u45 45),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3150,Z6712,Z3150,Z3150⟩⟩,⟨⟨Z601,Z4288,(R Z7500 u82 82),Z601⟩,⟨(R u96 Z1643 96),Z5093,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),(R Z5781 u45 45),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3378,Z6839,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3645,Z7011,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1036 u82 82),Z4558,Z7625,(R Z1036 u82 82)⟩,⟨Z1905,(R Z5312 u127 127),Z1905,Z1905⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6152,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z269,Z3868,Z7147,Z269⟩,⟨Z1316,(R Z4854 u45 45),(R Z7725 u89 89),Z1316⟩,⟨(R u119 Z2020 119),(R Z5493 u127 127),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2985,(R (R (R Z6469 u21 21) u85 85) u116 116),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z488 74),Z4126,Z7375,(R u74 Z488 74)⟩,⟨Z1519,Z4994,Z1519,Z1519⟩,⟨Z2203,(R Z5641 u107 107),Z2203,Z2203⟩,⟨Z3184,(R Z6764 u77 77),Z3184,Z3184⟩⟩,⟨⟨(R Z693 u10 10),Z4336,(R (R Z7519 u82 82) u89 89),(R Z693 u10 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5164 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2429 112),(R Z5834 u127 127),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,(R Z6890 u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3675,(R Z7073 u77 77),Z152⟩,⟨Z1141,(R Z4618 u127 127),(R (R Z7650 u21 21) u85 85),Z1141⟩,⟨Z1934,Z5365,Z1934,Z1934⟩,⟨Z2772,(R (R Z6294 u77 77) u82 82),Z2772,Z2772⟩⟩,⟨⟨Z294,Z3884,(R (R Z7309 u82 82) u89 89),Z294⟩,⟨Z1376,Z4925,(R Z7770 u116 116),Z1376⟩,⟨(R u112 Z2058 112),Z5525,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z3017 51),(R (R Z6492 u21 21) u85 85),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u74 Z510 74),Z4190,(R Z7413 u77 77),(R u74 Z510 74)⟩,⟨(R u96 Z1557 96),(R Z5020 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2259 48),(R Z5679 u127 127),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3236 u55 55),(R Z6793 u82 82),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z742,Z4386,(R Z7545 u82 82),Z742⟩,⟨Z1760,Z5197,Z1760,Z1760⟩,⟨(R u112 Z2473 112),(R (R Z5867 u45 45) u127 127),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3465,(R (R Z6935 u77 77) u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z184,Z3719,(R Z7101 u116 116),Z184⟩,⟨(R u119 Z1194 119),(R Z4686 u107 107),(R (R Z7668 u21 21) u85 85),(R u119 Z1194 119)⟩,⟨Z1962,(R (R Z5403 u45 45) u107 107),Z1962,Z1962⟩,⟨(R (R u119 (R Z2834 u115 115) 119) u127 127),(R (R (R Z6354 u21 21) u82 82) u85 85),(R (R u119 (R Z2834 u115 115) 119) u127 127),(R (R u119 (R Z2834 u115 115) 119) u127 127)⟩⟩,⟨⟨Z328,Z4014,Z7329,Z328⟩,⟨Z1413,Z4941,Z7816,Z1413⟩,⟨Z2128,(R Z5583 u127 127),Z2128,Z2128⟩,⟨Z3082,Z6589,Z3082,Z3082⟩⟩,⟨⟨Z544,Z4246,(R (R Z7441 u77 77) u89 89),Z544⟩,⟨(R u32 Z1582 32),(R Z5045 u107 107),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,(R Z5720 u45 45),Z2338,Z2338⟩,⟨Z3325,Z6816,Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4454,(R (R Z7573 u21 21) u85 85),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,Z5240,Z1818,Z1818⟩,⟨(R u113 Z2509 113),Z5979,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3542,Z6966,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,Z6992,(R u65 Z32 65)⟩,⟨Z989,Z4516,Z7602,Z989⟩,⟨(R Z1868 u116 116),(R Z5280 u45 45),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u51 Z2634 51),Z6118,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z247,Z3832,Z7129,Z247⟩,⟨(R u96 Z1244 96),Z4751,(R Z7697 u89 89),(R u96 Z1244 96)⟩,⟨Z2004,Z5462,Z2004,Z2004⟩,⟨Z2959,(R (R Z6457 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z378,Z4082,Z7353,Z378⟩,⟨(R u96 Z1458 96),Z4976,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2171 74),(R Z5619 u107 107),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3154 u127 127),(R Z6720 u89 89),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z621,Z4298,(R (R (R Z7504 u21 21) u82 82) u85 85),Z621⟩,⟨(R u96 Z1647 96),Z5102,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),(R Z5796 u107 107),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3392,(R Z6850 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,(R Z7025 u116 116),(R u1 Z90 1)⟩,⟨(R Z1040 u116 116),(R Z4568 u107 107),(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z1040 u116 116)⟩,⟨Z1912,Z5331,Z1912,Z1912⟩,⟨Z2748,(R (R Z6245 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨Z276,Z3872,(R Z7152 u116 116),Z276⟩,⟨Z1329,(R Z4878 u45 45),Z7745,Z1329⟩,⟨Z2025,(R (R Z5502 u45 45) u127 127),Z2025,Z2025⟩,⟨Z2993,(R (R Z6473 u21 21) u85 85),Z2993,Z2993⟩⟩,⟨⟨(R u74 Z495 74),Z4146,(R Z7385 u116 116),(R u74 Z495 74)⟩,⟨(R u32 Z1523 32),Z4999,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2209,(R (R Z5646 u45 45) u127 127),Z2209,Z2209⟩,⟨Z3192,(R Z6768 u89 89),Z3192,Z3192⟩⟩,⟨⟨(R u74 Z714 74),(R Z4346 u107 107),(R Z7523 u82 82),(R u74 Z714 74)⟩,⟨Z1712,(R (R Z5178 u45 45) u107 107),Z1712,Z1712⟩,⟨(R u48 Z2458 48),(R (R Z5842 u107 107) u127 127),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3446,Z6894,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z159,Z3684,(R (R (R Z7083 u21 21) u82 82) u85 85),Z159⟩,⟨(R Z1145 u85 85),Z4634,(R (R (R Z7654 u21 21) u85 85) u116 116),(R Z1145 u85 85)⟩,⟨Z1945,Z5375,Z1945,Z1945⟩,⟨Z2776,(R (R (R Z6304 u21 21) u77 77) u85 85),Z2776,Z2776⟩⟩,⟨⟨Z298,Z3976,(R Z7313 u82 82),Z298⟩,⟨Z1394,Z4929,Z7779,Z1394⟩,⟨(R u112 Z2067 112),Z5543,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z3046 u107 107) u115 115) u127 127),(R Z6525 u89 89),(R (R (R Z3046 u107 107) u115 115) u127 127),(R (R (R Z3046 u107 107) u115 115) u127 127)⟩⟩,⟨⟨Z518,Z4204,(R Z7422 u77 77),Z518⟩,⟨(R u96 Z1561 96),(R Z5028 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),(R Z5687 u107 107),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6797 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z768,(R Z4418 u127 127),(R (R Z7554 u82 82) u116 116),Z768⟩,⟨Z1765,(R Z5203 u45 45),Z1765,Z1765⟩,⟨(R u112 Z2477 112),(R Z5872 u127 127),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3491,(R (R (R Z6947 u21 21) u82 82) u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3759,(R (R Z7108 u21 21) u85 85),(R Z188 u67 67)⟩,⟨(R u32 Z1206 32),(R Z4698 u45 45),(R (R (R Z7673 u21 21) u85 85) u116 116),(R u32 Z1206 32)⟩,⟨Z1969,(R Z5417 u127 127),Z1969,Z1969⟩,⟨(R Z2861 u55 55),(R Z6370 u82 82),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z335,(R Z4028 u107 107),(R (R Z7333 u21 21) u85 85),Z335⟩,⟨(R u32 Z1420 32),Z4945,(R Z7822 u116 116),(R u32 Z1420 32)⟩,⟨Z2134,(R Z5592 u107 107),Z2134,Z2134⟩,⟨(R Z3100 u116 116),(R Z6608 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z562 u67 67) u107 107),Z4262,(R Z7465 u77 77),(R (R Z562 u67 67) u107 107)⟩,⟨(R u96 Z1603 96),(R Z5053 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2345 u77 77),(R (R Z5738 u45 45) u107 107),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3331,(R (R Z6820 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4468 u127 127),(R Z7578 u89 89),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,Z5248,Z1828,Z1828⟩,⟨(R u113 Z2517 113),Z5996,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3555,(R (R Z6973 u21 21) u85 85),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R (R Z6979 u21 21) u85 85),(R u1 Z4 1)⟩,⟨(R (R Z908 u17 17) u50 50),Z4482,(R Z7585 u89 89),(R (R Z908 u17 17) u50 50)⟩,⟨Z1844,Z5256,Z1844,Z1844⟩,⟨(R u113 Z2553 113),Z6040,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3764,(R (R Z7113 u21 21) u85 85),Z194⟩,⟨(R u32 Z1218 32),Z4710,(R (R Z7680 u21 21) u85 85),(R u32 Z1218 32)⟩,⟨Z1974,Z5433,Z1974,Z1974⟩,⟨(R u119 Z2870 119),(R (R Z6404 u21 21) u85 85),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R Z347 u67 67),Z4054,(R (R Z7338 u21 21) u85 85),(R Z347 u67 67)⟩,⟨(R u32 Z1431 32),(R Z4951 u127 127),(R Z7835 u116 116),(R u32 Z1431 32)⟩,⟨Z2141,Z5600,Z2141,Z2141⟩,⟨Z3109,(R Z6656 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R Z587 u10 10),Z4272,(R (R (R Z7489 u21 21) u82 82) u85 85),(R Z587 u10 10)⟩,⟨(R u32 Z1630 32),Z5064,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2360 48),(R Z5749 u127 127),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3341,(R (R Z6826 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,Z7000,(R u1 Z39 1)⟩,⟨Z999,(R Z4534 u45 45),Z7611,Z999⟩,⟨(R (R Z1893 u33 33) u45 45),(R (R Z5298 u45 45) u107 107),(R (R Z1893 u33 33) u45 45),(R (R Z1893 u33 33) u45 45)⟩,⟨Z2645,Z6132,Z2645,Z2645⟩⟩,⟨⟨Z261,Z3859,Z7137,Z261⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z4779 u45 45),(R Z7707 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2013 119),Z5474,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6462 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z403,(R Z4100 u107 107),Z7360,Z403⟩,⟨Z1485,Z4982,Z1485,Z1485⟩,⟨(R u74 Z2180 74),(R Z5627 u45 45),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3163,Z6730,Z3163,Z3163⟩⟩,⟨⟨(R (R Z641 u9 9) u45 45),Z4314,(R (R (R Z7510 u21 21) u82 82) u85 85),(R (R Z641 u9 9) u45 45)⟩,⟨(R u96 Z1652 96),(R Z5126 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,(R (R Z5810 u45 45) u127 127),Z2401,Z2401⟩,⟨Z3399,(R Z6872 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,(R (R Z7056 u21 21) u85 85),(R u1 Z101 1)⟩,⟨Z1113,Z4582,(R (R (R Z7642 u21 21) u85 85) u89 89),Z1113⟩,⟨Z1923,Z5344,Z1923,Z1923⟩,⟨(R (R Z2759 u50 50) u53 53),Z6255,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z286,Z3877,(R Z7161 u116 116),Z286⟩,⟨(R (R Z1355 u82 82) u89 89),Z4905,(R Z7754 u116 116),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2039 48),Z5511,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2998,(R (R Z6484 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨(R u74 Z501 74),Z4158,(R (R Z7401 u77 77) u82 82),(R u74 Z501 74)⟩,⟨(R u32 Z1534 32),(R Z5007 u45 45),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),Z5665,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3207,Z6776,Z3207,Z3207⟩⟩,⟨⟨Z735,(R Z4366 u127 127),(R Z7531 u82 82),Z735⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z5189 u127 127),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2464 48),(R (R Z5855 u45 45) u107 107),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3454,(R (R Z6920 u21 21) u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z164,Z3704,(R Z7088 u82 82),Z164⟩,⟨(R Z1173 u55 55),(R Z4654 u45 45),(R (R Z7660 u21 21) u85 85),(R Z1173 u55 55)⟩,⟨Z1954,(R Z5381 u127 127),Z1954,Z1954⟩,⟨Z2782,(R (R Z6326 u77 77) u116 116),Z2782,Z2782⟩⟩,⟨⟨Z310,Z3990,(R (R Z7320 u21 21) u85 85),Z310⟩,⟨Z1405,Z4934,(R Z7785 u116 116),Z1405⟩,⟨(R u112 Z2076 112),Z5552,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3052,(R Z6548 u116 116),Z3052,Z3052⟩⟩,⟨⟨Z531,Z4216,(R (R (R Z7427 u21 21) u77 77) u85 85),Z531⟩,⟨(R u32 Z1575 32),(R Z5035 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2292 u107 107),(R Z5700 u45 45),(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3317,(R Z6807 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R Z774 u77 77),Z4436,(R Z7566 u82 82),(R Z774 u77 77)⟩,⟨(R u51 Z1782 51),Z5225,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2482 112),Z5942,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3528,(R Z6957 u82 82),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R Z6983 u89 89),(R u65 Z21 65)⟩,⟨(R u51 Z945 51),(R Z4494 u45 45),Z7590,(R u51 Z945 51)⟩,⟨Z1851,Z5268,Z1851,Z1851⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z6056 u21 21) u85 85),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨(R u1 Z205 1),Z3817,(R Z7119 u89 89),(R u1 Z205 1)⟩,⟨(R u96 Z1229 96),(R Z4730 u127 127),(R (R Z7687 u21 21) u85 85),(R u96 Z1229 96)⟩,⟨Z1978,(R Z5438 u45 45),Z1978,Z1978⟩,⟨(R u113 Z2924 113),Z6432,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z353,Z4062,(R Z7343 u89 89),Z353⟩,⟨(R u96 Z1445 96),Z4966,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2159 u10 10),(R Z5607 u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3137,Z6680,Z3137,Z3137⟩⟩,⟨⟨(R u74 Z593 74),Z4280,(R (R Z7495 u82 82) u116 116),(R u74 Z593 74)⟩,⟨(R u32 Z1638 32),(R Z5083 u45 45),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2364 48),Z5771,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3355,(R Z6830 u89 89),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,Z7006,(R u65 Z62 65)⟩,⟨Z1015,(R Z4550 u127 127),(R Z7620 u116 116),Z1015⟩,⟨Z1899,(R Z5305 u45 45),Z1899,Z1899⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6144,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z266,Z3863,Z7143,Z266⟩,⟨Z1309,(R Z4833 u45 45),(R (R Z7718 u89 89) u116 116),Z1309⟩,⟨(R u119 Z2017 119),(R Z5488 u107 107),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2982,(R (R Z6466 u21 21) u85 85),Z2982,Z2982⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4114,Z7369,(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1516 u77 77) u85 85),Z4989,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2193,Z5636,Z2193,Z2193⟩,⟨Z3180,Z6739,Z3180,Z3180⟩⟩,⟨⟨Z679,Z4330,(R (R Z7514 u82 82) u89 89),Z679⟩,⟨(R u96 Z1656 96),Z5146,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2409 48),(R Z5817 u107 107),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3433,(R Z6886 u77 77),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3671,(R Z7069 u77 77),Z141⟩,⟨(R Z1120 u21 21),(R Z4602 u45 45),(R (R (R Z7646 u21 21) u85 85) u116 116),(R Z1120 u21 21)⟩,⟨Z1930,Z5355,Z1930,Z1930⟩,⟨Z2769,Z6284,Z2769,Z2769⟩⟩,⟨⟨Z290,Z3881,(R (R Z7301 u77 77) u116 116),Z290⟩,⟨Z1372,Z4922,Z7762,Z1372⟩,⟨(R u48 Z2047 48),(R Z5516 u45 45),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3006,(R (R Z6489 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R u74 Z507 74),(R Z4172 u45 45),(R (R Z7409 u77 77) u82 82),(R u74 Z507 74)⟩,⟨(R u96 Z1548 96),(R Z5016 u45 45),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2253 48),Z5670,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3233 u55 55),(R (R (R Z6781 u21 21) u77 77) u85 85),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z739,Z4378,(R Z7539 u82 82),Z739⟩,⟨Z1750,Z5194,Z1750,Z1750⟩,⟨(R u48 Z2469 48),(R Z5864 u45 45),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3460,Z6927,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z179,Z3713,(R Z7096 u89 89),Z179⟩,⟨Z1191,(R (R Z4674 u45 45) u107 107),(R (R Z7665 u21 21) u85 85),Z1191⟩,⟨Z1958,(R Z5392 u45 45),Z1958,Z1958⟩,⟨Z2786,(R Z6344 u77 77),Z2786,Z2786⟩⟩,⟨⟨Z322,Z4008,Z7325,Z322⟩,⟨(R Z1409 u89 89),Z4938,(R Z7805 u116 116),(R Z1409 u89 89)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u45 45) u57 57),Z5570,(R (R (R (R Z2108 u9 9) u33 33) u45 45) u57 57),(R (R (R (R Z2108 u9 9) u33 33) u45 45) u57 57)⟩,⟨Z3077,Z6566,Z3077,Z3077⟩⟩,⟨⟨(R Z538 u9 9),(R Z4234 u45 45),(R (R (R Z7432 u21 21) u77 77) u85 85),(R Z538 u9 9)⟩,⟨(R u32 Z1579 32),(R Z5041 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2332,(R Z5707 u127 127),Z2332,Z2332⟩,⟨Z3321,Z6811,Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4446 u107 107),(R (R Z7570 u21 21) u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5235,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2487 112),(R Z5973 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3534,Z6962,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R Z6987 u89 89),(R u65 Z29 65)⟩,⟨(R (R Z985 u67 67) u115 115),(R Z4510 u127 127),Z7598,(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1865 u116 116),(R Z5272 u45 45),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6090,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R Z7123 u89 89),(R u65 Z227 65)⟩,⟨(R u96 Z1238 96),Z4738,(R (R Z7691 u89 89) u116 116),(R u96 Z1238 96)⟩,⟨Z1992,(R Z5453 u127 127),Z1992,Z1992⟩,⟨(R u113 Z2936 113),(R (R Z6453 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z360,Z4074,(R Z7348 u89 89),Z360⟩,⟨(R u96 Z1452 96),Z4972,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2167,Z5615,Z2167,Z2167⟩,⟨Z3151,Z6713,Z3151,Z3151⟩⟩,⟨⟨(R u74 Z605 74),(R Z4290 u107 107),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u74 Z605 74)⟩,⟨(R u96 Z1644 96),(R Z5097 u45 45),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),(R (R Z5782 u45 45) u127 127),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3380,Z6840,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,Z7013,(R u65 Z68 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4560,Z7632,(R (R Z1037 u82 82) u116 116)⟩,⟨Z1906,Z5318,Z1906,Z1906⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6160,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z270,Z3869,Z7149,Z270⟩,⟨Z1322,Z4861,(R Z7730 u89 89),Z1322⟩,⟨Z2021,(R (R Z5494 u45 45) u107 107),Z2021,Z2021⟩,⟨Z2986,(R (R (R Z6470 u21 21) u85 85) u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u74 Z489 74),Z4130,(R Z7377 u116 116),(R u74 Z489 74)⟩,⟨(R u32 Z1520 32),Z4995,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2204,(R (R Z5642 u107 107) u127 127),Z2204,Z2204⟩,⟨Z3189,(R Z6765 u82 82),Z3189,Z3189⟩⟩,⟨⟨(R Z694 u10 10),Z4338,(R (R Z7520 u82 82) u89 89),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5167 u45 45),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2431 112),(R Z5837 u127 127),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3439,Z6891,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z153,Z3677,(R Z7074 u77 77),Z153⟩,⟨(R (R Z1142 u82 82) u85 85),(R Z4620 u127 127),(R (R Z7651 u21 21) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1936,(R Z5368 u45 45),Z1936,Z1936⟩,⟨Z2773,(R (R Z6296 u77 77) u82 82),Z2773,Z2773⟩⟩,⟨⟨Z295,Z3885,(R Z7310 u82 82),Z295⟩,⟨Z1379,Z4926,Z7773,Z1379⟩,⟨(R u112 Z2061 112),(R Z5537 u45 45),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3018,(R (R Z6512 u89 89) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z511 74),Z4194,(R Z7414 u77 77),(R u74 Z511 74)⟩,⟨(R u96 Z1558 96),Z5022,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2260 48),Z5680,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3264,(R (R (R Z6794 u21 21) u82 82) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z743,(R Z4402 u45 45),(R (R Z7546 u82 82) u116 116),Z743⟩,⟨Z1761,Z5198,Z1761,Z1761⟩,⟨(R u112 Z2474 112),(R (R Z5868 u45 45) u127 127),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3467,(R Z6936 u77 77),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z185,Z3721,Z7105,Z185⟩,⟨(R Z1195 u85 85),(R Z4688 u107 107),(R (R Z7670 u21 21) u85 85),(R Z1195 u85 85)⟩,⟨Z1966,(R Z5410 u45 45),Z1966,Z1966⟩,⟨(R (R u119 (R Z2835 u115 115) 119) u127 127),(R (R (R Z6356 u21 21) u82 82) u85 85),(R (R u119 (R Z2835 u115 115) 119) u127 127),(R (R u119 (R Z2835 u115 115) 119) u127 127)⟩⟩,⟨⟨Z329,Z4016,Z7330,Z329⟩,⟨(R u32 Z1414 32),Z4942,(R Z7818 u116 116),(R u32 Z1414 32)⟩,⟨(R Z2130 u107 107),Z5587,(R Z2130 u107 107),(R Z2130 u107 107)⟩,⟨Z3088,Z6600,Z3088,Z3088⟩⟩,⟨⟨Z550,(R Z4250 u127 127),(R (R Z7447 u77 77) u116 116),Z550⟩,⟨(R u96 Z1599 96),(R (R Z5046 u107 107) u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,(R Z5727 u45 45),Z2342,Z2342⟩,⟨Z3326,Z6817,Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4458,(R (R Z7575 u21 21) u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1819,(R Z5241 u107 107),Z1819,Z1819⟩,⟨(R u113 Z2510 113),(R (R Z5981 u21 21) u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3543,Z6969,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3617,Z6993,(R (R u65 Z34 65) u67 67)⟩,⟨Z990,Z4518,Z7603,Z990⟩,⟨(R Z1869 u116 116),(R Z5292 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u51 Z2635 51),Z6120,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z251,Z3842,Z7130,Z251⟩,⟨(R u96 Z1245 96),(R Z4763 u45 45),(R Z7698 u89 89),(R u96 Z1245 96)⟩,⟨(R u119 Z2006 119),(R Z5463 u127 127),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2962,(R (R Z6458 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z379,Z4086,Z7354,Z379⟩,⟨Z1466,Z4977,Z1466,Z1466⟩,⟨(R u74 Z2172 74),(R Z5620 u45 45),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3155 u127 127),Z6721,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z626,Z4302,(R (R (R Z7505 u21 21) u82 82) u85 85),Z626⟩,⟨(R u96 Z1648 96),(R Z5110 u45 45),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R Z5797 u45 45),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3393,(R Z6857 u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,Z7028,(R u1 Z91 1)⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z4570 u45 45),(R (R (R Z7636 u21 21) u85 85) u89 89),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1918,Z5333,Z1918,Z1918⟩,⟨Z2749,(R (R Z6246 u21 21) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z277,Z3873,Z7156,Z277⟩,⟨(R Z1330 u10 10),(R Z4883 u107 107),Z7746,(R Z1330 u10 10)⟩,⟨Z2030,(R Z5505 u127 127),Z2030,Z2030⟩,⟨Z2994,(R (R Z6476 u21 21) u85 85),Z2994,Z2994⟩⟩,⟨⟨(R u74 Z497 74),Z4148,(R Z7386 u116 116),(R u74 Z497 74)⟩,⟨(R u32 Z1530 32),Z5000,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2210,(R Z5649 u127 127),Z2210,Z2210⟩,⟨Z3193,Z6769,Z3193,Z3193⟩⟩,⟨⟨(R u74 Z715 74),(R Z4350 u45 45),(R Z7524 u82 82),(R u74 Z715 74)⟩,⟨Z1723,(R Z5183 u45 45),Z1723,Z1723⟩,⟨(R u48 Z2460 48),(R Z5845 u45 45),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3447,(R Z6895 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z160,Z3697,(R (R Z7084 u82 82) u89 89),Z160⟩,⟨(R (R Z1146 u82 82) u85 85),Z4638,(R (R Z7655 u21 21) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1948,(R Z5376 u107 107),Z1948,Z1948⟩,⟨Z2778,(R (R Z6306 u77 77) u89 89),Z2778,Z2778⟩⟩,⟨⟨Z299,Z3978,(R (R Z7314 u82 82) u116 116),Z299⟩,⟨Z1395,Z4930,Z7780,Z1395⟩,⟨(R u112 Z2070 112),Z5544,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3047 u115 115) u127 127),(R Z6528 u89 89),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z519,Z4206,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),Z519⟩,⟨Z1570,Z5029,Z1570,Z1570⟩,⟨(R u112 Z2281 112),(R Z5692 u127 127),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6799 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z770,Z4422,(R (R Z7555 u82 82) u116 116),Z770⟩,⟨Z1770,Z5205,Z1770,Z1770⟩,⟨(R u112 Z2478 112),Z5879,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3493,(R Z6949 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3760,(R (R Z7109 u21 21) u85 85),(R Z189 u67 67)⟩,⟨(R u32 Z1209 32),(R Z4702 u45 45),(R (R (R Z7675 u21 21) u85 85) u116 116),(R u32 Z1209 32)⟩,⟨Z1970,Z5418,Z1970,Z1970⟩,⟨(R Z2864 u55 55),(R (R Z6380 u82 82) u116 116),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z336,(R Z4030 u45 45),(R (R Z7334 u21 21) u85 85),Z336⟩,⟨(R u32 Z1424 32),(R Z4946 u107 107),Z7825,(R u32 Z1424 32)⟩,⟨(R Z2135 u107 107),Z5596,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3101,Z6612,Z3101,Z3101⟩⟩,⟨⟨(R (R Z563 u67 67) u107 107),Z4264,(R (R Z7468 u77 77) u116 116),(R (R Z563 u67 67) u107 107)⟩,⟨(R u96 Z1604 96),(R Z5056 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2346 u77 77),(R Z5743 u45 45),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3333,(R (R Z6821 u21 21) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z894,Z4470,(R Z7579 u89 89),Z894⟩,⟨Z1830,Z5251,Z1830,Z1830⟩,⟨(R u113 Z2518 113),Z5998,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3557,(R (R Z6974 u21 21) u85 85),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3564,(R (R Z6980 u21 21) u85 85),(R u1 Z8 1)⟩,⟨Z936,Z4484,(R Z7586 u89 89),Z936⟩,⟨Z1845,(R Z5257 u127 127),Z1845,Z1845⟩,⟨(R u113 Z2554 113),(R Z6046 u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3810,(R (R Z7115 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R u32 Z1219 32),(R Z4718 u127 127),(R (R Z7681 u21 21) u85 85),(R u32 Z1219 32)⟩,⟨Z1975,Z5434,Z1975,Z1975⟩,⟨(R u119 Z2876 119),Z6416,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z348 u67 67),Z4056,(R (R Z7340 u21 21) u85 85),(R Z348 u67 67)⟩,⟨(R u32 Z1432 32),Z4956,(R Z7840 u116 116),(R u32 Z1432 32)⟩,⟨Z2144,(R Z5602 u107 107),Z2144,Z2144⟩,⟨(R (R (R Z3126 u45 45) u53 53) u57 57),(R Z6664 u116 116),(R (R (R Z3126 u45 45) u53 53) u57 57),(R (R (R Z3126 u45 45) u53 53) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z4274,(R (R Z7490 u82 82) u89 89),(R Z588 u10 10)⟩,⟨(R u32 Z1632 32),(R Z5068 u45 45),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2361 48),(R Z5752 u127 127),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3351,(R (R Z6827 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7001,(R u1 Z41 1)⟩,⟨Z1005,(R Z4536 u45 45),Z7613,Z1005⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z5301 u107 107),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2646,Z6134,Z2646,Z2646⟩⟩,⟨⟨Z262,Z3860,(R Z7139 u116 116),Z262⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z4794 u45 45),(R Z7710 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2014,(R Z5476 u45 45),Z2014,Z2014⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6463 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z404,(R Z4102 u45 45),(R Z7364 u116 116),Z404⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4984,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u74 Z2181 74),(R Z5631 u127 127),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3164,(R Z6734 u82 82),Z3164,Z3164⟩⟩,⟨⟨(R (R Z643 u9 9) u45 45),Z4318,(R (R (R Z7511 u21 21) u82 82) u85 85),(R (R Z643 u9 9) u45 45)⟩,⟨(R u96 Z1653 96),(R Z5133 u45 45),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),(R Z5813 u127 127),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3424,(R Z6873 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3666,Z7059,(R u1 Z102 1)⟩,⟨Z1114,Z4584,(R (R Z7643 u21 21) u85 85),Z1114⟩,⟨Z1924,(R Z5347 u45 45),Z1924,Z1924⟩,⟨Z2762,Z6256,Z2762,Z2762⟩⟩,⟨⟨Z287,Z3878,(R Z7162 u116 116),Z287⟩,⟨Z1360,Z4911,(R Z7756 u116 116),Z1360⟩,⟨(R u48 Z2041 48),Z5512,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2999,(R (R Z6485 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z504 74),Z4162,(R (R Z7404 u77 77) u82 82),(R u74 Z504 74)⟩,⟨(R u32 Z1535 32),(R Z5011 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2247 48),(R Z5666 u107 107),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3208,Z6777,Z3208,Z3208⟩⟩,⟨⟨Z736,(R Z4368 u127 127),(R Z7532 u82 82),Z736⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z5191 u127 127),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R (R Z5859 u107 107) u127 127),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3455,(R Z6921 u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z165,Z3706,(R (R Z7089 u82 82) u116 116),Z165⟩,⟨(R (R Z1174 u21 21) u55 55),(R Z4656 u45 45),(R (R (R Z7661 u21 21) u85 85) u116 116),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1955,Z5382,Z1955,Z1955⟩,⟨Z2783,(R (R Z6328 u77 77) u116 116),Z2783,Z2783⟩⟩,⟨⟨Z318,Z3998,Z7322,Z318⟩,⟨Z1406,Z4935,Z7794,Z1406⟩,⟨Z2083,Z5557,Z2083,Z2083⟩,⟨Z3054,Z6552,Z3054,Z3054⟩⟩,⟨⟨Z532,Z4218,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z532⟩,⟨(R u32 Z1576 32),(R Z5036 u107 107),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2326,(R (R Z5701 u45 45) u127 127),Z2326,Z2326⟩,⟨Z3318,Z6808,Z3318,Z3318⟩⟩,⟨⟨Z775,Z4438,(R (R (R Z7567 u21 21) u85 85) u89 89),Z775⟩,⟨Z1783,Z5228,Z1783,Z1783⟩,⟨(R u112 Z2483 112),Z5956,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3530,(R (R Z6959 u21 21) u85 85),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R Z6984 u89 89),(R u65 Z22 65)⟩,⟨(R u51 Z954 51),(R Z4496 u45 45),(R Z7591 u116 116),(R u51 Z954 51)⟩,⟨Z1853,Z5269,Z1853,Z1853⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z6078 u116 116),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨(R u1 Z207 1),Z3823,(R Z7120 u89 89),(R u1 Z207 1)⟩,⟨(R u96 Z1232 96),(R Z4732 u127 127),(R Z7688 u89 89),(R u96 Z1232 96)⟩,⟨Z1981,Z5441,Z1981,Z1981⟩,⟨(R u113 Z2927 113),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z354,Z4066,(R Z7345 u89 89),Z354⟩,⟨(R u96 Z1446 96),Z4969,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2162 u10 10),Z5610,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3138,Z6684,Z3138,Z3138⟩⟩,⟨⟨(R u74 Z595 74),Z4282,(R Z7498 u82 82),(R u74 Z595 74)⟩,⟨(R u32 Z1639 32),(R Z5087 u127 127),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),(R Z5773 u127 127),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3372,(R (R Z6833 u89 89) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3641,Z7009,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1021,Z4554,(R Z7621 u116 116),Z1021⟩,⟨Z1900,(R (R Z5306 u45 45) u127 127),Z1900,Z1900⟩,⟨(R u113 Z2712 113),(R Z6148 u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z267,Z3864,Z7145,Z267⟩,⟨Z1311,(R Z4837 u127 127),(R (R Z7720 u89 89) u116 116),Z1311⟩,⟨Z2018,(R Z5489 u45 45),Z2018,Z2018⟩,⟨Z2983,(R (R Z6467 u21 21) u85 85),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z447 65),(R Z4118 u127 127),(R Z7371 u116 116),(R u65 Z447 65)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z4990 u127 127),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2200,(R Z5637 u127 127),Z2200,Z2200⟩,⟨Z3181,Z6741,Z3181,Z3181⟩⟩,⟨⟨Z680,Z4332,(R (R Z7515 u82 82) u89 89),Z680⟩,⟨(R u96 Z1657 96),(R Z5152 u45 45),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2410 48),(R Z5822 u127 127),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3434,(R Z6887 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z146,Z3672,(R (R (R Z7070 u21 21) u77 77) u85 85),Z146⟩,⟨Z1121,(R Z4604 u45 45),(R (R Z7647 u21 21) u85 85),Z1121⟩,⟨Z1931,(R Z5358 u45 45),Z1931,Z1931⟩,⟨Z2770,Z6287,Z2770,Z2770⟩⟩,⟨⟨Z292,Z3882,(R Z7307 u82 82),Z292⟩,⟨Z1374,Z4923,Z7766,Z1374⟩,⟨(R u48 Z2048 48),Z5519,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3009,(R (R Z6490 u21 21) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z508 74),Z4182,(R (R Z7410 u77 77) u82 82),(R u74 Z508 74)⟩,⟨(R u96 Z1549 96),Z5018,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2254 48),(R Z5671 u127 127),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3234,(R (R Z6782 u77 77) u89 89),Z3234,Z3234⟩⟩,⟨⟨Z740,Z4382,(R (R Z7540 u82 82) u116 116),Z740⟩,⟨Z1753,Z5195,Z1753,Z1753⟩,⟨(R u48 Z2471 48),(R (R Z5865 u45 45) u127 127),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3462,(R (R Z6932 u77 77) u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z180,Z3715,Z7097,Z180⟩,⟨(R u119 Z1192 119),(R Z4678 u107 107),(R (R Z7666 u21 21) u85 85),(R u119 Z1192 119)⟩,⟨Z1959,Z5394,Z1959,Z1959⟩,⟨(R u119 Z2816 119),(R Z6349 u82 82),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z325,Z4010,(R Z7326 u116 116),Z325⟩,⟨(R Z1410 u89 89),Z4939,(R Z7806 u116 116),(R Z1410 u89 89)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u45 45) u57 57),(R Z5575 u107 107),(R (R (R (R Z2109 u9 9) u33 33) u45 45) u57 57),(R (R (R (R Z2109 u9 9) u33 33) u45 45) u57 57)⟩,⟨Z3078,Z6570,Z3078,Z3078⟩⟩,⟨⟨Z539,(R Z4236 u45 45),(R (R (R Z7433 u21 21) u77 77) u85 85),Z539⟩,⟨(R u32 Z1580 32),(R (R Z5042 u45 45) u107 107),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,(R Z5711 u107 107),Z2333,Z2333⟩,⟨Z3323,(R Z6812 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z4450 u45 45),(R (R Z7571 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1815 u67 67) u107 107) u115 115),Z5237,(R (R (R Z1815 u67 67) u107 107) u115 115),(R (R (R Z1815 u67 67) u107 107) u115 115)⟩,⟨(R u113 Z2507 113),(R Z5974 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3536,Z6964,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3614,(R Z6989 u89 89),(R u65 Z30 65)⟩,⟨(R (R Z986 u67 67) u115 115),(R Z4512 u127 127),(R Z7599 u116 116),(R (R Z986 u67 67) u115 115)⟩,⟨Z1866,Z5274,Z1866,Z1866⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6092,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R Z7125 u89 89),(R u65 Z233 65)⟩,⟨(R u96 Z1241 96),Z4744,(R Z7692 u89 89),(R u96 Z1241 96)⟩,⟨(R Z1998 u55 55),Z5455,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2946,(R (R Z6454 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z375,Z4078,(R Z7350 u89 89),Z375⟩,⟨(R u96 Z1456 96),(R Z4973 u107 107),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2169 74),(R Z5616 u127 127),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3152 u127 127),(R Z6717 u82 82),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R u74 Z606 74),(R Z4294 u45 45),(R (R (R Z7502 u21 21) u82 82) u85 85),(R u74 Z606 74)⟩,⟨(R u96 Z1645 96),Z5100,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),(R Z5785 u127 127),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3384,Z6841,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3653,Z7017,(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4564,(R (R (R Z7633 u21 21) u85 85) u89 89),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1907,(R Z5322 u45 45),Z1907,Z1907⟩,⟨(R u113 Z2724 113),Z6164,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z272,Z3870,Z7150,Z272⟩,⟨Z1325,(R Z4871 u45 45),(R Z7735 u116 116),Z1325⟩,⟨(R u119 Z2022 119),(R Z5497 u107 107),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2988,(R (R (R Z6471 u21 21) u85 85) u116 116),Z2988,Z2988⟩⟩,⟨⟨(R u74 Z491 74),Z4134,Z7381,(R u74 Z491 74)⟩,⟨(R u32 Z1521 32),(R Z4996 u107 107),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2205,(R Z5644 u45 45),Z2205,Z2205⟩,⟨Z3190,Z6766,Z3190,Z3190⟩⟩,⟨⟨Z695,Z4342,(R (R Z7521 u82 82) u89 89),Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5172 u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2436 112),(R (R Z5838 u45 45) u107 107),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3443,Z6892,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z154,Z3679,(R Z7079 u77 77),Z154⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z4626 u107 107),(R (R Z7652 u21 21) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1937,Z5373,Z1937,Z1937⟩,⟨Z2774,(R (R (R Z6301 u21 21) u77 77) u85 85),Z2774,Z2774⟩⟩,⟨⟨Z296,Z3886,(R Z7311 u82 82),Z296⟩,⟨Z1380,Z4927,Z7774,Z1380⟩,⟨(R u112 Z2064 112),Z5540,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u51 Z3019 51),(R Z6516 u89 89),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z512,Z4198,(R (R Z7417 u77 77) u116 116),Z512⟩,⟨(R u96 Z1559 96),(R Z5024 u45 45),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2261 48),Z5685,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6795 u82 82) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z748,(R Z4404 u45 45),(R Z7550 u82 82),Z748⟩,⟨Z1762,Z5199,Z1762,Z1762⟩,⟨(R u112 Z2475 112),(R Z5870 u127 127),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3488,(R Z6939 u77 77),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z186,Z3756,Z7106,Z186⟩,⟨Z1201,(R (R Z4690 u107 107) u127 127),(R (R Z7671 u21 21) u85 85),Z1201⟩,⟨Z1967,(R (R Z5411 u45 45) u127 127),Z1967,Z1967⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z6357 u82 82) u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z330,Z4018,Z7331,Z330⟩,⟨(R u32 Z1418 32),Z4943,(R Z7820 u116 116),(R u32 Z1418 32)⟩,⟨(R Z2131 u107 107),Z5588,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3094,Z6602,Z3094,Z3094⟩⟩,⟨⟨(R Z559 u67 67),Z4254,(R Z7448 u77 77),(R Z559 u67 67)⟩,⟨(R u96 Z1600 96),(R Z5049 u45 45),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u77 77),(R Z5732 u107 107),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3327,(R (R (R Z6818 u21 21) u85 85) u89 89),Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4462,(R (R Z7576 u21 21) u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,(R Z5242 u45 45),Z1821,Z1821⟩,⟨(R u113 Z2515 113),(R (R Z5982 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3551,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3618,Z6996,Z35⟩,⟨Z991,Z4522,Z7605,Z991⟩,⟨(R Z1870 u116 116),(R Z5293 u45 45),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u51 Z2636 51),(R (R Z6121 u21 21) u85 85),(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z255,Z3847,(R Z7131 u116 116),Z255⟩,⟨(R u96 Z1247 96),(R Z4767 u127 127),(R (R Z7699 u89 89) u116 116),(R u96 Z1247 96)⟩,⟨Z2007,Z5466,Z2007,Z2007⟩,⟨Z2965,(R (R Z6459 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z380,Z4090,Z7355,Z380⟩,⟨Z1472,Z4979,Z1472,Z1472⟩,⟨Z2176,Z5623,Z2176,Z2176⟩,⟨Z3156,Z6724,Z3156,Z3156⟩⟩,⟨⟨Z632,Z4306,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z632⟩,⟨(R u96 Z1649 96),Z5113,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),(R Z5801 u127 127),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3394,(R Z6863 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3660,Z7030,(R u1 Z92 1)⟩,⟨Z1095,Z4574,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),Z1095⟩,⟨Z1919,(R Z5335 u45 45),Z1919,Z1919⟩,⟨Z2750,(R (R Z6247 u21 21) u85 85),Z2750,Z2750⟩⟩,⟨⟨Z281,Z3874,Z7157,Z281⟩,⟨(R Z1333 u10 10),(R Z4900 u127 127),Z7747,(R Z1333 u10 10)⟩,⟨(R u48 Z2032 48),(R Z5507 u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2995,(R (R Z6481 u21 21) u85 85),Z2995,Z2995⟩⟩,⟨⟨(R u74 Z498 74),Z4150,Z7390,(R u74 Z498 74)⟩,⟨(R u32 Z1531 32),(R Z5001 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2212,(R Z5652 u127 127),Z2212,Z2212⟩,⟨Z3201,Z6770,Z3201,Z3201⟩⟩,⟨⟨(R u74 Z716 74),(R Z4352 u45 45),(R (R Z7525 u82 82) u116 116),(R u74 Z716 74)⟩,⟨Z1725,(R Z5184 u45 45),Z1725,Z1725⟩,⟨(R u48 Z2461 48),(R (R Z5846 u45 45) u127 127),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3449,Z6896,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z161,Z3699,(R Z7085 u82 82),Z161⟩,⟨(R Z1147 u82 82),Z4642,(R (R Z7657 u21 21) u85 85),(R Z1147 u82 82)⟩,⟨Z1950,(R Z5377 u45 45),Z1950,Z1950⟩,⟨Z2779,(R Z6314 u77 77),Z2779,Z2779⟩⟩,⟨⟨Z300,Z3982,(R Z7317 u82 82),Z300⟩,⟨Z1396,(R Z4931 u107 107),Z7781,Z1396⟩,⟨(R u112 Z2071 112),(R Z5545 u107 107),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3049 u107 107) u115 115),Z6533,(R (R Z3049 u107 107) u115 115),(R (R Z3049 u107 107) u115 115)⟩⟩,⟨⟨Z522,Z4210,(R (R (R Z7424 u21 21) u77 77) u85 85),Z522⟩,⟨Z1572,(R Z5030 u107 107),Z1572,Z1572⟩,⟨(R u112 Z2285 112),(R (R Z5693 u45 45) u107 107),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6800 u82 82) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z771 u77 77),Z4430,(R (R Z7556 u82 82) u116 116),(R Z771 u77 77)⟩,⟨(R u51 Z1771 51),Z5212,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2479 112),(R Z5895 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3495,(R Z6950 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3761,(R (R Z7110 u21 21) u85 85),(R Z190 u67 67)⟩,⟨(R u32 Z1212 32),(R Z4704 u45 45),(R (R (R Z7676 u21 21) u85 85) u116 116),(R u32 Z1212 32)⟩,⟨Z1971,Z5422,Z1971,Z1971⟩,⟨(R Z2865 u55 55),(R Z6393 u82 82),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z341,Z4044,(R (R Z7335 u21 21) u85 85),Z341⟩,⟨(R u32 Z1425 32),(R Z4947 u45 45),Z7830,(R u32 Z1425 32)⟩,⟨Z2136,(R Z5597 u127 127),Z2136,Z2136⟩,⟨(R Z3103 u116 116),Z6620,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R Z564 u67 67) u107 107),Z4266,(R (R Z7474 u77 77) u116 116),(R (R Z564 u67 67) u107 107)⟩,⟨(R u96 Z1606 96),Z5057,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2347 u77 77),(R Z5744 u45 45),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3335,(R (R Z6822 u21 21) u85 85),Z3335,Z3335⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4474,(R Z7581 u89 89),(R (R Z905 u17 17) u50 50)⟩,⟨Z1834,(R Z5252 u107 107),Z1834,Z1834⟩,⟨(R u113 Z2519 113),(R Z6005 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3559,(R (R Z6975 u21 21) u85 85),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3566,(R (R Z6981 u21 21) u85 85),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z941,Z4486,Z7588,Z941⟩,⟨Z1846,Z5258,Z1846,Z1846⟩,⟨(R u113 Z2556 113),(R (R Z6053 u21 21) u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3813,(R (R Z7116 u21 21) u85 85),(R u1 Z199 1)⟩,⟨(R u32 Z1221 32),(R Z4720 u127 127),(R (R Z7685 u21 21) u85 85),(R u32 Z1221 32)⟩,⟨Z1976,Z5436,Z1976,Z1976⟩,⟨(R Z2892 u116 116),Z6418,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z349 u67 67),Z4058,(R (R Z7341 u21 21) u85 85),(R Z349 u67 67)⟩,⟨(R u96 Z1440 96),Z4957,(R Z7842 u116 116),(R u96 Z1440 96)⟩,⟨Z2157,(R Z5603 u45 45),Z2157,Z2157⟩,⟨(R (R (R Z3130 u45 45) u53 53) u57 57),(R Z6668 u116 116),(R (R (R Z3130 u45 45) u53 53) u57 57),(R (R (R Z3130 u45 45) u53 53) u57 57)⟩⟩,⟨⟨Z590,Z4276,(R Z7491 u82 82),Z590⟩,⟨(R u32 Z1633 32),Z5074,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2362 48),(R Z5760 u127 127),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,(R (R Z6828 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7002,(R u1 Z42 1)⟩,⟨Z1013,Z4542,Z7616,Z1013⟩,⟨(R (R (R Z1896 u33 33) u45 45) u53 53),(R Z5303 u45 45),(R (R (R Z1896 u33 33) u45 45) u53 53),(R (R (R Z1896 u33 33) u45 45) u53 53)⟩,⟨Z2647,Z6138,Z2647,Z2647⟩⟩,⟨⟨Z263,Z3861,Z7140,Z263⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z4812 u127 127),(R (R Z7712 u89 89) u116 116),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2015 119),(R Z5480 u127 127),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2973,(R (R Z6464 u21 21) u85 85),Z2973,Z2973⟩⟩,⟨⟨Z405,Z4106,Z7367,Z405⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z4985 u107 107),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u74 Z2182 74),(R Z5632 u107 107),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3166,(R (R Z6736 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨(R (R Z644 u9 9) u45 45),Z4322,(R (R Z7512 u82 82) u89 89),(R (R Z644 u9 9) u45 45)⟩,⟨(R u96 Z1654 96),(R Z5137 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),(R Z5815 u127 127),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3427,Z6883,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3668,(R Z7062 u116 116),(R u1 Z103 1)⟩,⟨(R Z1116 u21 21),(R Z4586 u127 127),(R (R Z7644 u21 21) u85 85),(R Z1116 u21 21)⟩,⟨Z1925,Z5352,Z1925,Z1925⟩,⟨Z2763,(R Z6272 u116 116),Z2763,Z2763⟩⟩,⟨⟨Z288,Z3879,(R (R Z7293 u77 77) u82 82),Z288⟩,⟨Z1363,(R Z4916 u45 45),(R Z7757 u116 116),Z1363⟩,⟨(R u48 Z2044 48),Z5514,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z3004 51),(R (R Z6486 u21 21) u85 85),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u74 Z505 74),(R Z4166 u107 107),(R (R (R Z7405 u77 77) u82 82) u116 116),(R u74 Z505 74)⟩,⟨(R u96 Z1546 96),Z5014,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2248 48),(R Z5667 u45 45),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3210,Z6778,Z3210,Z3210⟩⟩,⟨⟨Z737,Z4370,(R (R Z7533 u82 82) u116 116),Z737⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z5192 u127 127),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R (R Z5862 u107 107) u127 127),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3456,Z6922,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z166,Z3708,(R Z7093 u82 82),Z166⟩,⟨Z1180,Z4666,(R (R Z7662 u21 21) u85 85),Z1180⟩,⟨Z1956,(R Z5385 u45 45),Z1956,Z1956⟩,⟨Z2784,(R Z6332 u77 77),Z2784,Z2784⟩⟩,⟨⟨Z320,Z4002,Z7323,Z320⟩,⟨(R Z1407 u89 89),(R Z4936 u127 127),(R Z7797 u116 116),(R Z1407 u89 89)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u45 45),(R Z5566 u107 107),(R (R (R Z2105 u9 9) u33 33) u45 45),(R (R (R Z2105 u9 9) u33 33) u45 45)⟩,⟨Z3068,Z6560,Z3068,Z3068⟩⟩,⟨⟨(R Z533 u9 9),Z4222,(R (R (R Z7429 u21 21) u77 77) u85 85),(R Z533 u9 9)⟩,⟨(R u32 Z1577 32),(R Z5037 u45 45),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2327,(R Z5704 u127 127),Z2327,Z2327⟩,⟨Z3319,Z6809,Z3319,Z3319⟩⟩,⟨⟨Z777,Z4442,(R (R Z7568 u21 21) u85 85),Z777⟩,⟨(R Z1787 u33 33),(R Z5230 u45 45),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2484 112),Z5958,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3531,(R Z6960 u89 89),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R Z6985 u89 89),(R u65 Z23 65)⟩,⟨(R u51 Z956 51),Z4498,Z7595,(R u51 Z956 51)⟩,⟨Z1857,Z5270,Z1857,Z1857⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6080 u116 116),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨(R u1 Z212 1),Z3827,(R Z7121 u89 89),(R u1 Z212 1)⟩,⟨(R u96 Z1235 96),Z4733,(R Z7689 u89 89),(R u96 Z1235 96)⟩,⟨Z1988,(R Z5442 u127 127),Z1988,Z1988⟩,⟨(R u113 Z2930 113),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z357,Z4068,(R Z7346 u89 89),Z357⟩,⟨(R u96 Z1450 96),Z4970,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2164,(R Z5611 u107 107),Z2164,Z2164⟩,⟨Z3141,Z6701,Z3141,Z3141⟩⟩,⟨⟨Z600,Z4286,(R Z7499 u82 82),Z600⟩,⟨(R u32 Z1642 32),Z5091,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),(R Z5776 u107 107),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,(R Z6837 u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R Z7010 u116 116),(R u65 Z65 65)⟩,⟨Z1023,Z4556,(R Z7622 u116 116),Z1023⟩,⟨Z1901,(R Z5309 u127 127),Z1901,Z1901⟩,⟨(R u113 Z2713 113),Z6150,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z268,Z3866,(R Z7146 u116 116),Z268⟩,⟨Z1312,(R Z4848 u127 127),(R (R Z7721 u89 89) u116 116),Z1312⟩,⟨(R u119 Z2019 119),Z5492,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2984,(R (R Z6468 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z486 74),Z4122,Z7374,(R u74 Z486 74)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4992,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2202,(R (R Z5638 u45 45) u107 107),Z2202,Z2202⟩,⟨Z3182,(R Z6742 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R Z692 u10 10),Z4334,(R (R (R Z7516 u82 82) u89 89) u116 116),(R Z692 u10 10)⟩,⟨(R u96 Z1658 96),(R Z5160 u45 45),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),(R Z5826 u107 107),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3436,(R (R Z6889 u21 21) u85 85),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z151,Z3674,(R (R Z7071 u77 77) u89 89),Z151⟩,⟨Z1137,Z4614,(R (R Z7649 u21 21) u85 85),Z1137⟩,⟨Z1932,(R Z5362 u127 127),Z1932,Z1932⟩,⟨Z2771,Z6288,Z2771,Z2771⟩⟩,⟨⟨Z293,Z3883,(R (R (R Z7308 u21 21) u82 82) u85 85),Z293⟩,⟨Z1375,Z4924,Z7769,Z1375⟩,⟨(R u48 Z2050 48),(R Z5520 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z3016 51),(R (R Z6491 u21 21) u85 85),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4186 u127 127),(R (R (R Z7411 u21 21) u77 77) u85 85),(R u74 Z509 74)⟩,⟨(R u96 Z1556 96),Z5019,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2255 48),Z5678,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3235 u55 55),(R (R Z6787 u77 77) u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z741,Z4384,(R Z7544 u82 82),Z741⟩,⟨Z1759,Z5196,Z1759,Z1759⟩,⟨(R u112 Z2472 112),(R Z5866 u45 45),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3463,(R (R (R Z6934 u21 21) u77 77) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z183,Z3716,Z7099,Z183⟩,⟨(R u119 Z1193 119),(R Z4682 u107 107),(R (R (R Z7667 u21 21) u85 85) u116 116),(R u119 Z1193 119)⟩,⟨Z1960,(R Z5398 u45 45),Z1960,Z1960⟩,⟨(R u119 Z2823 119),(R (R (R Z6353 u21 21) u82 82) u85 85),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z326,Z4012,Z7327,Z326⟩,⟨(R Z1412 u89 89),Z4940,Z7815,(R Z1412 u89 89)⟩,⟨Z2116,(R Z5579 u45 45),Z2116,Z2116⟩,⟨Z3081,(R Z6580 u116 116),Z3081,Z3081⟩⟩,⟨⟨Z541,Z4238,(R (R Z7435 u77 77) u89 89),Z541⟩,⟨(R u32 Z1581 32),(R Z5044 u107 107),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,(R Z5712 u45 45),Z2335,Z2335⟩,⟨Z3324,Z6815,Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4452 u45 45),(R (R (R Z7572 u21 21) u85 85) u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1817 u67 67) u107 107) u115 115),Z5238,(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R Z1817 u67 67) u107 107) u115 115)⟩,⟨(R u113 Z2508 113),Z5977,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3540,(R Z6965 u116 116),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R Z6990 u89 89),(R u65 Z31 65)⟩,⟨(R (R Z988 u67 67) u115 115),Z4514,Z7600,(R (R Z988 u67 67) u115 115)⟩,⟨(R Z1867 u116 116),Z5275,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u51 Z2633 51),(R Z6114 u82 82),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3831,(R Z7126 u89 89),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1242 96),(R Z4746 u45 45),(R Z7695 u89 89),(R u96 Z1242 96)⟩,⟨(R Z2002 u55 55),(R Z5459 u45 45),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2958,(R (R Z6456 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z377,Z4080,(R Z7351 u89 89),Z377⟩,⟨(R u96 Z1457 96),(R Z4974 u45 45),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2170,Z5618,Z2170,Z2170⟩,⟨(R Z3153 u127 127),(R (R Z6719 u21 21) u85 85),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z616,(R Z4296 u45 45),(R (R (R Z7503 u21 21) u82 82) u85 85),Z616⟩,⟨(R u96 Z1646 96),(R Z5101 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),(R Z5788 u127 127),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3385,(R Z6842 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,Z7020,(R u1 Z89 1)⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z4566 u107 107),(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1911,Z5327,Z1911,Z1911⟩,⟨Z2734,(R Z6240 u82 82),Z2734,Z2734⟩⟩,⟨⟨Z275,Z3871,Z7151,Z275⟩,⟨(R Z1328 u10 10),(R Z4875 u127 127),(R Z7742 u116 116),(R Z1328 u10 10)⟩,⟨(R u119 Z2023 119),(R Z5501 u45 45),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2991,(R (R (R Z6472 u21 21) u85 85) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u74 Z492 74),Z4142,(R Z7383 u116 116),(R u74 Z492 74)⟩,⟨(R u32 Z1522 32),(R Z4997 u45 45),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2208,(R Z5645 u45 45),Z2208,Z2208⟩,⟨Z3191,(R (R Z6767 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨(R Z697 u10 10),Z4344,(R Z7522 u82 82),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5173 u45 45),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2456 48),(R Z5841 u107 107),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3445,Z6893,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z158,Z3680,(R Z7082 u82 82),Z158⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z4630 u45 45),(R (R Z7653 u21 21) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1943,Z5374,Z1943,Z1943⟩,⟨Z2775,(R (R (R Z6302 u21 21) u77 77) u85 85),Z2775,Z2775⟩⟩,⟨⟨Z297,Z3974,(R Z7312 u82 82),Z297⟩,⟨Z1385,Z4928,(R Z7776 u116 116),Z1385⟩,⟨(R u112 Z2065 112),Z5542,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3029,(R Z6523 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z517,Z4202,(R Z7420 u77 77),Z517⟩,⟨(R u96 Z1560 96),Z5027,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),(R Z5686 u127 127),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6796 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z749,Z4414,(R Z7551 u82 82),Z749⟩,⟨Z1763,Z5201,Z1763,Z1763⟩,⟨(R u112 Z2476 112),(R Z5871 u127 127),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3489,(R (R Z6940 u77 77) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z187,Z3758,(R (R (R Z7107 u21 21) u85 85) u89 89),Z187⟩,⟨(R u32 Z1203 32),(R Z4694 u45 45),(R (R Z7672 u21 21) u85 85),(R u32 Z1203 32)⟩,⟨Z1968,(R Z5414 u127 127),Z1968,Z1968⟩,⟨(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R Z6359 u82 82) u89 89),(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R u119 (R Z2839 u115 115) 119) u127 127)⟩⟩,⟨⟨Z334,(R Z4026 u107 107),(R (R (R Z7332 u21 21) u85 85) u89 89),Z334⟩,⟨(R u32 Z1419 32),Z4944,(R Z7821 u116 116),(R u32 Z1419 32)⟩,⟨(R Z2133 u107 107),Z5590,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R Z3099 u116 116),(R Z6606 u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R (R Z560 u67 67) u107 107),Z4258,(R Z7458 u77 77),(R (R Z560 u67 67) u107 107)⟩,⟨(R u96 Z1601 96),(R (R Z5050 u45 45) u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u77 77),(R Z5733 u45 45),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3328,(R (R Z6819 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4466 u127 127),(R (R Z7577 u21 21) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,(R Z5246 u127 127),Z1822,Z1822⟩,⟨(R u113 Z2516 113),Z5992,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3553,(R (R Z6972 u21 21) u85 85),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3619,Z6998,(R u1 Z36 1)⟩,⟨Z992,Z4526,Z7609,Z992⟩,⟨Z1871,Z5296,Z1871,Z1871⟩,⟨(R u51 Z2637 51),(R (R Z6122 u21 21) u85 85),(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z256,Z3848,Z7134,Z256⟩,⟨Z1255,Z4769,(R Z7703 u89 89),Z1255⟩,⟨(R u119 Z2009 119),(R Z5468 u45 45),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6460 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z385,Z4094,(R Z7356 u116 116),Z385⟩,⟨Z1476,Z4980,Z1476,Z1476⟩,⟨(R u74 Z2177 74),(R Z5624 u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3157 u127 127),Z6726,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R Z639 u9 9),(R Z4310 u127 127),(R (R (R Z7507 u21 21) u82 82) u85 85),(R Z639 u9 9)⟩,⟨(R u96 Z1650 96),Z5117,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),(R Z5805 u107 107),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,Z6867,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3661,Z7034,(R u1 Z99 1)⟩,⟨Z1107,Z4576,(R (R (R Z7638 u21 21) u85 85) u89 89),Z1107⟩,⟨Z1920,Z5337,Z1920,Z1920⟩,⟨Z2754,(R (R Z6248 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨Z282,Z3875,(R Z7158 u116 116),Z282⟩,⟨(R u74 Z1349 74),(R Z4903 u127 127),(R Z7748 u116 116),(R u74 Z1349 74)⟩,⟨(R u48 Z2035 48),(R Z5508 u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2996,(R (R Z6482 u21 21) u85 85),Z2996,Z2996⟩⟩,⟨⟨(R u74 Z499 74),Z4152,(R (R Z7398 u77 77) u82 82),(R u74 Z499 74)⟩,⟨(R u32 Z1532 32),Z5002,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2214,Z5653,Z2214,Z2214⟩,⟨Z3202,Z6772,Z3202,Z3202⟩⟩,⟨⟨(R Z721 u77 77),Z4354,(R Z7529 u82 82),(R Z721 u77 77)⟩,⟨Z1727,(R Z5185 u45 45),Z1727,Z1727⟩,⟨(R u48 Z2462 48),(R Z5849 u127 127),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3451,Z6898,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z162,Z3701,(R Z7086 u82 82),Z162⟩,⟨Z1148,(R Z4646 u127 127),(R (R Z7658 u21 21) u85 85),Z1148⟩,⟨Z1951,Z5379,Z1951,Z1951⟩,⟨Z2780,(R Z6322 u77 77),Z2780,Z2780⟩⟩,⟨⟨Z308,Z3984,(R Z7318 u82 82),Z308⟩,⟨Z1403,(R Z4932 u45 45),(R Z7782 u116 116),Z1403⟩,⟨(R u112 Z2073 112),(R Z5546 u45 45),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R (R Z3050 u107 107) u115 115) u127 127),Z6535,(R (R (R Z3050 u107 107) u115 115) u127 127),(R (R (R Z3050 u107 107) u115 115) u127 127)⟩⟩,⟨⟨Z529,Z4212,(R (R (R Z7425 u21 21) u77 77) u85 85),Z529⟩,⟨(R u32 Z1573 32),(R Z5031 u45 45),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),(R Z5696 u107 107),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6804 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z772 u77 77),Z4432,(R Z7559 u82 82),(R Z772 u77 77)⟩,⟨(R u51 Z1773 51),Z5213,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2480 112),(R Z5930 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3496,(R Z6951 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3762,(R (R Z7111 u21 21) u85 85),(R Z191 u67 67)⟩,⟨(R u32 Z1215 32),(R (R Z4706 u45 45) u127 127),(R (R (R Z7677 u21 21) u85 85) u116 116),(R u32 Z1215 32)⟩,⟨Z1972,Z5429,Z1972,Z1972⟩,⟨Z2866,(R (R Z6401 u21 21) u85 85),Z2866,Z2866⟩⟩,⟨⟨Z342,(R Z4048 u127 127),(R (R Z7336 u21 21) u85 85),Z342⟩,⟨(R u32 Z1426 32),Z4949,Z7832,(R u32 Z1426 32)⟩,⟨Z2138,Z5598,Z2138,Z2138⟩,⟨(R Z3104 u116 116),(R Z6632 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z565,Z4268,(R (R Z7476 u77 77) u116 116),Z565⟩,⟨(R u32 Z1627 32),Z5058,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2348,(R Z5745 u45 45),Z2348,Z2348⟩,⟨Z3337,(R (R (R Z6823 u21 21) u85 85) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4476,(R (R Z7582 u89 89) u116 116),(R (R Z906 u17 17) u50 50)⟩,⟨Z1840,(R Z5253 u45 45),Z1840,Z1840⟩,⟨(R u113 Z2520 113),(R Z6008 u116 116),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3560,(R (R (R Z6976 u21 21) u85 85) u116 116),Z3560,Z3560⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34921 ok34921)
