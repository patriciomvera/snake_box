import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s25637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963870386754863158) (lf 57349) (lf 57349)) (node (lf 1107989974287310998) (lf 88519813251080) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120901717) (lf 108861181181978) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 9224317903835385970762) (lf 1056889) (lf 1056889))) (node (node (lf 112711552868493) (lf 1144050655733727352) (lf 112711552868493) (lf 112711552868493)) (node (lf 499769) (lf 141298250432548) (lf 499769) (lf 499769)) (node (lf 14967070879) (lf 891795194289471510) (lf 14967070879) (lf 14967070879)) (lf 3309875)) (node (node (lf 963870386419859607) (lf 9150422815860589019164) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 120410282221707) (lf 630578717978099720) (lf 120410282221707) (lf 120410282221707)) (node (lf 139654084813006) (lf 130855977238554) (lf 139654084813006) (lf 139654084813006)) (lf 3375481)) (node (node (lf 450601) (lf 8043618184630142189620) (lf 450601) (lf 450601)) (node (lf 16174948557) (lf 1108016359344619528) (lf 16174948557) (lf 16174948557)) (node (lf 16712130777) (lf 1126008766681628722) (lf 16712130777) (lf 16712130777)) (lf 878304192388087836))) (node (node (node (lf 73735) (lf 1116994973108994106) (lf 73735) (lf 73735)) (node (lf 16711622839) (lf 1157540562351046668) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 115458251046962) (lf 51133398278219) (lf 51133398278219)) (lf 3482023)) (node (node (lf 1224996691971768328) (lf 9371864802941729341456) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 2105521) (lf 108862456250418) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 7748524306153106620438) (lf 1827025) (lf 1827025)) (lf 3227975)) (node (node (lf 50031738724379) (lf 8043537107742221467678) (lf 50031738724379) (lf 50031738724379)) (node (lf 114912724082829) (lf 1125977981296001032) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 130852889968676) (lf 2007157) (lf 2007157)) (lf 3473789)) (node (node (lf 4094009381) (lf 9372080996614564446262) (lf 4094009381) (lf 4094009381)) (node (lf 1744981) (lf 738667309266403340) (lf 1744981) (lf 1744981)) (node (lf 140204713140443) (lf 1126034055449444402) (lf 140204713140443) (lf 140204713140443)) (lf 900809546275553310))) (node (node (node (lf 110512261177481) (lf 1117004868713644108) (lf 110512261177481) (lf 110512261177481)) (node (lf 137451705696443) (lf 134151224279156) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003676356819) (lf 945866981952340042) (lf 138003676356819) (lf 138003676356819)) (lf 3522841)) (node (node (lf 1812127763) (lf 9372080980121890029592) (lf 1812127763) (lf 1812127763)) (node (lf 11953868503918762827780) (lf 10805411908) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 958573) (lf 9224480004834669281302) (lf 958573) (lf 958573)) (lf 3293523)) (node (node (lf 10551960966121102983190) (lf 9371783745845017919518) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 131405666967695) (lf 9002749773083725561864) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104664330421) (lf 9002902910864219226148) (lf 139104664330421) (lf 139104664330421)) (lf 837759150552727568)) (node (node (lf 11879653521) (lf 9371864833728054919240) (lf 11879653521) (lf 11879653521)) (node (lf 47834326425623) (lf 130851279503372) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732084845) (lf 130855977238596) (lf 68727732084845) (lf 68727732084845)) (lf 918826693899681832))) (node (node (node (lf 13624270987) (lf 981902377450422358) (lf 13624270987) (lf 13624270987)) (node (lf 12685107373) (lf 10804936730) (lf 12685107373) (lf 12685107373)) (node (lf 6241755165) (lf 1126035156303298678) (lf 6241755165) (lf 6241755165)) (lf 3227943)) (node (node (lf 17044108140563) (lf 6862963500321660567580) (lf 17044108140563) (lf 17044108140563)) (node (lf 14027399367) (lf 1157560357721391178) (lf 14027399367) (lf 14027399367)) (node (lf 16846250187) (lf 108856349327386) (lf 16846250187) (lf 16846250187)) (lf 3473761)) (node (node (lf 1319069) (lf 9372026945722454507560) (lf 1319069) (lf 1319069)) (node (lf 8781650092016033906830) (lf 1125974681821151240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905775308983) (lf 1108016361223667748) (lf 136905775308983) (lf 136905775308983)) (lf 837759151089598488)) (node (node (lf 16443220149) (lf 9372026969911710318676) (lf 16443220149) (lf 16443220149)) (node (lf 135804116164759) (lf 1108016359613054988) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720445434923532382) (lf 9002920943954426413126) (lf 1720445434923532382) (lf 1720445434923532382)) (lf 1135001675037114412)))) (node (node (node (node (lf 155655) (lf 1116992774085738550) (lf 155655) (lf 155655)) (node (lf 3825655861) (lf 88520216641548) (lf 3825655861) (lf 3825655861)) (node (lf 8120901657) (lf 135249460641818) (lf 8120901657) (lf 8120901657)) (node (lf 2105593) (lf 1108016363773804618) (lf 2105593) (lf 2105593))) (node (node (lf 918828891648401546) (lf 5829873768000938803216) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1564857) (lf 945846092506480676) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 130851950444566) (lf 17114587343) (lf 17114587343)) (lf 3359031)) (node (node (lf 10330573028833030774806) (lf 7822338307344378200092) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8634004080183119200394) (lf 630578721870413832) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202318730371152) (lf 134148204101658) (lf 202318730371152) (lf 202318730371152)) (lf 3473785)) (node (node (lf 1333096278779002888) (lf 9297996782744185028662) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 16174948497) (lf 891790800940744716) (lf 16174948497) (lf 16174948497)) (node (lf 136905641107641) (lf 1107996566926999602) (lf 136905641107641) (lf 136905641107641)) (lf 963859940924637212))) (node (node (node (lf 581639) (lf 918844288233209928) (lf 581639) (lf 581639)) (node (lf 12416524441) (lf 88520753528854) (lf 12416524441) (lf 12416524441)) (node (lf 51133398212635) (lf 108861181182020) (lf 51133398212635) (lf 51133398212635)) (lf 3293453)) (node (node (lf 79724190736521) (lf 6862891440528599253016) (lf 79724190736521) (lf 79724190736521)) (node (lf 1663171) (lf 17247862834) (lf 1663171) (lf 1663171)) (node (lf 2105561) (lf 909809595349286934) (lf 2105561) (lf 2105561)) (lf 3457353)) (node (node (lf 1286173) (lf 9371720695450234617886) (lf 1286173) (lf 1286173)) (node (lf 13960323212) (lf 675614715459846152) (lf 13960323212) (lf 13960323212)) (node (lf 8121131093) (lf 891802890871013412) (lf 8121131093) (lf 8121131093)) (lf 3383707)) (node (node (lf 11068532865973856010252) (lf 9298077849736501100602) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12544308438262711230532) (lf 1071946880663191564) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204578857179) (lf 108858899480644) (lf 140204578857179) (lf 140204578857179)) (lf 963859941058854942))) (node (node (node (lf 109962438246537) (lf 963883580894396494) (lf 109962438246537) (lf 109962438246537)) (node (lf 1548349) (lf 141304022548602) (lf 1548349) (lf 1548349)) (node (lf 122060489244874) (lf 1126010967047487562) (lf 122060489244874) (lf 122060489244874)) (lf 3375389)) (node (node (lf 5570256915) (lf 6862900449926877265948) (lf 5570256915) (lf 5570256915)) (node (lf 1468220762757849094) (lf 134148203773985) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 958501) (lf 909817289648668698) (lf 958501) (lf 958501)) (lf 3424597)) (node (node (lf 122606218043535) (lf 8043708244528061857822) (lf 122606218043535) (lf 122606218043535)) (node (lf 131406606491851) (lf 909801896485994504) (lf 131406606491851) (lf 131406606491851)) (node (lf 1135041812513849524) (lf 1071967772995043364) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 954852740864573456)) (node (node (lf 1378131176279400466) (lf 8855419052257054507084) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 103366625961301253300994070) (lf 7453376395475658784780) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852675792889672658419772) (lf 15972794436) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1080956280485314600))) (node (node (node (lf 42334217707533) (lf 1144031964036055126) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685058205) (lf 108860308766746) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 1107967979624284182) (lf 6376087631) (lf 6376087631)) (lf 3424553)) (node (node (lf 30238650327059) (lf 9371720694350722990108) (lf 30238650327059) (lf 30238650327059)) (node (lf 14027399305) (lf 1098993768604794962) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930605) (lf 15972466714) (lf 68727060930605) (lf 68727060930605)) (lf 3285391)) (node (node (lf 1351717) (lf 8043618180232095678508) (lf 1351717) (lf 1351717)) (node (lf 7583965263) (lf 7748542312855034740744) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371822294) (lf 111055641018418) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 927831143637172248)) (node (node (lf 3825655859) (lf 9372026973210245202010) (lf 3825655859) (lf 3825655859)) (node (lf 9076798002144061571270) (lf 738672811790598166) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578889919) (lf 9076743949046417866822) (lf 140204578889919) (lf 140204578889919)) (lf 918833290969448500)))) (node (node (node (node (lf 1597579) (lf 900822190994817082) (lf 1597579) (lf 1597579)) (node (lf 3825639449) (lf 738678858970333196) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 891802895702868004) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 1108000964973789266) (lf 3227907) (lf 3227907))) (node (node (lf 113810124972175) (lf 6862900443329807499280) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548473) (lf 1107975676205760545) (lf 1548473) (lf 1548473)) (node (lf 778329) (lf 909809593067536406) (lf 778329) (lf 778329)) (lf 3408193)) (node (node (lf 12416393367) (lf 8043735265026314502172) (lf 12416393367) (lf 12416393367)) (node (lf 59928820162635) (lf 9224002615577585745928) (lf 59928820162635) (lf 59928820162635)) (node (lf 16174948529) (lf 135255903092762) (lf 16174948529) (lf 16174948529)) (lf 3244411)) (node (node (lf 12416524453) (lf 9371864823832450269238) (lf 12416524453) (lf 12416524453)) (node (lf 1522263958689046546) (lf 1107963583054921740) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 69827377979483) (lf 1108000964973576242) (lf 69827377979483) (lf 69827377979483)) (lf 1134996726765027356))) (node (node (node (lf 22541666164741) (lf 981894680869027912) (lf 22541666164741) (lf 22541666164741)) (node (lf 1531963) (lf 10805690418) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 15973072964) (lf 52232909840411) (lf 52232909840411)) (lf 3457297)) (node (node (lf 114908697059465) (lf 6715371531134182948888) (lf 114908697059465) (lf 114908697059465)) (node (lf 42336097181701) (lf 141303753916466) (lf 42336097181701) (lf 42336097181701)) (node (lf 1153043564894748832) (lf 9076743922658138800150) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3260747)) (node (node (lf 10478164982626875817996) (lf 7379535385880762466334) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12322848423588720623686) (lf 9224047651573859532808) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 68727329169461) (lf 130852890116132) (lf 68727329169461) (lf 68727329169461)) (lf 3506559)) (node (node (lf 103365905588388) (lf 8043735281518988918842) (lf 103365905588388) (lf 103365905588388)) (node (lf 134154915848402) (lf 891789696731332620) (lf 134154915848402) (lf 134154915848402)) (node (lf 138004481663163) (lf 1126008766681628740) (lf 138004481663163) (lf 138004481663163)) (lf 1116982328389730334))) (node (node (node (lf 1812045835) (lf 1135020366734786638) (lf 1812045835) (lf 1812045835)) (node (lf 8389107771) (lf 88520753250326) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 1108000966584483922) (lf 6241869909) (lf 6241869909)) (lf 3490077)) (node (node (lf 14295670937) (lf 7895918118056491204636) (lf 14295670937) (lf 14295670937)) (node (lf 117661167575234) (lf 141303753916484) (lf 117661167575234) (lf 117661167575234)) (node (lf 16174882985) (lf 4563812378) (lf 16174882985) (lf 16174882985)) (lf 3473751)) (node (node (lf 999903581619609742) (lf 9150566932148176764958) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 122609439662223) (lf 1125974681821003784) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511223) (lf 945846088949710884) (lf 69827109511223) (lf 69827109511223)) (lf 1116982327450206224)) (node (node (lf 31339638579237) (lf 9298276018015710412876) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415315) (lf 7748542315054057996300) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245757) (lf 134156391448644) (lf 139105067245757) (lf 139105067245757)) (lf 837764099630121004))) (node (node (node (lf 81000834017453136196747268) (lf 1135026963804553306) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16980091037) (lf 10805411866) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 7305649325995941199894) (lf 8523604055) (lf 8523604055)) (lf 3244331)) (node (node (lf 47832447049751) (lf 9371765730346996776988) (lf 47832447049751) (lf 47832447049751)) (node (lf 50033081294923) (lf 141303619682412) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315497005) (lf 909835981346619418) (lf 7315497005) (lf 7315497005)) (lf 3457393)) (node (node (lf 2751766533) (lf 8855419034664868462636) (lf 2751766533) (lf 2751766533)) (node (lf 7583965257) (lf 9224281838754483224584) (lf 7583965257) (lf 7583965257)) (node (lf 2039929) (lf 134148203774002) (lf 2039929) (lf 2039929)) (lf 1144003925751349272)) (node (node (lf 7986405427) (lf 9372081028500401651824) (lf 7986405427) (lf 7986405427)) (node (lf 9076798002144061472918) (lf 909809597630988310) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310388927) (lf 1107994367904022598) (lf 140204310388927) (lf 140204310388927)) (lf 1080962877555081268)))) (node (node (node (node (lf 4630585349) (lf 963872585778118714) (lf 4630585349) (lf 4630585349)) (node (lf 8120639513) (lf 88520081833996) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 1107975677817045028) (lf 16711885001) (lf 16711885001)) (node (lf 3326211) (lf 1108019656671527020) (lf 3326211) (lf 3326211))) (node (node (lf 113259362508938) (lf 7527046280379342618640) (lf 113259362508938) (lf 113259362508938)) (node (lf 1515697) (lf 4563812385) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 1098960780235669526) (lf 1056857) (lf 1056857)) (lf 3522881)) (node (node (lf 14563877001) (lf 9371927859933582409756) (lf 14563877001) (lf 14563877001)) (node (lf 59928551710733) (lf 78074452934664) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662547) (lf 90164517290020) (lf 16443662547) (lf 16443662547)) (lf 3375485)) (node (node (lf 828759099802157192) (lf 9298140897932261146678) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 981902380739748034) (lf 891789696731136012) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1702429936701104186) (lf 135247849947186) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 810737553727979550))) (node (node (node (lf 40134926016521) (lf 954875282128011340) (lf 40134926016521) (lf 40134926016521)) (node (lf 67623924949019) (lf 10805690476) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694811) (lf 945864782929084486) (lf 67626072694811) (lf 67626072694811)) (lf 3408153)) (node (node (lf 7674566190327676371080) (lf 9150666008041444212760) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 5704884293) (lf 108860308766788) (lf 5704884293) (lf 5704884293)) (node (lf 1990851) (lf 1099009161029386262) (lf 1990851) (lf 1990851)) (lf 3457359)) (node (node (lf 12684861581) (lf 8043618172535514284062) (lf 12684861581) (lf 12684861581)) (node (lf 131405666967755) (lf 738665110243147784) (lf 131405666967755) (lf 131405666967755)) (node (lf 134706483601589) (lf 7453376408669798318116) (lf 134706483601589) (lf 134706483601589)) (lf 734173610343907344)) (node (node (lf 846773498580074636) (lf 9298140900131284402234) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48934106488855) (lf 891789696731480076) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372081034554964132026) (lf 1098989367538040900) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 810740302842593320))) (node (node (node (lf 5033385995) (lf 1080980469741125716) (lf 5033385995) (lf 5033385995)) (node (lf 4094009373) (lf 1107967979624341526) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 135249460641900) (lf 6241820749) (lf 6241820749)) (lf 3440927)) (node (node (lf 14228553880) (lf 9297870667660967264284) (lf 14228553880) (lf 14228553880)) (node (lf 40136939708425) (lf 945866983227408458) (lf 40136939708425) (lf 40136939708425)) (node (lf 16107765928) (lf 7248166938) (lf 16107765928) (lf 16107765928)) (lf 3318163)) (node (node (lf 270365) (lf 9372026940224896368670) (lf 270365) (lf 270365)) (node (lf 8191291231262545068174) (lf 74774039003144) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1684412239320891446) (lf 1098968476817391652) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 756694357796782104)) (node (node (lf 11363716799950966136868) (lf 9371927887421373104206) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415255) (lf 1071972169431007244) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089087) (lf 1126034055449444420) (lf 2089087) (lf 2089087)) (lf 963864889196724268))) (node (node (node (lf 95118293049483) (lf 1135039058432458864) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819292319) (lf 141303753916442) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 1071946881334280214) (lf 8523603999) (lf 8523603999)) (lf 3391789)) (node (node (lf 118209782210711) (lf 7822257242551085383708) (lf 118209782210711) (lf 118209782210711)) (node (lf 120410416455883) (lf 141303754899574) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485263) (lf 111057922768922) (lf 140203773485263) (lf 140203773485263)) (lf 3211639)) (node (node (lf 99517413531813) (lf 9372026947921477763116) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027448521) (lf 1098953083654602760) (lf 14027448521) (lf 14027448521)) (node (lf 13872528070710259286072) (lf 945864778902454322) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 774708756574732316)) (node (node (lf 135802102669463) (lf 137449759055994) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 1107967981235650582) (lf 5973401673) (lf 5973401673)) (node (lf 9445881518900173848766) (lf 9224480031222948347974) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 900819991971561526))))) (node (node (node (node (node (lf 90117) (lf 963877534855512118) (lf 90117) (lf 90117)) (node (lf 135252279746710) (lf 141296371531784) (lf 135252279746710) (lf 135252279746710)) (node (lf 5973385241) (lf 111060204470298) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 1098989367538319434) (lf 1056881) (lf 1056881))) (node (node (lf 112711552966797) (lf 1144052854756982908) (lf 112711552966797) (lf 112711552966797)) (node (lf 1056825) (lf 90170758561828) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 909809593067388950) (lf 14967038159) (lf 14967038159)) (lf 3326259)) (node (node (lf 117659959279767) (lf 9297996768450533867548) (lf 117659959279767) (lf 117659959279767)) (node (lf 129206375243915) (lf 630578719186059272) (lf 129206375243915) (lf 129206375243915)) (node (lf 139654017663182) (lf 1098993765584617498) (lf 139654017663182) (lf 139654017663182)) (lf 3408249)) (node (node (lf 161631833489414) (lf 9371864822732938641460) (lf 161631833489414) (lf 161631833489414)) (node (lf 14027432081) (lf 9224470989938833129480) (lf 14027432081) (lf 14027432081)) (node (lf 16712130745) (lf 945866977925742642) (lf 16712130745) (lf 16712130745)) (lf 900809546141335580))) (node (node (node (lf 4764803079) (lf 1135009371618508858) (lf 4764803079) (lf 4764803079)) (node (lf 12416622761) (lf 141296640294924) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978131) (lf 9530343474) (lf 67626206978131) (lf 67626206978131)) (lf 3514795)) (node (node (lf 1225023081257508876) (lf 9372026932528314974224) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 2105505) (lf 141300800766002) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 891795196839772182) (lf 2105567) (lf 2105567)) (lf 3260743)) (node (node (lf 50031738740763) (lf 6862963501421172195358) (lf 50031738740763) (lf 50031738740763)) (node (lf 13960323274) (lf 675614712641273864) (lf 13960323274) (lf 13960323274)) (node (lf 8389599349) (lf 1098968476816916516) (lf 8389599349) (lf 8389599349)) (lf 3506557)) (node (node (lf 3020201997) (lf 8043681238323460374586) (lf 3020201997) (lf 3020201997)) (node (lf 64327672045651) (lf 7305649320498383061004) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204713140411) (lf 1126035154961088562) (lf 140204713140411) (lf 140204713140411)) (lf 918823944785068062))) (node (node (node (lf 110512261243017) (lf 1135019267223158860) (lf 110512261243017) (lf 110512261243017)) (node (lf 137451705696443) (lf 141303619895412) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003676356811) (lf 111060204748874) (lf 138003676356811) (lf 138003676356811)) (lf 3277083)) (node (node (lf 3422740499) (lf 6198817663272125448220) (lf 3422740499) (lf 3422740499)) (node (lf 1630279) (lf 8657928260) (lf 1630279) (lf 1630279)) (node (lf 892997) (lf 90163309215770) (lf 892997) (lf 892997)) (lf 3342675)) (node (node (lf 1288081172622204954) (lf 8043681222930297585694) (lf 1288081172622204954) (lf 1288081172622204954)) (node (lf 122609439695047) (lf 9076536749378697986056) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135043461982863572) (lf 9076689887159191650340) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 900809545336029200)) (node (node (lf 16174686377) (lf 9372026963314640552008) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003799) (lf 1098955282677530636) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732019261) (lf 1098993765584617540) (lf 68727732019261) (lf 68727732019261)) (lf 927833893154439208))) (node (node (node (lf 1155085) (lf 1080981569252753494) (lf 1155085) (lf 1155085)) (node (lf 12685107357) (lf 17247387674) (lf 12685107357) (lf 12685107357)) (node (lf 8389369885) (lf 82466727739414) (lf 8389369885) (lf 8389369885)) (lf 3260711)) (node (node (lf 30238650343447) (lf 7527046286976412385308) (lf 30238650343447) (lf 30238650343447)) (node (lf 114912455614601) (lf 1157562556744679498) (lf 114912455614601) (lf 114912455614601)) (node (lf 137454927306954) (lf 111055641018394) (lf 137454927306954) (lf 137454927306954)) (lf 3490145)) (node (node (lf 1319065) (lf 7527091331768779194412) (lf 1319065) (lf 1319065)) (node (lf 1712209) (lf 7453376393276635529224) (lf 1712209) (lf 1712209)) (node (lf 140204310421719) (lf 9076897052742051069988) (lf 140204310421719) (lf 140204310421719)) (lf 878304192119652376)) (node (node (lf 16443154597) (lf 9372026971011221946454) (lf 16443154597) (lf 16443154597)) (node (lf 135804653068487) (lf 9076897039547911536652) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720445434923499614) (lf 9076707920249398837318) (lf 1720445434923499614) (lf 1720445434923499614)) (lf 1144008874291871788)))) (node (node (node (node (lf 155659) (lf 1135007172595253302) (lf 155659) (lf 155659)) (node (lf 3825655833) (lf 141296774774796) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 137448483930138) (lf 14564384981) (lf 14564384981)) (node (lf 2105585) (lf 9224480033421971603530) (lf 2105585) (lf 2105585))) (node (node (lf 918828892453707914) (lf 6862891436130552741904) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1564849) (lf 90170758889508) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 1098960780235522070) (lf 14966972575) (lf 14966972575)) (lf 3424567)) (node (node (lf 84628054252200188107210760) (lf 8855355975473992138780) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8634058123378647646346) (lf 1071933686255026184) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200706640) (lf 135247849947162) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3506553)) (node (node (lf 97318121808009) (lf 9371783759039157452854) (lf 97318121808009) (lf 97318121808009)) (node (lf 8855378520966094717072) (lf 909805199450259468) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16711884985) (lf 1126010965704917042) (lf 16711884985) (lf 16711884985)) (lf 981874339434151964))) (node (node (node (lf 1122313) (lf 927851485340483656) (lf 1122313) (lf 1122313)) (node (lf 16711622825) (lf 10805690394) (lf 16711622825) (lf 16711622825)) (node (lf 67626206978075) (lf 111060204470340) (lf 67626206978075) (lf 67626206978075)) (lf 3375377)) (node (node (lf 97316511015053) (lf 8043483061248158040088) (lf 97316511015053) (lf 97316511015053)) (node (lf 1728707) (lf 17248927794) (lf 1728707) (lf 1728707)) (node (lf 1777825) (lf 1071967772055519254) (lf 1777825) (lf 1777825)) (lf 3539273)) (node (node (lf 33537051025421) (lf 8043591150937750011934) (lf 33537051025421) (lf 33537051025421)) (node (lf 1695823) (lf 7453160220494521352200) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 909817289648930852) (lf 66528305913909) (lf 66528305913909)) (lf 3408255)) (node (node (lf 97318390243469) (lf 8043708259921224646714) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368595) (lf 9076536751577721241612) (lf 14564368595) (lf 14564368595)) (node (lf 140204578791643) (lf 130855171833924) (lf 140204578791643) (lf 140204578791643)) (lf 981874339568369694))) (node (node (node (lf 109962438312073) (lf 981897979403911246) (lf 109962438312073) (lf 109962438312073)) (node (lf 4094124085) (lf 141297310908438) (lf 4094124085) (lf 4094124085)) (node (lf 137453853434066) (lf 115458251259986) (lf 137453853434066) (lf 137453853434066)) (lf 3391773)) (node (node (lf 5570453523) (lf 7379409283991684235292) (lf 5570453523) (lf 5570453523)) (node (lf 118211393167559) (lf 134151224066116) (lf 118211393167559) (lf 118211393167559)) (node (lf 565285) (lf 945846087204503578) (lf 565285) (lf 565285)) (lf 3359063)) (node (node (lf 122608365592719) (lf 8043735266125826129950) (lf 122608365592719) (lf 122608365592719)) (node (lf 122609439694991) (lf 945830694041829384) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135043461982617780) (lf 9002920925262728740900) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 963859940119330832)) (node (node (lf 1378133375302656018) (lf 9298140910026889052236) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 103367511432038939215151126) (lf 891789699281633292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658288700) (lf 134148204101700) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1116985077504344104))) (node (node (node (lf 24740957888517) (lf 1144031966183538774) (lf 24740957888517) (lf 24740957888517)) (node (lf 16980091061) (lf 141300800765978) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 1125982378402201622) (lf 8523604059) (lf 8523604059)) (lf 3457321)) (node (node (lf 47830836371475) (lf 8043591149838238384156) (lf 47830836371475) (lf 47830836371475)) (node (lf 14564270217) (lf 1157560358258262098) (lf 14564270217) (lf 14564270217)) (node (lf 62129722466349) (lf 134148203773978) (lf 62129722466349) (lf 62129722466349)) (lf 3375473)) (node (node (lf 29140078370853) (lf 8043699245025388494892) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465169) (lf 909801898767892488) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371822262) (lf 115454224400434) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 954852741401444376)) (node (node (lf 3825655831) (lf 9372081016405773746266) (lf 3825655831) (lf 3825655831)) (node (lf 8191327264458147414166) (lf 82472901951510) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578824415) (lf 9224317901636362715206) (lf 140204578824415) (lf 140204578824415)) (lf 954862087988478004)))) (node (node (node (node (lf 13020446858) (lf 918836589504331834) (lf 13020446858) (lf 13020446858)) (node (lf 8120639541) (lf 1157515273583230988) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 909817294212382756) (lf 14564368585) (lf 14564368585)) (node (lf 3260675) (lf 1126015363751706706) (lf 3260675) (lf 3260675))) (node (node (lf 113810124955787) (lf 8043492064049366286352) (lf 113810124955787) (lf 113810124955787)) (node (lf 1548465) (lf 1107975679092113444) (lf 1548465) (lf 1548465)) (node (lf 778321) (lf 945838390623371286) (lf 778321) (lf 778321)) (lf 3440961)) (node (node (lf 14563877015) (lf 9298113862040845713436) (lf 14563877015) (lf 14563877015)) (node (lf 59928551710789) (lf 675618018558132232) (lf 59928551710789) (lf 59928551710789)) (node (lf 1153054011731607728) (lf 137454926381082) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3277179)) (node (node (lf 11342749833) (lf 9371900852629469298742) (lf 11342749833) (lf 11342749833)) (node (lf 1522266157712302098) (lf 738667307118837772) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 69827377979451) (lf 1126015363751493682) (lf 69827377979451) (lf 69827377979451)) (lf 1144003926019784732))) (node (node (node (lf 40134925950981) (lf 1117002669690388552) (lf 40134925950981) (lf 40134925950981)) (node (lf 4094124059) (lf 10805690436) (lf 4094124059) (lf 4094124059)) (node (lf 67626341195803) (lf 134149948997700) (lf 67626341195803) (lf 67626341195803)) (lf 3490065)) (node (node (lf 114910844559503) (lf 7896026202248525037592) (lf 114910844559503) (lf 114910844559503)) (node (lf 5704851525) (lf 141304022384690) (lf 5704851525) (lf 5704851525)) (node (lf 1990891) (lf 130851950919702) (lf 1990891) (lf 1990891)) (lf 3293515)) (node (node (lf 10478164998020239958042) (lf 7527109338470707314718) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1504253957957607498) (lf 74770146344968) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 7852433461) (lf 1098968476817063972) (lf 7852433461) (lf 7852433461)) (lf 3539327)) (node (node (lf 96768634421388) (lf 8043744288718243676218) (lf 96768634421388) (lf 96768634421388)) (node (lf 1761367) (lf 909804095509250060) (lf 1761367) (lf 1761367)) (node (lf 9372081034555501134042) (lf 945866977925742660) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 1134996726899245086))) (node (node (node (lf 106507) (lf 1144027565989544014) (lf 106507) (lf 106507)) (node (lf 4094074925) (lf 141303217307670) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 1126015365093998674) (lf 6241869901) (lf 6241869901)) (lf 3522845)) (node (node (lf 14295670941) (lf 8043492070646436053020) (lf 14295670941) (lf 14295670941)) (node (lf 117661570228418) (lf 137449758998596) (lf 117661570228418) (lf 117661570228418)) (node (lf 16711753897) (lf 108856349179930) (lf 16711753897) (lf 16711753897)) (lf 3539287)) (node (node (lf 8191210140627843072142) (lf 9298140884738121613342) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 131405532684431) (lf 891787497708224520) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440148023) (lf 9076743930354720194596) (lf 66528440148023) (lf 66528440148023)) (lf 1134996725959720976)) (node (node (lf 33538661834789) (lf 9372062994310682837068) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748119) (lf 909804097791148044) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975676) (lf 135255903092804) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 900814494413422636))) (node (node (node (lf 86321394720907) (lf 1135026965952036954) (lf 86321394720907) (lf 86321394720907)) (node (lf 12819325111) (lf 17248927770) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 7453223278585886048278) (lf 6376054815) (lf 6376054815)) (lf 3260715)) (node (node (lf 100615985504407) (lf 7379535384781250838556) (lf 100615985504407) (lf 100615985504407)) (node (lf 1486230763086635018) (lf 141303753916524) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68726792233005) (lf 945864778902454298) (lf 68726792233005) (lf 68726792233005)) (lf 3482023)) (node (node (lf 3557138469) (lf 9298140892434703007788) (lf 3557138469) (lf 3557138469)) (node (lf 5436416017) (lf 945830695786921992) (lf 5436416017) (lf 5436416017)) (node (lf 66528440393817) (lf 135247849619506) (lf 66528440393817) (lf 66528440393817)) (lf 734173611149213724)) (node (node (lf 65424633258007) (lf 9372081032898448162936) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 945838394650017814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106334) (lf 1108016363505369158) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 1116991674574110772)))) (node (node (node (node (lf 2483134469) (lf 981886984287633466) (lf 2483134469) (lf 2483134469)) (node (lf 12416639157) (lf 141296639967244) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 1125990076326559780) (lf 14564270233) (lf 14564270233)) (node (lf 3350935) (lf 1126035154961088620) (lf 3350935) (lf 3350935))) (node (node (lf 113260302041231) (lf 9371720687753653223440) (lf 113260302041231) (lf 113260302041231)) (node (lf 1515681) (lf 10805084210) (lf 1515681) (lf 1515681)) (node (lf 663585) (lf 1107967979624628246) (lf 663585) (lf 663585)) (lf 3547567)) (node (node (lf 7969822190145161576584) (lf 9372026939125384740892) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 44535388872717) (lf 78074453262344) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846348531) (lf 909817289648783396) (lf 16846348531) (lf 16846348531)) (lf 3391869)) (node (node (lf 483373) (lf 9150666024534118629430) (lf 483373) (lf 483373)) (node (lf 1089988771796639938) (lf 76973061914636) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 13946306041455445753914) (lf 137447141638194) (lf 13946306041455445753914) (lf 13946306041455445753914)) (lf 819744752982736926))) (node (node (node (lf 40134926082057) (lf 963882481382768716) (lf 40134926082057) (lf 40134926082057)) (node (lf 8254873627) (lf 17248141420) (lf 8254873627) (lf 8254873627)) (node (lf 67626072629275) (lf 108861181493318) (lf 67626072629275) (lf 67626072629275)) (lf 3424537)) (node (node (lf 7674638256168252850316) (lf 9372026936926361485336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 46734412128261) (lf 141300800766020) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 1108016360284143638) (lf 1990819) (lf 1990819)) (lf 3195219)) (node (node (lf 103364831715468) (lf 8855274911780210950174) (lf 103364831715468) (lf 103364831715468)) (node (lf 114912858300559) (lf 7453223270889304653832) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104933028053) (lf 7748524313849688014884) (lf 139104933028053) (lf 139104933028053)) (lf 756694357259911184)) (node (node (lf 11879686313) (lf 9371927876426256826426) (lf 11879686313) (lf 11879686313)) (node (lf 65426915254295) (lf 909804095509397516) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298289549712696230074) (lf 1107996566926999620) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 819747502097350696))) (node (node (node (lf 614411) (lf 1117009266760155220) (lf 614411) (lf 614411)) (node (lf 8389107757) (lf 1107967980363235350) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 134156391661684) (lf 8389369941) (lf 8389369941)) (lf 3490079)) (node (node (lf 14228553884) (lf 9371657643955939688476) (lf 14228553884) (lf 14228553884)) (node (lf 48933166964745) (lf 141300801044554) (lf 48933166964745) (lf 48933166964745)) (node (lf 16644636840) (lf 15972319258) (lf 16644636840) (lf 16644636840)) (lf 3375457)) (node (node (lf 270361) (lf 9372080983420424912926) (lf 270361) (lf 270361)) (node (lf 8781587041621250719886) (lf 130851011067912) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1684415537855774774) (lf 1107975676206350372) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 774708756306296856)) (node (node (lf 12416622757) (lf 9372026966613175435342) (lf 12416622757) (lf 12416622757)) (node (lf 122609976631495) (lf 9224317869750525509644) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243728991) (lf 1126035154961088580) (lf 69827243728991) (lf 69827243728991)) (lf 981879287706239020))) (node (node (node (lf 112711552835723) (lf 1144046257687216240) (lf 112711552835723) (lf 112711552835723)) (node (lf 17114325175) (lf 137449758998554) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 9002749780780306956310) (lf 14967070935) (lf 14967070935)) (lf 3195187)) (node (node (lf 100066162573463) (lf 7896044218846057807900) (lf 100066162573463) (lf 100066162573463)) (node (lf 129206509478091) (lf 639588122027458568) (lf 129206509478091) (lf 129206509478091)) (node (lf 1144046262788374734) (lf 130855440302106) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3252619)) (node (node (lf 94569275629730) (lf 9298276000423524368428) (lf 94569275629730) (lf 94569275629730)) (node (lf 16174948559) (lf 1107960283043561480) (lf 16174948559) (lf 16174948559)) (node (lf 13872528070710125068344) (lf 108858899480626) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 810737553593761820)) (node (node (lf 135802505322647) (lf 725156514947497992) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901719) (lf 1125982379745165334) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 945866979670638666) (lf 2105473) (lf 2105473)) (lf 918834390481076278))))) (node (node (node (node (node (lf 155653) (lf 981884785264377910) (lf 155653) (lf 155653)) (node (lf 135252682399894) (lf 141296371859464) (lf 135252682399894) (lf 135252682399894)) (node (lf 8120901705) (lf 115458251046938) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 1107996566927278154) (lf 2105599) (lf 2105599))) (node (node (lf 774704907479523466) (lf 1144052856904466556) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1441222253529727008) (lf 90168611078180) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 17114587351) (lf 945838390623223830) (lf 17114587351) (lf 17114587351)) (lf 3391797)) (node (node (lf 1253401) (lf 9371783744745506291740) (lf 1253401) (lf 1253401)) (node (lf 8634058124478226456770) (lf 7453115184498247565320) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974385) (lf 1126015363751493658) (lf 1974385) (lf 1974385)) (lf 3424633)) (node (node (lf 1384489) (lf 9372026952319524274228) (lf 1384489) (lf 1384489)) (node (lf 16174948553) (lf 738668413609869324) (lf 16174948553) (lf 16174948553)) (node (lf 16712114393) (lf 111057922768946) (lf 16712114393) (lf 16712114393)) (lf 918823944650850332))) (node (node (node (lf 188423) (lf 1144016570873266234) (lf 188423) (lf 188423)) (node (lf 12416622745) (lf 1157559254048997388) (lf 12416622745) (lf 12416622745)) (node (lf 51133398278171) (lf 15973072946) (lf 51133398278171) (lf 51133398278171)) (lf 3547567)) (node (node (lf 1225023081257508872) (lf 9372080975723843518480) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 9445588753034933305504) (lf 115459526115378) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 9002902903167637831702) (lf 1826977) (lf 1826977)) (lf 3342663)) (node (node (lf 85232590957988797898440714) (lf 7527046288075924013086) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 114362968260748) (lf 6051207670890045292552) (lf 114362968260748) (lf 114362968260748)) (node (lf 68727597867093) (lf 1107975676205875236) (lf 68727597867093) (lf 68727597867093)) (lf 3539325)) (node (node (lf 7315234853) (lf 8043699252721969889338) (lf 7315234853) (lf 7315234853)) (node (lf 64327135158341) (lf 7453223273088327909388) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067163867) (lf 909835981346619460) (lf 139105067163867) (lf 139105067163867)) (lf 927831144039825438))) (node (node (node (lf 92369178460297) (lf 1144026466477916236) (lf 92369178460297) (lf 92369178460297)) (node (lf 16778756283) (lf 135250735906934) (lf 16778756283) (lf 16778756283)) (node (lf 138003407855819) (lf 130855440859210) (lf 138003407855819) (lf 138003407855819)) (lf 3293467)) (node (node (lf 5570224147) (lf 6346391615862070296604) (lf 5570224147) (lf 5570224147)) (node (lf 47834058006599) (lf 17247862852) (lf 47834058006599) (lf 47834058006599)) (node (lf 892965) (lf 90164517175322) (lf 892965) (lf 892965)) (lf 3375445)) (node (node (lf 1288081172622204950) (lf 8855355976573503766558) (lf 1288081172622204950) (lf 1288081172622204950)) (node (lf 131405532717255) (lf 9224110701968642834440) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982863540) (lf 7748542328248197529636) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 918823943845543952)) (node (node (lf 16174686353) (lf 9298113888429124780108) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907479) (lf 1107962482066489356) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727329366077) (lf 1108000964973576260) (lf 68727329366077) (lf 68727329366077)) (lf 963862690173468712))) (node (node (node (lf 24740957921293) (lf 1117010366271782998) (lf 24740957921293) (lf 24740957921293)) (node (lf 16980091067) (lf 10805084186) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 82467935698966) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 47830836387863) (lf 8043555121041219354652) (lf 47830836387863) (lf 47830836387863)) (node (lf 14564270279) (lf 141301337915474) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 115454224400410) (lf 8389533805) (lf 8389533805)) (lf 3514795)) (node (node (lf 1319057) (lf 9371765739143089799212) (lf 1319057) (lf 1319057)) (node (lf 5436465229) (lf 891787500258377736) (lf 5436465229) (lf 5436465229)) (node (lf 135805995245751) (lf 9224471005331995918372) (lf 135805995245751) (lf 135805995245751)) (lf 900809545872900120)) (node (node (lf 1098981675520925860) (lf 9372081014206750490710) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 122609976533143) (lf 9224470992137856385036) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204578889967) (lf 9224281872839343685702) (lf 140204578889967) (lf 140204578889967)) (lf 819754099167117364)))) (node (node (node (node (lf 1161938600137375748) (lf 1144014371850010678) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8120639543) (lf 88520081489932) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 90169483345956) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 130855977451602) (lf 3195139) (lf 3195139))) (node (node (lf 918828892453732493) (lf 8043483056850111528976) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1564833) (lf 141298250907684) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 1107967979624480790) (lf 17114587295) (lf 17114587295)) (lf 3350935)) (node (node (lf 10330573028833030774792) (lf 9298077833243826683932) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8634058124478159274122) (lf 9002641686692668473352) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194321) (lf 137447141638170) (lf 16175194321) (lf 16175194321)) (lf 3539321)) (node (node (lf 11879653541) (lf 7527172402059630149686) (lf 11879653541) (lf 11879653541)) (node (lf 1728595) (lf 78074721697804) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 115455969345586) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 981891931620196380))) (node (node (node (lf 13745036271621) (lf 954873083104755784) (lf 13745036271621) (lf 13745036271621)) (node (lf 16711622809) (lf 9530515482) (lf 16711622809) (lf 16711622809)) (node (lf 52232909905995) (lf 115458251046980) (lf 52232909905995) (lf 52232909905995)) (lf 3408145)) (node (node (lf 114908697059469) (lf 6862900447727854010392) (lf 114908697059469) (lf 114908697059469)) (node (lf 46734412161093) (lf 134151224066098) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 9002920917566147346454) (lf 2105553) (lf 2105553)) (lf 3195211)) (node (node (lf 51129237069837) (lf 6863008537417445982238) (lf 51129237069837) (lf 51129237069837)) (node (lf 44535523139655) (lf 9002686722688942260232) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389566549) (lf 945846087204765732) (lf 8389566549) (lf 8389566549)) (lf 3441023)) (node (node (lf 103915460010125) (lf 9298086856935755857978) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443416787) (lf 9224110704167666089996) (lf 16443416787) (lf 16443416787)) (node (lf 140204578660539) (lf 1098987168514752580) (lf 140204578660539) (lf 140204578660539)) (lf 981891931754414110))) (node (node (node (lf 900812294652559497) (lf 1080977171206242382) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4094124077) (lf 88520752922646) (lf 4094124077) (lf 4094124077)) (node (lf 137453853434058) (lf 130855977730130) (lf 137453853434058) (lf 137453853434058)) (lf 3440925)) (node (node (lf 12147990681) (lf 7600770212876601507868) (lf 12147990681) (lf 12147990681)) (node (lf 963883583378350274) (lf 141303619682372) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16712081609) (lf 90167201529882) (lf 16712081609) (lf 16712081609)) (lf 3408215)) (node (node (lf 999887088878010510) (lf 8043744273325080887326) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 131405532717199) (lf 130851010920456) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023543) (lf 9076707901557701165092) (lf 2023543) (lf 2023543)) (lf 981874338628845584)) (node (node (lf 1378133375436873746) (lf 9150666036628746534988) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 103367511432038939215052822) (lf 1071965572361142284) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672121417788) (lf 135247849947204) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1144006675268616232))) (node (node (node (lf 42334217674757) (lf 1080983768276009050) (lf 42334217674757) (lf 42334217674757)) (node (lf 12684992669) (lf 115459526115354) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 738672805616582678) (lf 6376087583) (lf 6376087583)) (lf 3522857)) (node (node (lf 47832446984211) (lf 6863008536317934354460) (lf 47832446984211) (lf 47832446984211)) (node (lf 972891882211819656) (lf 17248927852) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8389501005) (lf 135247849619482) (lf 8389501005) (lf 8389501005)) (lf 3408241)) (node (node (lf 29139809902597) (lf 8855355984270085161004) (lf 29139809902597) (lf 29139809902597)) (node (lf 5436448841) (lf 1071967771115995144) (lf 5436448841) (lf 5436448841)) (node (lf 1117028513516011702) (lf 7248314418) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 963859940656201752)) (node (node (lf 7986421815) (lf 9298276037806919712880) (lf 7986421815) (lf 7986421815)) (node (lf 9076798002144061571222) (lf 82472902098966) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578824383) (lf 130855172145222) (lf 140204578824383) (lf 140204578824383)) (lf 963869287243235380)))) (node (node (node (node (lf 872488965) (lf 927843788759089210) (lf 872488965) (lf 872488965)) (node (lf 3825541145) (lf 88520081686540) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 90169483821092) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 1108016364310675538) (lf 3293443) (lf 3293443))) (node (node (lf 86871083442314) (lf 6715371526736136437776) (lf 86871083442314) (lf 86871083442314)) (node (lf 1548449) (lf 1125990077601628196) (lf 1548449) (lf 1548449)) (node (lf 778273) (lf 82470620397590) (lf 778273) (lf 778273)) (lf 3473729)) (node (node (lf 119307280507017) (lf 9150566931048665137180) (lf 119307280507017) (lf 119307280507017)) (node (lf 42336231399437) (lf 738668413341433864) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577896691) (lf 1126034055449444378) (lf 16577896691) (lf 16577896691)) (lf 3309947)) (node (node (lf 11879653513) (lf 9371909859828724056118) (lf 11879653513) (lf 11879653513)) (node (lf 1522266157846519826) (lf 76969169600524) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 68727731871803) (lf 15972794418) (lf 68727731871803) (lf 68727731871803)) (lf 756694358199435294))) (node (node (node (lf 22541666230281) (lf 1135017068199903304) (lf 22541666230281) (lf 22541666230281)) (node (lf 3959840795) (lf 17248141380) (lf 3959840795) (lf 3959840795)) (node (lf 67626072694859) (lf 135249460641860) (lf 67626072694859) (lf 67626072694859)) (lf 3522833)) (node (node (lf 114908697043081) (lf 9371765728147973521432) (lf 114908697043081) (lf 114908697043081)) (node (lf 46734143692805) (lf 108856349327393) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925315) (lf 1098960780235997206) (lf 1925315) (lf 1925315)) (lf 3342667)) (node (node (lf 85837127663781805736280076) (lf 7600896314765679738910) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1504253957957607494) (lf 74771354304520) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 139104664576213) (lf 1107975676206022692) (lf 139104664576213) (lf 139104664576213)) (lf 734170311808974864)) (node (node (lf 103365905588364) (lf 8855419042361449857082) (lf 103365905588364) (lf 103365905588364)) (node (lf 48934106587207) (lf 76973062111244) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372081034555501134010) (lf 111057922768964) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 1144003926154002462))) (node (node (node (lf 5033271307) (lf 963886879429279828) (lf 5033271307) (lf 5033271307)) (node (lf 4094074909) (lf 1098966829831716886) (lf 4094074909) (lf 4094074909)) (node (lf 8389369947) (lf 15973073004) (lf 8389369947) (lf 8389369947)) (lf 3359007)) (node (node (lf 12080873624) (lf 8855148809891132719132) (lf 12080873624) (lf 12080873624)) (node (lf 1646665) (lf 141304022384708) (lf 1646665) (lf 1646665)) (node (lf 16644964552) (lf 111055640870938) (lf 16644964552) (lf 16644964552)) (lf 3359067)) (node (node (lf 1318945) (lf 9371927861033094037534) (lf 1318945) (lf 1318945)) (node (lf 131406606491791) (lf 909801896486141960) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826975031351) (lf 9224317882944665042980) (lf 69826975031351) (lf 69826975031351)) (lf 1144003925214478352)) (node (node (lf 64324987412517) (lf 9372081008709192351820) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 9002920912068589207564) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754468946108) (lf 137454926381124) (lf 140754468946108) (lf 140754468946108)) (lf 918828892922937388))) (node (node (node (lf 95117487743115) (lf 1144034163059310682) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819325087) (lf 134151224066074) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 7748371183765775745046) (lf 8523604047) (lf 8523604047)) (lf 3309867)) (node (node (lf 118208171548823) (lf 7527109337371195686940) (lf 118208171548823) (lf 118208171548823)) (node (lf 1486237360156401674) (lf 137449758998636) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 140203907735787) (lf 1107994367903711258) (lf 140203907735787) (lf 140203907735787)) (lf 3506545)) (node (node (lf 3020201989) (lf 9371927868729675431980) (lf 3020201989) (lf 3020201989)) (node (lf 7583965201) (lf 9224317867551502254088) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393785) (lf 137447141310514) (lf 66528440393785) (lf 66528440393785)) (lf 878288799225069596)) (node (node (lf 7986405399) (lf 10805690497) (lf 7986405399) (lf 7986405399)) (node (lf 1777753) (lf 82472902426646) (lf 1777753) (lf 1777753)) (node (lf 9445881521099733975230) (lf 1126030762014883910) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 1144013272338382900)))) (node (node (node (node (lf 4630618117) (lf 981891933633462330) (lf 4630618117) (lf 4630618117)) (node (lf 12416639145) (lf 891801246301208588) (lf 12416639145) (lf 12416639145)) (node (lf 16711884953) (lf 9530015794) (lf 16711884953) (lf 16711884953)) (node (lf 3416479) (lf 1126035162745749622) (lf 3416479) (lf 3416479))) (node (node (lf 113260302033034) (lf 9371765723749927010320) (lf 113260302033034) (lf 113260302033034)) (node (lf 2105529) (lf 8657600562) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 1125982378402545686) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3293509)) (node (node (lf 32437673631771) (lf 9372080982320913285148) (lf 32437673631771) (lf 32437673631771)) (node (lf 59929625468997) (lf 1098956383531728904) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880275) (lf 945846087204618276) (lf 16577880275) (lf 16577880275)) (lf 3416479)) (node (node (lf 163831125213194) (lf 9372026953419035902006) (lf 163831125213194) (lf 163831125213194)) (node (lf 1089990970819895490) (lf 130851279159308) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1702428837122097210) (lf 135255903092786) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 837759151492251678))) (node (node (node (lf 92919001391241) (lf 981896879892283468) (lf 92919001391241) (lf 92919001391241)) (node (lf 12752224443) (lf 15973072929) (lf 12752224443) (lf 12752224443)) (node (lf 104576584825608357357895706) (lf 130855172423750) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3473689)) (node (node (lf 7674638256168252850312) (lf 9298275989428408090648) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 5167947781) (lf 115459526115396) (lf 5167947781) (lf 5167947781)) (node (lf 1597603) (lf 1126030758793658390) (lf 1597603) (lf 1597603)) (lf 3227987)) (node (node (lf 1302559) (lf 9150422816960100646942) (lf 1302559) (lf 1302559)) (node (lf 131405666967751) (lf 738665112927502344) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104933028021) (lf 891802893421166628) (lf 139104933028021) (lf 139104933028021)) (lf 774708755769425936)) (node (node (lf 11879686289) (lf 9298239979323086733370) (lf 11879686289) (lf 11879686289)) (node (lf 65427317907539) (lf 945832893065232396) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372076526007534436538) (lf 1126010965704917060) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 837761900606865448))) (node (node (node (lf 9597722763) (lf 1135023665269669972) (lf 9597722763) (lf 9597722763)) (node (lf 8389107741) (lf 1157560354231730198) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 135255903289462) (lf 6241820701) (lf 6241820701)) (lf 3522847)) (node (node (lf 116560313417880) (lf 6862945485923151052828) (lf 116560313417880) (lf 116560313417880)) (node (lf 99135164195684672269221896) (lf 141303217733706) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846282987) (lf 134148203626522) (lf 16846282987) (lf 16846282987)) (lf 3408225)) (node (node (lf 270353) (lf 9371765736944066543656) (lf 270353) (lf 270353)) (node (lf 8781650092566125297806) (lf 1098953083654275080) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140204444672215) (lf 1125990074984267812) (lf 140204444672215) (lf 140204444672215)) (lf 878296495538143256)) (node (node (lf 16443187381) (lf 9298140914424935563348) (lf 16443187381) (lf 16443187381)) (node (lf 135804116164807) (lf 130851279831052) (lf 135804116164807) (lf 135804116164807)) (node (lf 1720445434923532406) (lf 7748542346939895201862) (lf 1720445434923532406) (lf 1720445434923532406)) (lf 1080958479508570156))) (node (node (node (lf 95118293082253) (lf 1144046259834699888) (lf 95118293082253) (lf 95118293082253)) (node (lf 17114325151) (lf 141304022384666) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 9076536757075279380502) (lf 14967070927) (lf 14967070927)) (lf 3227955)) (node (node (lf 117658348617879) (lf 8043618171436002656284) (lf 117658348617879) (lf 117658348617879)) (node (lf 113813212455051) (lf 630578716367486984) (lf 113813212455051) (lf 113813212455051)) (node (lf 139654084813034) (lf 1098989367538040858) (lf 139654084813034) (lf 139654084813034)) (lf 3277175)) (node (node (lf 98967322140834) (lf 9372080991117006307372) (lf 98967322140834) (lf 98967322140834)) (node (lf 14027448465) (lf 1125974681821478920) (lf 14027448465) (lf 14027448465)) (node (lf 16712130805) (lf 130855171833906) (lf 16712130805) (lf 16712130805)) (lf 819744752848519196)) (node (node (lf 104465954168982) (lf 1157502079175065608) (lf 104465954168982) (lf 104465954168982)) (node (lf 5973401625) (lf 9529868314) (lf 5973401625) (lf 5973401625)) (node (lf 1056895) (lf 1071972173591756874) (lf 1056895) (lf 1056895)) (lf 927841589735833654))))) (node (node (node (node (node (lf 90119) (lf 1080963977066709046) (lf 90119) (lf 90119)) (node (lf 1515577) (lf 1125988426656464904) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 15973072922) (lf 5973286937) (lf 5973286937)) (node (lf 2105597) (lf 1126010965705195594) (lf 2105597) (lf 2105597))) (node (node (lf 918820095555379338) (lf 6715299469142098378768) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1564861) (lf 141298250580004) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 82470620250134) (lf 14967038111) (lf 14967038111)) (lf 3424565)) (node (node (lf 48929945346057) (lf 8043681221830785957916) (lf 48929945346057) (lf 48929945346057)) (node (lf 8043708269824413548682) (lf 7748263089678137262088) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202318730371180) (lf 15972794394) (lf 202318730371180) (lf 202318730371180)) (lf 3449251)) (node (node (lf 2751766537) (lf 8043618185729653817398) (lf 2751766537) (lf 2751766537)) (node (lf 14027399313) (lf 78074721370124) (lf 14027399313) (lf 14027399313)) (node (lf 16712114361) (lf 1098989367538040882) (lf 16712114361) (lf 16712114361)) (lf 927831143905607708))) (node (node (node (lf 4764917767) (lf 918844286085726280) (lf 4764917767) (lf 4764917767)) (node (lf 16711622837) (lf 1157562552583929868) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978123) (lf 135249460641842) (lf 67626206978123) (lf 67626206978123)) (lf 3383707)) (node (node (lf 10035389081661512712200) (lf 5829873772398985314328) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1630403) (lf 141301337702450) (lf 1630403) (lf 1630403)) (node (lf 1777873) (lf 9076689879462610255894) (lf 1777873) (lf 1777873)) (lf 3424585)) (node (node (lf 85232590957989897410068490) (lf 8043555122140730982430) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 114362968260748) (lf 675614714251886600) (lf 114362968260748) (lf 114362968260748)) (node (lf 68727597867061) (lf 1125990074983792676) (lf 68727597867061) (lf 68727597867061)) (lf 3359103)) (node (node (lf 7315234829) (lf 8855355991966666555450) (lf 7315234829) (lf 7315234829)) (node (lf 12544308438262711230546) (lf 738667311950757900) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139105067032763) (lf 945864778902454340) (lf 139105067032763) (lf 139105067032763)) (lf 954852741804097566))) (node (node (node (lf 109961364504713) (lf 954876381639639118) (lf 109961364504713) (lf 109961364504713)) (node (lf 16778772667) (lf 137449759162490) (lf 16778772667) (lf 16778772667)) (node (lf 1126021967331868874) (lf 1107996568537972810) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3326235)) (node (node (lf 3422773267) (lf 6641539521041959993372) (lf 3422773267) (lf 3422773267)) (node (lf 1468220762355195910) (lf 17248927812) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 958533) (lf 891802890870751258) (lf 958533) (lf 958533)) (lf 3391829)) (node (node (lf 105014031999119) (lf 9298077834343338311710) (lf 105014031999119) (lf 105014031999119)) (node (lf 113813078204559) (lf 74771354501128) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117027414004367540) (lf 909817291930681380) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 927831143100301328)) (node (node (lf 32439284441139) (lf 9371900864724097204300) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426780905495) (lf 1125976880844406796) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672658419804) (lf 1126015363751493700) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 981877088682983464))) (node (node (node (lf 42333143965709) (lf 1135024764781297750) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685058221) (lf 108862456250394) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 130851950247958) (lf 6376087639) (lf 6376087639)) (lf 3326247)) (node (node (lf 47832447000599) (lf 9297933718055750565916) (lf 47832447000599) (lf 47832447000599)) (node (lf 13490512009) (lf 141303217799250) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930637) (lf 7248314394) (lf 68727060930637) (lf 68727060930637)) (lf 3539297)) (node (node (lf 1351843) (lf 7527109346167288709164) (lf 1351843) (lf 1351843)) (node (lf 5436465225) (lf 9076689871766028861448) (lf 5436465225) (lf 5436465225)) (node (lf 140204310192311) (lf 108856349327410) (lf 140204310192311) (lf 140204310192311)) (lf 918823944382414872)) (node (node (lf 1499191) (lf 9298239996915272777818) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 82472901754902) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578889951) (lf 945864780647383110) (lf 140204578889951) (lf 140204578889951)) (lf 837768497676632116)))) (node (node (node (node (lf 1335435) (lf 1144021519950659638) (lf 1335435) (lf 1335435)) (node (lf 3825639465) (lf 141296639623180) (lf 3825639465) (lf 3825639465)) (node (lf 16711885015) (lf 90169483493412) (lf 16711885015) (lf 16711885015)) (node (lf 3219847) (lf 1098993765584830546) (lf 3219847) (lf 3219847))) (node (node (lf 113809185431691) (lf 9371648630159615164432) (lf 113809185431691) (lf 113809185431691)) (node (lf 2105535) (lf 141303217422372) (lf 2105535) (lf 2105535)) (node (lf 778333) (lf 891795194289618966) (lf 778333) (lf 778333)) (lf 3375425)) (node (node (lf 10268893321) (lf 9371864809538799108124) (lf 10268893321) (lf 10268893321)) (node (lf 1679437) (lf 9076428662987640897544) (lf 1679437) (lf 1679437)) (node (lf 16175194289) (lf 134156391448602) (lf 16175194289) (lf 16175194289)) (lf 3219847)) (node (node (lf 101716168319113) (lf 9298077847537477845046) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033618231379) (lf 130851414310924) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 130855977238578) (lf 2056315) (lf 2056315)) (lf 1116982328255512604))) (node (node (node (lf 22541129293829) (lf 963880282359513160) (lf 22541129293829) (lf 22541129293829)) (node (lf 9150418326558640242840) (lf 90169483993124) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232909905947) (lf 9530343492) (lf 52232909905947) (lf 52232909905947)) (lf 3440913)) (node (node (lf 97316511015049) (lf 8043492068447412797464) (lf 97316511015049) (lf 97316511015049)) (node (lf 5167980613) (lf 135247849472033) (lf 5167980613) (lf 5167980613)) (node (lf 1712289) (lf 9076707893861119770646) (lf 1712289) (lf 1712289)) (lf 3244363)) (node (node (lf 10478020867438799962124) (lf 8043600158137004769310) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 52232104534087) (lf 9076473698983914684424) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389566517) (lf 90167201792036) (lf 8389566517) (lf 8389566517)) (lf 3473791)) (node (node (lf 846773498580074636) (lf 9371873833230728282170) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443449557) (lf 76970377756684) (lf 16443449557) (lf 16443449557)) (node (lf 138005018534075) (lf 1107994367903711300) (lf 138005018534075) (lf 138005018534075)) (lf 1080953531370700830))) (node (node (node (lf 1138699) (lf 1117005968225271886) (lf 1138699) (lf 1138699)) (node (lf 4094124061) (lf 891795198249058326) (lf 4094124061) (lf 4094124061)) (node (lf 137453652033738) (lf 1098993767329726546) (lf 137453652033738) (lf 137453652033738)) (lf 3473693)) (node (node (lf 14295474329) (lf 7822131141761518780444) (lf 14295474329) (lf 14295474329)) (node (lf 113263121064130) (lf 135247849619489) (lf 113263121064130) (lf 113263121064130)) (node (lf 16712081577) (lf 1125990074983677978) (lf 16712081577) (lf 16712081577)) (lf 3424599)) (node (node (lf 999903581619609750) (lf 8855419026968287068190) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 131406606491847) (lf 1107960283043086344) (lf 131406606491847) (lf 131406606491847)) (node (lf 69827109511255) (lf 9224281854147646013476) (lf 69827109511255) (lf 69827109511255)) (lf 1080953530431176720)) (node (node (lf 1482805) (lf 9372026965513663807564) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 9002902897670079692812) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 137447141638212) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 819749701120606252))) (node (node (node (lf 42334217805837) (lf 1117012565295038554) (lf 42334217805837) (lf 42334217805837)) (node (lf 16980091053) (lf 141301337702426) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 738672806824542230) (lf 6376054863) (lf 6376054863)) (lf 3195179)) (node (node (lf 30238650327047) (lf 8043600157037493141532) (lf 30238650327047) (lf 30238650327047)) (node (lf 1663051) (lf 134151224066156) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 137447141310490) (lf 8389500973) (lf 8389500973)) (lf 3441009)) (node (node (lf 3557105701) (lf 9371864818334892130348) (lf 3557105701) (lf 3557105701)) (node (lf 5436448785) (lf 9002920909869565952008) (lf 5436448785) (lf 5436448785)) (node (lf 1144050111280234678) (lf 15972466738) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 981874339165716504)) (node (node (lf 3691405335) (lf 9372063014101892137072) (lf 3691405335) (lf 3691405335)) (node (lf 9076770979996205891734) (lf 891795199121473558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310388959) (lf 1098987168515063878) (lf 140204310388959) (lf 140204310388959)) (lf 981883685752750132)))) (node (node (node (node (lf 2483101701) (lf 954865386523361338) (lf 2483101701) (lf 2483101701)) (node (lf 8120639529) (lf 141296639819788) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 130852890722340) (lf 14564368537) (lf 14564368537)) (node (lf 3318163) (lf 134156391448684) (lf 3318163) (lf 3318163))) (node (node (lf 927828394321764490) (lf 6862963493724590800912) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2105533) (lf 1157562554194542628) (lf 2105533) (lf 2105533)) (node (lf 761945) (lf 130851950592022) (lf 761945) (lf 761945)) (lf 3506497)) (node (node (lf 119309428007063) (lf 9298140883638609985564) (lf 119309428007063) (lf 119309428007063)) (node (lf 59929625469003) (lf 78074452787208) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846332147) (lf 1126035154961088538) (lf 16846332147) (lf 16846332147)) (lf 3342715)) (node (node (lf 12416524425) (lf 9150566945342316298294) (lf 12416524425) (lf 12416524425)) (node (lf 120410953392339) (lf 76970377560076) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827243499579) (lf 134148204101682) (lf 69827243499579) (lf 69827243499579)) (lf 774708756708950046))) (node (node (node (lf 40133852274697) (lf 1144024267454660680) (lf 40133852274697) (lf 40133852274697)) (node (lf 8254873651) (lf 115459526606930) (lf 8254873651) (lf 8254873651)) (node (lf 50033349713947) (lf 137448483930180) (lf 50033349713947) (lf 50033349713947)) (lf 3375385)) (node (node (lf 6493974569610265067656) (lf 8043618169236979400728) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4899512325) (lf 108862456250436) (lf 4899512325) (lf 4899512325)) (node (lf 1925283) (lf 1107967979624955926) (lf 1925283) (lf 1925283)) (lf 3359055)) (node (node (lf 10478164998020239958028) (lf 7896044219945569435678) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 114912858300615) (lf 945830694041632776) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664576181) (lf 1125990074983940132) (lf 139104664576181) (lf 139104664576181)) (lf 734172510832263184)) (node (node (lf 103365704188044) (lf 9150566947541339553850) (lf 103365704188044) (lf 103365704188044)) (node (lf 65426915254355) (lf 1098955282677383180) (lf 65426915254355) (lf 65426915254355)) (node (lf 9372081034555501002938) (lf 130855440302148) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 774711505823563816))) (node (node (node (lf 221195) (lf 981901277938794580) (lf 221195) (lf 221195)) (node (lf 8389107765) (lf 1157559254720086038) (lf 8389107765) (lf 8389107765)) (node (lf 6241869853) (lf 134149948997740) (lf 6241869853) (lf 6241869853)) (lf 3408159)) (node (node (lf 14228357272) (lf 9150296715071022415900) (lf 14228357272) (lf 14228357272)) (node (lf 44535120453701) (lf 141300532609094) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644964520) (lf 115454224252954) (lf 16644964520) (lf 16644964520)) (lf 3391835)) (node (node (lf 270367) (lf 9150666011339979096094) (lf 270367) (lf 270367)) (node (lf 8781650092566125297862) (lf 945830694041976840) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1684415537923153974) (lf 130852890443812) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 734173610880778264)) (node (node (lf 11363716799950966136882) (lf 9298140911126400680014) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311441649815) (lf 945832894810177548) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754468896956) (lf 1108019656671526980) (lf 140754468896956) (lf 140754468896956)) (lf 927836092177694764))) (node (node (node (lf 112709673787531) (lf 1117024659922944112) (lf 112709673787531) (lf 112709673787531)) (node (lf 17114325179) (lf 141303619682330) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 738672809508896790) (lf 6375989279) (lf 6375989279)) (lf 3326251)) (node (node (lf 118209782161559) (lf 7600896313666168111132) (lf 118209782161559) (lf 118209782161559)) (node (lf 1486237360290619402) (lf 141304022384748) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 140203907735759) (lf 1126008766681628698) (lf 140203907735759) (lf 140203907735759)) (lf 3539313)) (node (node (lf 3557072901) (lf 9150666019036560490540) (lf 3557072901) (lf 3557072901)) (node (lf 14027448525) (lf 130851011395592) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445950812216) (lf 909835981346619442) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 756694358065217564)) (node (node (lf 11437512781245968695318) (lf 17247862817) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 5973401685) (lf 130851951198230) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099197104318) (lf 9224471024023693590598) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 837769597188259894)))) (node (node (node (node (lf 4630814725) (lf 1080966176089964602) (lf 4630814725) (lf 4630814725)) (node (lf 12416639129) (lf 945844441829752844) (lf 12416639129) (lf 12416639129)) (node (lf 1794139) (lf 108861181182002) (lf 1794139) (lf 1794139)) (lf 3449251)) (node (node (lf 1187857) (lf 8043618164838932889616) (lf 1187857) (lf 1187857)) (node (lf 1450145) (lf 17247535154) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 7453376400973216923670) (lf 1827033) (lf 1827033)) (lf 3211591)) (node (node (lf 50029859676187) (lf 6862945487022662680606) (lf 50029859676187) (lf 50029859676187)) (node (lf 59928551661581) (lf 1107963582786486280) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315731) (lf 90167201644580) (lf 16846315731) (lf 16846315731)) (lf 3441021)) (node (node (lf 1417261) (lf 9372062982216054931510) (lf 1417261) (lf 1417261)) (node (lf 1089990970954113218) (lf 1098955282677186572) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204713140459) (lf 1108019656671526962) (lf 140204713140459) (lf 140204713140459)) (lf 878304192522305566))) (node (node (node (lf 110511187435657) (lf 1080976071694614604) (lf 110511187435657) (lf 110511187435657)) (node (lf 137451705696443) (lf 17248927886) (lf 137451705696443) (lf 137451705696443)) (node (lf 122610245066955) (lf 1107994369514717254) (lf 122610245066955) (lf 122610245066955)) (lf 3490073)) (node (node (lf 7674638256168252833928) (lf 9372062965723380514840) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 5704818693) (lf 141301337702468) (lf 5704818693) (lf 5704818693)) (node (lf 133056612024482) (lf 9076897045045469675542) (lf 133056612024482) (lf 133056612024482)) (lf 3277139)) (node (node (lf 52228882915351) (lf 9297996769550045495326) (lf 52228882915351) (lf 52228882915351)) (node (lf 114912858267791) (lf 1071946880394756104) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641074869) (lf 1071965573971755044) (lf 136905641074869) (lf 136905641074869)) (lf 819744752043212816)) (node (node (lf 16174686381) (lf 9372026955618059157562) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003847) (lf 76973062258700) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 115455969345604) (lf 2072701) (lf 2072701)) (lf 900812295390167080))) (node (node (node (lf 13624254603) (lf 1144030864524427348) (lf 13624254603) (lf 13624254603)) (node (lf 12685107381) (lf 1125988427595989014) (lf 12685107381) (lf 12685107381)) (node (lf 8389369933) (lf 137454926545018) (lf 8389369933) (lf 8389369933)) (lf 3211559)) (node (node (lf 1237015) (lf 8043537106642709839900) (lf 1237015) (lf 1237015)) (node (lf 12101460473106039095304) (lf 1157559258209747018) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040943819) (lf 135247849472026) (lf 16040943819) (lf 16040943819)) (lf 3440993)) (node (node (lf 1319071) (lf 8043618178033072422952) (lf 1319071) (lf 1319071)) (node (lf 8781650092566125265038) (lf 1107960283043233800) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140204444672183) (lf 1099009161968910372) (lf 140204444672183) (lf 140204444672183)) (lf 819744752580083736)) (node (node (lf 12685058213) (lf 9371927890719907987540) (lf 12685058213) (lf 12685058213)) (node (lf 118211661586583) (lf 1107962482066817036) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093889002893577470046) (lf 909835983628353606) (lf 14093889002893577470046) (lf 14093889002893577470046)) (lf 1116987276527599660))) (node (node (node (lf 112710479126669) (lf 1135043456478969976) (lf 112710479126669) (lf 112710479126669)) (node (lf 1144019321196298398) (lf 90170758414372) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 17114587355) (lf 82467935895574) (lf 17114587355) (lf 17114587355)) (lf 3277107)) (node (node (lf 117659959230615) (lf 8855274910680699322396) (lf 117659959230615) (lf 117659959230615)) (node (lf 129207314784459) (lf 6051162634893771505672) (lf 129207314784459) (lf 129207314784459)) (node (lf 131957436268750) (lf 115455969345562) (lf 131957436268750) (lf 131957436268750)) (lf 3342711)) (node (node (lf 98967590576290) (lf 9371765743541136310324) (lf 98967590576290) (lf 98967590576290)) (node (lf 14027432137) (lf 1099009160089862152) (lf 14027432137) (lf 14027432137)) (node (lf 136905775554777) (lf 1107994367903711282) (lf 136905775554777) (lf 136905775554777)) (lf 837759151358033948)) (node (node (lf 135252682408119) (lf 88519813054472) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973385289) (lf 9530015770) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 9076743951245441122378) (lf 1056893) (lf 1056893)) (lf 954863187500105782))))))
set_option maxRecDepth 524288 in
private def p25637 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x275427281a90cf319e454646358c4a18d233cc4cb1589142e15081a90c0a181c4ea860b139e0a5c0dc896f09d23b920d4c9910dde018c0b486050c12274c30389d50c16273c2fd8685138210141b881a912de05e44c1852704ae084c2bd8ecd0e0506a6274825b0352142c73b86788d0b1bbc03181690c0a181c4ea860b139e1a140158041114205741ba80a70c5a187433c897f130605e44b784e904b606a24bfc6050d0a0104450860913a6181c4ea852712fd1a1637786050c12274c30389d50d0a149c2928983138e05e4069890f895a0a8c150808d0116017405e46858dde018c0b486090c0a274c30389d5095a0a8c1508685114202f402e8993121e022c231825d02f2260c10981591d35264e3778605108a181c4ea860b139e01f44b784e90cee2bc2342c6050c0e275430589cf0d0a05e44b784e903c62bc2342c60b0c0a273c1ba815d0dde018c0b4860913a6181c4ea898304ae084c342497f8c1218144e982130c0e275412b860b139e0dd40ae86ef00c605a4342c1d90d0a187431680a292cb12b415182a1008202fa377c6090c0a274c30389d50c16273c4b2898312fe26440bc86ef12de243c2748af101a614944e349918c16182426b497f8c0a25940f189828ddf18144b289830c0e275430589cf095a0a8c1508179032625bc05f86ef11412596304860513a6181c4ea829d051e073c293896515e215145548515113a2bca4b2c6050c0e275430584e5139d22760ff81f10105203e325871d0c711bc631086f08e0b0a8414b81b08ddf04a40cf84e900ca023451146a98c16182426b804309a91a9e38486f30d5119b635387070ddd141e312866c81072b6c302880f1322020c01584ad05460a8438280bf0a0e2272382c7050c0a182c4ce86071342203c4c884e700ba28ea407c605101a203c2568323065223c602f80128e0b1814406880f0025141e302860b133a181c4d084e705420a5c5118069036a2592041c6050c16267430389a1095a141c27484e712ca264419480630102020c44e88f102ba118c12e87050c5a18743258136916b01ec009470580c6020444e815d1ded141e3028609133e181c4d085fb140a141c377861f0e0a265445a89930a4a2576200857a916b1814304899f140a265428386ef0c3e19a4562897f081222d4021895d099606224cac2170432257402188b492ff281430285070dde187c382863b13ee18244cf8607134217ec2bd85790a4e26544bf810b1ddd141e302860b133a17ec283499581be153430284a909460b9c56b83f1078e265277bc375014d3bd61ba850a9de71c0c778c71d0e353bbe06888b49ddb1464721469d8db21a72775c6870e0e1c7a320c6250c813ba60bc84d69dcf12cc76d4ee59446068c5464ee3846e3b860658e4c9cd70e5435fc00d0d7e1ba430946678cce39ac1634edf87be3b5276ec43507253b6e304860703c6151276cc605091212c2473ced904a209344734ed991c2096c4814ed79d5a1a4a76ac2a705a53b4e14784a302a13abe24e8eaf0dbd3aae24e8eab07513b3e24e8ecf0bbd3b4624e8e7f1d9f1c9c36d4ec182c23b02766c61d0d0a0762765c2851d5e1a4a764c16104c609cc152439987321122763c517097d3b1612f823c9d871a7c1634ec188fa12c250dca1914360a9275fc69105093af61a784b087330e641cd851f08993a9675282849d77059c0cc4eb98a2a15aa0a6c15f02993ade15380129d6b146c2b448bf8bfa180445f4eb3846e0732758c6250dcd3abe2bc8ead8c3e1c12755c6dd0d8f1c7436346e38c461b8c24e4079827601e40094ea9893e0d62753c2090aaa0a1473f8ea58d1e1c9e39487269d47104c06c4d559aaa10dc6a74ea1950e2a0c1524a9782f206ba54aca95152e0a9274fc1631cb612a41524e9d82f206c274dc13703b2193474cc7070d0d3a5e28d84be9d2b088c06a4e93850e0a2c0d84e91837606c2747c37f06453a362f684fc9d1735b42608d709d1309cc11e4e8789ba12fa742c6e90ce538e61798e390339046e0b1841b0235396e0b1811a8cbf396c32f4e838d5e1af273ec25d1cf9178e2fe84710bc53a062f2856e859b0a9c1664e7f8bfa178a73ec5ff08c60a1409b86911cf71c743254e798c06142414286f10de61a5273bc71d0dd91c4635e86fb8df61c4273ac01105a51b2e39486ca9ce71bac35bc7290d6d39c671c8e3a8cef078c0bf461b8c3619da737c6750c2f003430ac6170c2939b630d86669cd7186c3524e699c6a399e26e860b0c0a13f2732c3951cc739741644e618c16181427d4e5f877e0b2470f8e5d8d3e396e38786ba8d5f1bec3574e5983e2073272bc1f1077e393272ac1cb1c960e4a360c6d90d81394e37486be9ca300a40c14e4f847a16d2726c395039a392e36086d90d01183e0c1865f0c1e19ec0e64e499c4219ea723c1ef14b939160ea81ca9c87182430383ad0a853906374867e9c7f0bd471ec00d0d5e1bec3084e3b80b60bd271cc6750d671b643594e3780b20bda71acac715d938ce17b82c91c4e1ab2563c4c3158d38c6304860507ba15a2717c235039938b602e80a901312b6e305860909a92aee56d84c3157538ae147829704792a3e0d28a8e9c5301740094e278e1e1a7a338c6fb0ce12b765398add086e2b9a712c4b509660f7c1cf4e2389d613cc4f34e218e1e197a70fc0c90729) (q (ReplayFast.packedGroup 6 0x228c45d80e10352019c4fe803512c201e45128527130a15942d7c685144515961508297152d038625689f701c20c9a192c6050c1600ac30e89e10b5e22ec30389f108c60974192860913de10242b2461f94d60c6450745af864a038430386050c1627c412e846302b227dc30489ef0bf612b415082970e5203444c281330c9a194430f86230d0e1c8c55885cf02d206e4568432581c21a4406f89f70c16181425684a305460a3c0a78959023a047c4df89e9089a11242d885af0e3622ec3948e43144a2b3456f8325062a06a230ec0e10d22037c30386050c1627c412e84630c1227bc2fd84a305460a3c29284010c3a053c4ac811f13d21134224858f071a172c38f861f10f9187630286090c1627bc200860713e21494070825d08c605644fb85fb095a04cc32686510c3e188c36487230752173c19281a900f20c7c512456582b20864086880f0265142e14b828f047d0386177860b0c0a03844f486050c160a3c251869101be0a8c0a7895908da047c30389f104ba118c0ac82970266192431386d5087a163c2ca8a0481c3181430589f7095a142c07088bb0e5229dc194807881c3142c302860b051e128c34880df0546053c4ac860713e218244f784a901ca038c4f1808301c218744f0839708960fb427085650b69187610c840904ba118c0ac85fb053a0a3c29281330c96187410040e18d221814305828f0946037c151814f12b2038c07280e10c1227bc204850b083e181c4f8825d08c605641188a570e36278429281330c9a298c30f8e4d10fb1b241d3450b8c0a182c14784a30d22037c151814f12b20a5c09f811d137e21f44f0850b0b1e090a43ec6050c160a3c251869101be0a8c0a78959023a26fc52b871b11761ca443e8061060201e4521487d8c0a182c43d887d00251c6e302860b051e128c34880df0546053c4ac887b10fa12a407280e313c6020c1cb897907d91be612e84630b963bcc2bb461d8c3a153438185768a17181c302860b13e20974231815913ee18244f785fb095a0a8c15085250802172c38d871f0e46187430f86230c721b743648651093a0ea437c831b0a160be44ed836b06ce228c4e180bf12ca00fc01589611176085c0864a57852e0a3c270824292f3159425f469193ee12b419481a912f21a4430e864b14ad25e64fb860b0c0a0a8414b806f036a25e2568c3270d0a06a2558c5270426076252bc6050c16181c4f8825d1327118c4aec159026d1a46302860b02b218244f786390d2222ec204821902111a46302860b15622614381860913de181c14e828f0d221ca40688a5713c210044ae820d0106080428a854292bb0a743948a57051e1814304860b13de17ec2bb854d0402020c77689928d231814304860b13de25744f1865702b21a44106808301e6256423981448d23181430586910c0e27c412e81590bf60a124aec6050c162ac44c287030c1227bc2fd80f70106083439480d112ba2782558c6910c0e181430589f104ba056430489ef0bf6084c1424aa382b6118c37c466b8de619aa546c6090c0a3ae24c9c6050c12182c4f784a9094629741f689928d270a1408586930c771c1c31d4a818d260a1250bc2a300ba3b4a502c241137d27de302860b10fa21ec00986070c0a182c4f884a3052e0a3c02e805f1cd2090c2268a49137e16544f449f39dae0a124e3c15b021a029c31d87070c5d1ca630386050c1627c430489ef0a4a149c4f080d113091a26394868892df018c194490f8e1618fe372863e90d7018400946f984ba04da375c6550db518c631d87070dbd188631086308cf31bac32ac7290ca9152e38786f880f301e430386090a96078c33c860700f218242a581e312de06a203cc1a90c16181c30284a909460e841d68079054e21f444284e715ae2b94554889d07d22bcc1df886a913b032c30486070c0a14542b4856b0a8a0ecc0f381cf0a730e4472581c883af3bac0eb4079938e0eb444e81a905460a5c4e9808313e612ec28a8539133e1a14487810f00f20352487c4a909460fb448786ee93e7271c4e98edb13e61824302856a93e706a44b7899e93a71824302829d051e07f40ff851507ce15a24e3c3ad0352182c30486070c0a271c28a856b0a8a135c0f381cf03c60614382868515ae2b9455480290306032c4e7c6631c8207224e3c89d075a06a425484a3053a0a3c1f481ff01062704377890f133d270608780fe932b064c0be490f8c161824302899480eb01d4009489d913a228625484ad05da2b6a44ec6090c0e0a7414782a7138e228448785450a2a2274568496f8e0a1a12487c29d054222845628297051e078c2628ea08d0b182c30386050d0a25bc4f848a18352182430389cf0a8a260c0f18705121e2704150829703721a1445049cf8a2a130c4cf49c78352182430384a315522a7c18f8313138e132c50b8aa3075a2a0402f81e31dce151418585170895271e30486070946150c25985170a322aa418f8313142e2a8c02f844b061527062658a8c933f2aa4579829d051e22720bec16702f92676568831315c126564c884e713de264e2a989e293231824303860513e6154c4f249838c12181c2a2897f81a6150a4b7c4eb12f9228630386050c1627c425682a305420a5c05f81b9114a25f403484eb14451a1630586050d091bbe7238ab08d0b139c27989788353182c30289cf0c0e) (ReplayFast.packedGroup 6 0x1cb24f3c029058d279619a86b90db9278e207858c93c307fc10f80fc85e70ecc76a832b05ee0bcc21b831319d1276e0c2817a93b3185c34081c893af1bc428449d58a2e13742de85bb0bda174415249c9883a0362381c7031de2172a4e1c027058d26fe1d081cf0a8d26ee1df83c318e126be195855b0bb2140a4d6c3b3134b0cac76a4979886e0b3c168832b076624a617b8e830dc1226e21b86e11d0638ea38ec26f0bad1b96065805b0dc91c6611a89988e0f08d40e5819d0df3073c0cf817e8dcf137415386e68de725e416346e992521832373c1671d8d1b9621b823505ee073434186b48dc310dc70f46df8bfe1be22d7c15b0b5d1b660ac8e7c8d37100c44d465d8c02197216ec36d05b919460ad86508d1b17fc38c457b8c0215ea2bcc6010af104d60ac813482670564099412f82b204ba2efc5fd0bbd17862fe85e08bbb17f42ee40a182ba02822bbc6010aed17262ff85c8814f057405340a382ba028a086c15b021904260ad81088217056c08545cb8bfe172a2e7c5ff0b9d171e2ff85c68b9b17fc2e646538d36194a32dc6e50cb50036346800c8d071a3434146478d1a191a322c6d90c8918a636c86288d731bcc35c46cf8e0e1b3a345c7070d151b5e38e86d68c871ba4321449d8dce127236ec6e109391b6e36f849c8d2f1b7424e46958db61272142c6970509186634a8284801b1864006460d8c1a00320a0c1570281050e0ab8142814b0574052414582ae0512407c607101d223e0b2888e8c67095c319407982ba01e24d0c6031de902fe0b280be8173059405c40b782ca02da05ec165017902ee0b280ba8277058409d430985520c220a9c15f02a5053e0af814e8a27182c289439b85560e6a168c2a705a10b3e15382ce873b0aac1ce439f85560e7a182c2a906090c36154830c860f0aa4183430b85520c2a2ebc6070bad17e630285f88b1b18242c6417b82ce05ea0bfc16702fd05460af81508bef18142fb45f58c0a17d22f9c6050be5175630385d48ba7181c2e9487d82ca21f2334c7070cd126660e6867f03391a66142849d1d621a62347c68f05092646142869b0d3119fe742867e93130174054808885a70a9c1a982d2930b02a404a4983877e10d44c1800700120bdc741839493070efc21a8983001639924c1c3bf086a38ca1b0c0cb1cad0d6e1b084a106b5189e014862692fb032c1c848e98a3e12fa309c613001923861188ee091b7236c47486070c0a23824bcce270cf525d621c8392920b10e470f46118c220032368c6b90de61b4237ec6e90df91c4e3748712810724144748607010624142c9899892cb182c30380e113ce164c4da49619c7a0bda4adc07709ca03824acc05908760bda30ac00d0c2a19924aac1a3033925061e080270e1f0b2434fc00d0d3e1c3c30649298e1e3b0a377c6ef03e207d4525491d83e22a9a48dc3b30591246657981f1155124163038083130e16444c448e98b2e165403b48e191b627642c989d691b7181c30289ab135e16444d648c18c0e06a44d48591134922ee02d8e38912f23840338896916b0c640d388a2914b289c18c8af6914739c40ce48a181920e4a44ec9cb139213a44b5489b82b2085408645358a6a12fa447c1bd0175221624283e890fb0e240e280bc901f09c42ea472986fe12c2284c6030a111c6e30382270a7a163238cc25d0b991bae32a87188dab128419346c9881a120c1bc84b08d53133426780488d0f055c1b28667893a1bac0a242dd87fe0ab416e465187fa0394084413782b2096403281368c6717fc22d85310b9d18c628c82ab075a0e722d7c219081212743188108831702bc0c58048854700f404a4077854601dc02e86070c0a220c4428012854712b419486070c0a0a8c150829713aa06d44be85af00de04ec48e46278cce060a03bc0771486131c51a46238a3a38c2180c6f502631b94319407986ea028a03bceed0ca2189c18086070c0a12a4251829d051e01dc28a86a907d207fc46089a11382188a03bc6070c0a221403c868700c6220c25180131306017c50b8077123a11244ad88a5026227aa328c62706022282313c6270d0e01e2313c0790c0e18144418885116904c6070837502ba17ec22b811f0262194437286f50a110c06180862700be01e4348c4ad0645189e75b80e10c0e181444187e313a613a431345af8b5e06a2343c4ad0651188e30386051322188c4f246858a2a22741d085428cbb056c10c84090212243c2bd464d8e46192e37286508c4b145425f462381ce2972180ce2b060115962b28919120a048c46d45658c96250408f89ba86070a9c25f430186020a9c302856506062094009456586020a9c30386050a2e16d425b801286070c0c11d823515650c96312865c860729f411b8a6286030c04030832486030a5c151813b095a0a8405d8623064a159418082fd0606398451d8297054604ec07086070c0a193448e84e911d119361518ed3095a0a8405d80e10c0e181432684e9114a0194505464d8c0a24a44ba811f14e515960d486850ac9192e090811d12a9189e546899e8c470a5c15081b48c3b08ec0ce45658c0a0a8414b8a23036a1594447806f11351596033806911d10c96256832700f1038614b89f70546181430580e10276246a070c9f70c0e181430589f10c1227bc25682a305420a7414b828f0d22037c19280bf1d3e))) (q (ReplayFast.packedGroup 6 0x1024b5c6070c0a0a5c147896a92e7062c5734971896e12ec727496d889225ae11e85b68e0b0a5c09d808301be1c1402e8a488e0b23840418041054e181c009870502ce2a543f0495b8152011a48ec4c315a9246606f84a3051e053a470c50b00820a9c30586090c0a0a7414780130e0a12ec0fe856b0dde1f3c27488069183192c099470580820a9c00981670e09227609a80790c9f1884327468592b6142e0418e6915ed111e3058607088e25ac4b984e712e1111e0cf860b0c0e388c44e40838d0a020c26184c1159906a610c84090af21424378870881071a14776804113a62a3425683230b1e2aec30384a3088e020c21a896d15d606a448e8591131d020e02089d3151a12b41918abb0a1623040418313133a07c454f450b8b1e142a342c58f00822aec30484a31312111c572843513ba2aa44e9868515e624644cf89970106153c47049dd95762b9421a858f0946111c56286070c0a12a457883b1074a277c4ee85930a1626c24c4cac5098e3bb457846858c12181c342496d95ca0c4c55f48998df61672280c6fb0ce20674279859c80831404020860b0c12135425684a91ce2135a280c60b0c0a12b425183590a0228fa020c297054206c455d860b0c1212b414e84d700820664015832313120c64509889912da0c061ba850906020292020c60b0c120a8414e84d709aa01040cc4e7183260bb2730c0c303de0722571c3e703fd288e4dc811d122d286e1ef839e93972b8c57b48c18c0e06a44e5859311812276305860711390c66150829d052e0a3c511831914360c4c511cac5062a288a03bc0e109ce01da496c937125a039c45649a989d613a44d44e57806e271a57cc1b101092b9e57c862315cd39562e2869892f301644bc4e4d89ba13f254ac2a1053a0a5c1478af7034a2a52723c05d0369284e77281a5034e284a721c29700ba04ea571cae306262b5271ec325093938e614e828f040138ce3598e3a9c63032c72a43b7830a0eda6d5cef10d2d2ca64d0830100f10bf617e80129573014c4cc4ab58de21cba559c053046e266254ec13b04d2036254cc263027529be13681b4928f251c08e890c94af00840128b289477087c0ff4a218ae2156250fc17b02fa067c0e789e893cb12241ab42f381960bca197c5cb1de23afa10bce6f0339062e0c58217065d0cb60c982e715a205ec16781bf142d062e202821700b6130c674832d005200846188dab03162d6a4edc2750479085e10b851f055610140b38e86935f07cc06181cc9253053c04e489b83c605f2383ca770b691a8e5108a1f054919de5378a6d054913c619a842d9ce614221dec1670ced0bce0f881c8846712bc0b081650646021a10bc21705e6101411984c31ad600a402d832d19c90ede0e7817c865b07c453580c7046a19ec4cc8e21033e276c0c142338986369a10bc2f304660cb410b832f898635ba10bc3bf080a163c0f884c3098237443518517042e1aec1db42178052389c710854b05920cbc10b43b783e2032c01483bf07220e541d0842d076e073c0e4867b1c42152c10b43b782fa151c0c285710306156437e8662865b130c6d54233880a163c26e84c309820edc1de83bf0986016c54e8a9919a21b84494889b0d761af4195832f065a0c6418b84f11c4e26bc338819d13ce07b41198a5714750ef601483bf019607c435189af0cf61aec0e4897d072a073c22883ff085a05f41d481850d8a060c39386630bc21bf42ad43b789861014179805b156a2ae4670843701922acc71882f5062e0c441db86e10d7a1b0c33886830e0e359a1dbc3b7077a2792559cab31acd38c626182f7086e338270fc5c508aa1a62570c19f02f52b7e012818295b70efc4f342f385e62b6c2618dc095b7101437384c30d5b13046e142f3880a016c56d84c3098230c46e88adf03162d6c35682f3113633a2356c0210d5a38840f1817d030a060c0f88d6e83170b9c568818b0a260dec1674adf854e059c18c8e2917812b6e20286e7098613046198d7106a607c476a8ceb076610dc11a8ee095af3a942f041db89fe071404c41918322076c0be4ad183260b9c26c4ab38d6a186c3588e411563031c3834aa787be3b7c168837905a228d41728440952f39043094a878b662a0e13285d694ef09ac2eb4a63844216324f7ca63010d27a60ce87198cfe072a202c4c50e3227ba10bc0290306156c2ac84050bc2085c4f447198986130402d8a771a6634640f88631083e38ec66284f1018e1c6253bc6b11c8234645358cc493df130c26289ee840b2004101c2050512080a535c0c7046a39624d7c029135d298e13681b094bb0b841728441146a0f6c25849ef93de34b252bc2db0d31290e0f88b269477290c51d8b349497136426a822b0b19290e5218e2d172e08d45d74a4397fe08d460e4a3b846a2d1a220c441096128d628f839e83bb07742a34a25898a331250bc37b0a25282e7418392940b09c42dd4929886e24a24fbc6bf072127be4f784c50b73130c69845b78b7212cc2db49ef93de13144fb84c507660efc2618a83150e34a41688ed506f20b9475e49fd898634624fbc4c309e2226c66249f1865604f404e49ef898a016c2618cc5019234640f8871893d7130c60749af9c4e152c4d782c88d4707c406589e70c4e1a8c7208e530dfa07244be83950ab61564107842d0bc210044f4c57b1d5a) (q (ReplayFast.packedGroup 6 0x23b447d80e304160ff41e58a510d96170c34748af82be058449e4523820e0a542c785d502be058429188af127b048c090859511b122be2c784a5051a17d42a685f702ca058448088af115a047c445837506d623fc27b88f6915f22bc454490182be058449e811f120101de0af816100ed22b60b2815f11220dd41b5893b09ee24d2454c15f02c2058c454811f115922be219842b0b2305542c845238b1e129414681070bea15342fb82950baa08ec29148ab823a118c4a9470982be05840b188af023a22aa2c8c60104321024757452382ca057c0aa816102c624e444f89b911fa22dc4db85ff08c6086420485790e121c2c37883f3136a13dc4d5847706d61b8a083c2950b1e17540af81610aca041c2c8816111fa0a542c785d51372118c12e815f127211e40b188b702ca227c2fe8155151a26443868a8f136a148c4db84cd13460dcc20386988a470a542c785d51372058c45b84090a4615ea547c15513221bdc0b283f3113d2a360af893908f2058c45b8165113e17f40aa82150432257c4db84cf136a0dd4269850913461bd420386e2951702943108618820f057c0b085970b26041a2c8c15f02c2164403bc077127d2a264b1829c94ff11ec1f54a7d955e07545484a798bea14dc2fc4a7381f2121c0a74a71809602f252ec0cb1cd5294e02b800c949b00a40064a4985a20de476a4a3f86160ddc18648b580a622d2513c1b30fa9284e24685f48e0b09cc0bf870502f9283e26f830c8e230e4c388859c940711f418549ed82ca058404349df8536057c146816301f62b8c07e49dd82ce05940b08295053e2be24eaca4d098629424e9c4c709862bba4e8caad098e2a6a4e6c3c103de3b824e5c16502be025a4decae9098e2af24d4c16502be0d1c04b49a78996130c545499f80ae267653284c314e1266e2be8544932f132c544498f8266050432a8648931318ec540497b88f2050a4bbc25d0b9525d654b81cc92d711ec4b541b785ce0b3a0d9c1b3052606da4b9c04b008a10341c3829c87e70dd428443ef87e6127c1f7496d843215da4b3c48d02a52596064897492c7104c20582d0835706ac0d6824692af01841a38308928f137c1a68308928b0f041c84927870e1362492c27d091a0542491c527191524762db85bd0a2e175a48cc27b0be9242e1678ed50e5311ec39448e39b56172a0c7c18f02f9191e32386b491c305ec133817c91b710d41ca48bd891217da452c47d09060e7a435c44514691ca620682fe8e0b087434846ef84f203e424381528d93122c24685028d2306ec13082468d0b1b0c1c84623899629fa30ac4870299182e241829c8c1317942b44607888a0c2a302c1ef018618540c145fb80c2138418545b18ac2298a1f6c40b072e0fb229bc4dd1d8d142e1f0851d07351396231806f09e604d432685cc8967084c29385768963121413d85670be912b60b38012895309bc2ea44a3881a106c07f44478a2611062ea84dd085b3b1c2eb435d87ce3b52199c53704d612fc26e85d4863332141d28c7e8083010452e431780822a9a189c04113a90c46020844085ff010439442fb80821b22152c0411d810a860208ec8853b0104258424780820a92122c245050e091a14bc11512b5010673480410966182c30284fd1c690a3e20f832b0619041e511895280ef047c48140418082182c302807709be13f2041c2a910d501de576807700820aa4303860505420a5c147823f0106041c25f816703621f443f185930fc1080677481b0820f010426f8ac681c32ad428440838082182c303808309be2aac11b80e1137a26a417d82ff11b626e423486070c1626f41b4804105de10b419940e18082182c27484f301c2269c2c882ff12c9020e02082a90c16181425f816709fa2a3a03bc91d15ed010637786070c0a0a5c147897100820a9c55d80130106017418c8041054e004c0418107097e399c150829700ba06d4721850b0d2201dc1008edf1c4a024c2d8862314e5080602082a70026020c73382a1052e01740da850b0d22128c2248add088d041e303860509460a5c14789888107399c0208077095a128c1ae8edf051e181c302829712d901de03b8e6714a501de06f8685040201dc3048607114a0a8414b850b09ca182c4f684eb12f606d4733805d147d01de28584e504020104305860905420a5c27384f312ee06c456880df040213942858abb062612a414e8e5b0e0a280c0ad80df0c12080430584e50a16139c55d8317062201dc04185fb020e24644ab80e31172266c2a68e38917311e476748a589ca020c4e547058c16182430388b909ce22f2272c4ad064608043058609139a142c30384e513a11bbe28580831239080606f82010d0b010415386090c0e181414e828f11c2004c25d81fd101615ac37743278e4e1782100c70512321a1406f8973114a0a8414b81b5095a0c9c2858abb0c0e18142518e2b0b6e112410083190c47182c303861f0c4626a44d346238c16181c4a384e9128a0474485461f92ce238c08e89248403010431182a1052e06d425683270a160a741478a790c3e283c2a881a70402258a452c083144e2aec45284a3089a29f425683270a160a8414b828f036a090c22381a7118a048c4b348c5918a249c09089229313147c4b6497380ba39a40418a4892d70e5c224470589461c144b58449071a399c55d850b12e6) (ReplayFast.packedGroup 6 0x37429085d700ee1a34273893312de2a8a100c15f02c2232412e820100c6264a100c4af065103760af816111920a540b18977127e03742eb409b80f2058414a816304b2175c04d80dd1201026e0b08079023e0804236815f013615942fe829504b2175c29085d5123a13844548219081205940b0888b11fe0dd40aa84af0af61c2c3718453064623d212cc16502c201e408f888b040223fc1ba815f013615942fe846d1152041c0aa80770b6e115457a82591202086420486990dc61714385857a84b305940b0888b0d12281c01b803511e6134c46e40e181c21782100c15f02c2026c2b285fd02ca01e408f888b0f021dfc23688a9020e12bc14f81630a2604ac2f080770b6e1cb43998af51d5a080448084cf099a170c46e420182aa0864204857b0b8a264204dc16502c201e408f888b0f021dfc236810709560a6c0af8155095e0a7c10088ff0a2613dc27a812b11ee026c12c807706d628e452385ff0bca14dc522858d148224042b985751ca908060b08079023e1e043bf88a9020e12ac252829b02be0a340b1842d04022404462871b11da04040718a5f0bca1c32100c16502c2047c44583750c0611b44548155081208040b087810efe11540958902885b01e408f8161094a0a342fc85f70a9a10b4480844108aa240c2cf8258888301e4454816502c2047c445837508da1642216c4a5051a17e40b28161023e222c1ba86030f021dfc23688a902be055414a8163118a1c6c476810111f6038c1058a5107fa15f42eb8a551c3e01da12cc1610f021dfc14a845508a2240c47c85350bad080637181b98dea142203cc161040223f40af8939103a206c257829f00f226d4289812b144609742318163116e06e44db8409043210b4083815504b2159423c8ad684b312bc14f851302ca227c0af893902aa13dc4d5847706d61a6209fc4790bc104b6381857a82570a54220407982c6080445b81b9136e102410c842d02c223f40b2889f02be24e40aa8295053e0dd403c825504b204ac4c08969138e00d474e895e80f304fc1ba8699050a04b40988078827f04fc248c2850c7e04220dcc42d0402206c40e8163116e058447e8165113e057c49c810709560a6c0aa82950e1206e410a820b0422257c4c38981099e23144da856506ea11e424885d70b1a134c511854d1346118c20388b88923058c45b816111fa057c49c81550a4214fc29e89b11446117420188e2885b080440d881d02be24e40838161052a17f42ff89f90aca288c2cf842c837308043848163116e058447e8165113e057c49c810702aa0a5414f82851d7e2a04098863f09323bc433489a30a46257c01a869b136212442eb8a23099a118c3468189136a05a41ba84e9014e25a403181b88a470804291870982c2080447e815f12720a5412a825d1302234c511452382c622dc0b2889f02aa0a1424c84d31345126631f840711591246290853b1446118c2e54201820e057c0aa81610e12080408e824f0f5a1eac29184910932125c20183fd080e10244a5894d1286254438d85650e4a26440af821509a62482392c4ab0536057c39987250bbe15342c685210a7622ba38dc4ab094a0a6c146855d0e1b29e42c6452382be080408e81651126093c384815502c2148c4908035042a1c342b2871b129e180c10a878c8e3705940af889302aa12bc14f851309ee252404d836b13ea2a2a386c709042a05940af811d1126093c0aa85fd0f19148e0af8201023a1eac0b288930f5a1c24083815502c20a54291870d04160864108892f12a224ac267894f06ea23142b2871b0a9a15844a684710bbe1cc437188ab11a714f42eb471b82be04740b28893049e12ac38d8a631156254c29085cb0e421bc41f948c589561294146855f14f2298a446c88d0bad1c36100811d0a4605940af8893049e1c240aa8a810c7622b44a1870d09a62542457c5cb12a51c36100811d02be1c240b2889302aa148c1278a810c7622b44a184d1129e2644392870d052a22bc2eb85210af522be100824f023a041c0af8161052a0a7c45589530d1a172c29384e912563a7446248ad806e0432291c15f0c0618044a784cf12a108060b0829502c6148c48b85d70402037629e853b01b91e3601a8989021908060b08523122e1c2448a82190812058448a8601052a17542eb85210f1a1e2c0aa84af053e14dc2bd85130e1a2644126824b11ca0804475488d894a0a342cf862514f1148e0b0870904a2148c48a8219081222342df85b7081208642ff8161095612940aa828d13221c342bc857b0a9a148429285f9122213742dd851f076122360b0815f020e1294146888d0bea15940af816111a611e42ff815515ad22362ff81550a9a3b2a291c5bf0e12148c2db810702c205944468689140e00dc01a890709a6237a344c16502c61a2426980448d1305940b180468b87013401a8a068a4716fc25584a505360a3429185f90bea163426e85170b75148e12885ff02be0584469870902aa15342af88ef01c6082c11a868f0d1207da083c4a5051a163c08385f50a46157c2ae85c30476057c0b18101052a163c2ea8939137226cc4c380f114a217042be8a548b87163c252828d0bea15342fb82950baa057c0aa8163085610e421988af115201dc2ff85c3023e22b4496893707fa24f636d86cf0795170e2ff815f02c604040aa81611192)))) (q (q (ReplayFast.packedGroup 6 0x24864b288ff8d7a23fc361491f8a2e358a48ec57d0ad1246e3408606922f10ec17a491587660b4a488c57d02fe12a42a2490b86a606da483c347036d240e0fa81829203390433a860691db15b42b488ed1da91a5e26f869691ff19c4341860691fb07bc63448fb9442151a474c4e111d123e61f382d291ef07bc4ec46a78af21a9c16f464780b6191a1a8c351067e0a72323ce3b0c8e049a467c8cf039923d613785b491e70b9c4bc48eb92ae0d1c29188ea91df15b4476c27b117923ae485830c8d37016434d48e5889216f2471c275029d237e195809c8cff069433f48dd8bae16d233fc235118e19fc72248c780ae231a45bc42d121e042a34fc0270d3e22da46cc1a70339235e245814e91ab0cac48d4699916e397434c48d380a2185a468c9cf0305233e09386450d01233667782351ae9232e05480449193398c1c848c7846a0672462c1f10c4d230e1ec856491731a0c38b4609886e016430448b78782270a457c47d089922b61d98688915706fc0e2808891530c34453c47b0895099e13381b09147079413480d680e7104420680d700e6011a450c16102ca021244fc1290249224e1e080271cc9224612f81e48b8317042ce488d9c960e42445c273048d2226190829c8f5b0b8c023460b861a28fc305478d84f6140a3c0c48102991dd622f86e28e4b2fac11a8be68e37058c0b080d48e1b175c74485b48e1317642b546bf886e228234dc43705e91a6606289448d2f0d14186890b06111a4e17283d705a11a360ea8e60851f0b2414783948d130b9c1684685886e016471f4669876615ca327c057046a2a5c72246418896013231cc239087238c231ac345036d186606280270782294c34246098d7e0e4a303c0571561100e2fe8ea68667100c199425982b6096203bc15b00ed181601286048b9f055c45c4313809a0c4a2d7c6010b5d17160b38a268b87016c45145b789ba3a5a272c25b09c910b6204842c8b63118c4bb459f801e27722c8c40912d90fb623d83ec8aeb138430345738a363a022b2c51b0c11158e231868c8a6b09e4539452380c226a227ac27d1425126613e896688af103c2d8444785160a640fe4441878e0b1a218c24b04121862217c47f0bed10b610c8578866704341d486c70c710b2e31d810a84b3102410c8692842b118c2e7420180b210dc52e41b98a3a0f741cf4155869a283a095c4af05520c8a083c16502c6064c02240a78c9e029a06ec19302f50136026899c813715f426a40798afa135a03bc21908123b2a026c16502be0584083807900ee048c0908889009a23541ba809b01ba03842b240dd8136058403c8077024605940af81211112013446a83750c061dd43b98155052a03741f986f50dc6115422888d9119e17542eb859f0a6903760b0815f0eea058c453877307fa1024468871b11ad026e03c8077024605840af81210eea1dcc252828d08ce11ac218842f08d223442b288cd042a058403c80770242048c0af87750ee60a5404d82510496236446383330bad026e03b8079024604840af816108d615940b188a70eea1dcc23388d10e36235c10c81651112013446a837502aa39e2026c07900ee0484091815f02c212bc14f8513009a11ac234856509ee2332026c07900ee048c09080dd0136057c0b087750ee612bc14f85130256236412884550bfe05944448163114e041c255829b02aa1b8c24e87230c82172c29081b9119600dc10088d7099e16340268a070bca16da100c15f02c605844538219021906e606e815f02c205944448163114e133426888d71186086401a810c81bb057c0b18161114e101c20488cb099a235a04dc07702be01e4091812102c21dd43b984af053e144c09588d904a217fc0b2888902c6229c083815509260dac1b988cd119606e4266856511ae086456b407780f2041c0b2815f02aa058414a84af053e22a404d879f119222443ce842d01ba240410c820109260dd41b5893b126a06e4223856500ee097456b420180f222a406e890108120864216815f02c2026c464845702ca22440aa82010aca11ac24e864104b222b41658931006a134448f425980f222a406e8901081205540af81610136232422b842d0402159423586e30dea1c2c10c8165112224ec2bd84c113410806216807911520374480840902be058404d88c908ae0554100849d0c6a0594448825901450b2e320810c842b17e42fb8563042a138425f4215894a12bc1ab83dd15b1080604d815f00f211a449a81b908ce24dc45480dd1202102410c879d02ca22443cf84a5052a12bc14682010bf217dc2a685630af21c2c24c89310596279427086250bae16ea100c09b02be24ec03c81611192115c3ce816511221e7c083812b07e601dc37a86ed0c963bc434684e7040224ca0dcc4af053e13dc28940dd885a057c04d879d0f3e01e40b0821503720374233846b126e1c6c2b2442d82be026c3ce879f020e058414a85fd0bfe27e42b2888d127d06e60af809b00f222a4203893104b213340af893b042a059444884d3123e00d40538131037109660af81651122058446484af00c6019c1948932842b057c0b2889106ea0dcc49d84cd1261037603c815f02c2026c464845702ca224445481550dc61a5c24e87231cf6190406e893b099e133448f8931042a22b206ec07902be058404d88c908ae22a40838295095e) (q (ReplayFast.packedGroup 6 0xb7a19ac2c50669038624d849501c11d763ae801303361d6a3aec19b0eb91d8e3b0876300252a8e0de81ae8e3f14642a441d98e3e3a640ec479f8f3a1e7c0094a9f84c608f2447c07d111d2a5e03f813a952b0ab452e4a238712288a549c16b14a92a4613c89a2951f06ec537488b8436222a38cc2350e32231a546c0c90c2d2a2e11a86750d02231c0b9c17303952a265358057152d2a061d68a0f0a320e6c499847b131a0fc2468c17f02f6073c0c288d094f304ec06a48c5877e2312539c4c31c0d298e6028c410876314a52eca5d14bf297c21b84391b79297e6e3843b1b6529766778ce5086a338a52aca53199e332c21a8cc894a7355421d84391a892946544835e948f0be42264a4598f235841e38d3e91af025446b80989473092c51c4a418aa631f251cc20f0d1d289e24580910299288e0e280ba941f14641ce49f78816182a4e1c40b08f60a724dfc37d059d26de1bc837b09a926364e4854680ab015418a82f4930f0e041bf84d4822b045408b897d89b624ee26a81c31d7522b613c81fe8d3328fc76c830c8c6b12142de459f8446089c26d43b784d607921c8c11b076e0e4425b84df003a22b21c8c59f0c6a0edc1548699098e130c15f893b072118d62cf8167055223c431a496f89862df2496c4c3163518d649683b70032007408d863515f924b62cf83b7003a046c0b388ad855223c45ce459f876e1a641db801f003a046c4968cc7115a0aa434b859f002524b61db801f0986355a456c05f17250e466f883911bdd0ede45680c5076e013c15484ac876f18141db88f68c4f0b640c38626851f1a94361828e8c9f031c327468788ee1a1a201c47108051a6e064869a80e7102c03945cf8bfa173a474c2a911d119fe063867e91730da428448ad8996046c4ba488d854e38a2384c05f0d2d18e62618b3c8c33130c61d45bf898634f22cdc2a912590e460b38624865b06ec13781b4856b098411e418f868a3b5208dc0cb0c32132c26184c7031e289c00c80cb057e0af434d832d1c060ad4446811a856b132c26184c7031e289c00c80cb057e0af434d8e03065a283c15a8638865b28e46f042b581960ad217ec4c7059b130c6f7418f819618640c784c70986132c1668a2700320afc5bc8b3d147224ec08d42cd831e0aa426384c30996289c00c82bf16f2166c59e8167125a2df215ac4391171063e265818f098e0ad40b3819302fa289c00e82bf056e0af40f180df040600ac1668a4103e60bf2166c0cb07210ad60c780df0406132c02b802b098e032c15a8a27057e0adc15e82cd05ce046c0f987f905f90b36065888d1385063e02b80cb131a132c26184c700ae063c15f80cb059a25f41d986891a790b36361868303de38ba15ac0df148a1c220c7c0df01960ad41d98689136e14542be856d0ad209ec0fe821b031e34f215ac0cb056a064c511817c856b00ac06582b50a2a15f4065802511ee26fc4fb42b581be29144db411b81be080c1538019003e07bc08d88ad02ce08d415a853705770cb45c042b5871a09142278987087210dc705411b83de006400f801d01be0e342df8a4707420aec15a816705fa2c3c5c0805f03c60d1437384df01b205f445482cd0452046a456c96f1a9916fe06581ef046a073434086c10b7e25f44568b80948f2a4c5d5805f0d2e35824e1cd4316ce26360f7823513850bf615381b705ce0bf44c64a45968218d46af4a419ac62f8c0b3805f1d6d28e669e8a0b16c9289e065895e9173166c1d088b89447073c47b48b9847222e247bc02511ed283e11a82a7019607bc0e686810d8225f41d9868916762db40b385b6925715f42b2459f8b3e2842384cd41003e26da35ec4830add18e600f80191a9e282c5b845bf868a032c1c9897d083e0ecc73a8a0e8b3715f428a82390872032c4b286390d7a1b0c0e786fb0d06266c0e685bf03ce1c242cd48eb80c223aa45cc515125626e40e785bf039622e42ce4a07868e3b5249bc2bf0e1d24d635282b315b5223611a8934872307bc11a8935039a350c5b3867d032619c449b817a85e70efc44683910d761b0c7108683140e0bca510c4c31a19284e2ac82d50ae2136a505c1931135281e0e781c702fa0614728488d877e223472c49f9881615b22ccc5fd0bfe16624fac18509b1277626d869f8386144a30cc6190d330afc15b86988c33015c30c82b30d3d271e26f8624933714544cd49c39332064c57049b98a2a15f42a149b792be32924dac4c31945187602b861c936710e46f249b18986131c6cb49ab886e38da4d4c4850be5268e10e81fe933b09f42fc4993846a255a4c4c4c31ab5260626584c3098e35624bcc4c71ac525de26589758986333249dc3c312fa07bc49d496f886e08d437289ad1dc125b6224804c92cf130c4b3496980a62e2a4b3c4cb1aa11a6e21b8a0b0d35257e11a805712af00940f7897492a70734077812692a3130c2638d08929f016c11b8974929b1b2c1e6494b898e383a17bc05b05ed252601089008c83130c2638cb484830a3414a82410c8125164f98576928712142fb493f83e623f2477c8ef0ad1026e2be809b09b6070c50b493b8d761b0c710868315be24e61db82f291a700744694937833e231a48dc675123524063098617120124d61e1888d135d24ce28a892a926339fc497c145064b0c94399492d89c23a5a495c57d0a8d) (ReplayFast.packedGroup 6 0x80c25d848308fa0e7c0f78801078238524e8c36f06aa127c14a8df286df12ec4cf89d11daa274c4ef8481091a05241cf820306de07bc400880513da33d421b8de893db12dc1e085031c290dbe4cf89df029227441b749df933e2756007809c93a7267c00784b7013a1b246ce49d1933e272e00784870139270e69284c51b3126f625d84b70b7a26f24dfc4c90996372a4decda30f5a337a4cfc99f090a12dc2818c5c933f267c76a8c3e934f31843d68c08933f12ec25b8c2718ba140c36485eb090a11fc3c68c61073e2fe411b8c51086a27324b6c4bb12d9265e25d83ab0735264e10f897384f607fa4b6c413081a0e6a4a9c33d00f51e3600784b701fa040c10f809d03fe1e3462e494789760f6c76a847d073d25060b388b198fa18b62658c9a86df04f402d8c8d02ce31f425d8481073e31a46588437019208d409386451515028e1b7845f01461734778862c9143033c1cc4897801e206c08f879e912b046406b4893883608a449d488f81fe059c42d88550ed61ffc0738a40911706ec75d4889909e0b14419488795560542414c4c71a31209e0b38ab102ce349c11a8cce8f5b10ec3aec23b10351ca6137871b82ce06fc0d84717852608f238ac00f02ce098430f8087037a06c2384c0cb0395193632685b08e0b1c146cd823b19b11c1611b82351a190b7616282dc8dd3059c33b8b928d4708d45da412d8a4a04b234cc1ef0fed1a5e41188210a4a205a348ccfd1a0610d468a4677834606945cd465d80863aea311c06500ce1f5230fc16703651876015810a8c37132c52f460b899636d22fdc4c3174117063c884f30f0915d613a8ec48a7312c4281452388fa01ea0b1cedf07be058c25644af821e03f2256c8af073d0b9e26584c519cd01d6153816701ba064c03a82e385ce0122039c48b01220df45138151050e0a24145827904ea02f405d89c105c601cc03d44ab89863542222c4c31a110b8e1be80bd05c60df405d80bd021e037c1af835909be0aa42228013095a0bec06b80d9111e0a940f2840f0a4212ac3b1865d104112ae3ae819b0cba1f7a222c317061601fc06b42e3821e0f5c03d82e3137e1eb21a8c4e111d50c8e4138829097d00b60168aac862f00b44fb4311805a1a6217fc02d0c150bee01689c2853f00b4445429d805a2b1214dc02d14a10a560168350851b00b44444247805a1c22121c02d0d2d06ae01681aa848300b44b9423f805a1ca2119c02d0e0905960168690808300b40204163805a0c5a0b0c02d0621057e01682fe82ab00b417d408d805a3b6203dc02d053901360168246806301840aa402f83021cfa016c02f005a12bc03d8328805f0c8c016c04d146601340168163005e00c40308523048617ec2ba8ab70656107c4498abc805b00b4026808d14322a6c0b2815f02c20a54146823314ca08f411a88970c3d08ce026823e80d701bc092404d809a007c00e801900d6023450889fb005a0372046c16502c20232035c02f0482013400e801f088a12ac508404d80d600bc29c803105360a5414f828d009a28ac03085230486014c2ba8a67065608cc4a08676809b00bc29c8031009a01841208a37023628c2026c02f0a7205940af8575009a025451b404d8a7200c408d804d0a4628c2026c031023601341e08aa0809b14e401784e10616107c0358051006203040268e6a80d700bc29c85c1141a01ac018829b052a0a7c14680571412018429182430aea287419589410d45170603d8539805a274c1de89a6894b01844a3424380c2272a11fc1a71581058e01880c114c901ae222803101822832026c025006100be121802f088a14e2017c03102c60a54017828d047e01344cf841f0c362b2c5328ad3094a01ac2e08ac08c3700c4061899f003a131c4c98a7482c72744017c02f02c2058c1d680d68a7305940af8a0900c20252035c0c30e2a1c5c322861b0d0604940ce895300d6185a252c235046e29ea018c03113a908ce06280c114d9041e0d188ba80632b34119896d006201ee02f816502c2228403d8086806300c45308233154a03244cf815f02c6285454d801d13be2a840838a0100460b6437483b301f9041e01881070c45111602f89ec84830a541468445158d00c656680310467057c0b0816315b10236016808c82f3011c75d84da806300c40b0816301ae1c6c1d081cf0196057c0b180fb01fa079c1d9853880632af44de861d132d00be2528240805b00b414d815f051a058c07d80fd03fe0f844b6402d805a00bc514402d805a1c6a017c233052a0a7c723402d85360a340fe802d04660a5414f8e47146100b61198ad502f2073c0cf81ef0186058c0b28045009e23dc016871913fd00b60b28163005e225401688b0805f05940b18031005e221a121c4a5052a0a34121844d009908ce14a829f046606d24b6c4a5052a0a344b64add8332136256cc0fd072e035a4b6c23d12d90c8e25783228c3b078c38d412b9cde187203dc07b15aa04ac25648f7818623da255c4ab02c2058c38d80d703c60ec256ac295053e06c2566c295051a2b1e11e804c939310544e44ac582fa1a440bf4abf882a0e6a55dc411082e0e6a55ac1790a912ac611d823719852ab6205829c955709e407f814c955309ac2e94aa781fe053a4d9c56d0be9126e24a8cf11366377224ac4951bd610ec6794495886e10d467b42df858a))) (q (q (ReplayFast.packedGroup 6 0x4ce08f8132814f118c053429f84be0a7a319c47d06ee01ea0ecc53103b218ca375c41513f1085637582148df31be43844589855223c20eec5170b120ebc0ee4ac18a3a0e6c1e8807a957b086c0ff828703c902de0e080b6956f1b3c3964ab185d2011a451c8a301b12ab6149829903c92aae54e80d6862f0c5c1ce4aa59daa29240464a9b8192014400a86128e6b09f439a49a788e2269a37ac4710de92a4e0798152826f070c10e804c814f04dc03280a694eb17947264a6d86e6029219ac367066924c623c89308cf308a40cc44f18cf222e21b4c36909e104d6231825d026911de23b81448c5f122c24180fc850718bc310863b0dba0a0c085422b84560132533c519075a0e6a10ac25d042929860ac84631b56158a521c3ff055a3aaa506c271152d28262c0807a93970a4c28949a78a9e177a3e3c53b0b1919de33b8b93034e33322c1c2910b05100620089a686d7055c1b587c690530e3c233893c8f8f11dc33343e580f60a541f28ed4845b08b420e8e5a8f7303cc39ac48d029d1bde20e822d0b191bd62aa85de866b11bc19a46d98aba278a335c66b1a7a069c5d1466b834a068c5e5464b88ce03940a0458b86e6084472b458789e60ab45df4583852609ac137817f0331141e0658e411ca61c4c0e583930a621672218c0c91cd502f600c801d15fd00be05e849f0b0e00bc25d848308fa0e7c11682271051088620c837900f5062653d807a817b00bc115858b152601ea01cc03b00721cd2017c02f0f8e10c41158227044208b410382990b16160c03d80bd0806141c266804b017e192c3af87e50ff2101c06a810d025218f4500866b02d60622325c6d914862cba283c0bd0442089c218802f040e0a4414c87b90302059c3f2880711721bd437b864b0a0e06240b587cf035e02040318a010ff60954230895c90530ec406c440381f6121c07f40bd817a100a36cc1ef03ea2d3a201c221086208b41158045005e161c0b3822703021f9458e8b1503aa2c5a017c22b044208b40178a08817b003c04c402f8f8e162c03d80bd0862088401a802e817b08ac110822d14120a643e3802b017a272c21880bf1052161c25d800f096e059c1158221040e0a44144815b13aa1234240823d061a0e7c2de85d314c21b645068861080621d2506c18714a91b66031880b0db22832530c24b04ae208a504ca090ebd289e0078979891a0272414c431044e08840c087e48cf319e40a247c7905208b4113822b12f21f1c11087e5030210c24bcc045070e012a414c4310b0e08ac110822d144e160c0c38167105207c44bc8d34905320a46914a418a1a1362513c75f144e00d41c3873e8f8f12841448a330b0617e43e34a33896e299a3e3c58702ce1af450c47b983021ff235ec4b70a1a13ea218c58702ce08ac1138221045a1ee4519858315361af43e384a114da10c41208a19967e29845a647c784561af43e185830b0e2a6c519822d0eb2056c11387b904421eec00784b702ce081c03d8465148213343e4860306d22a9407f87c514320ff4528810b0aaa18dc31d87cd0caa1b6c23f848d061a1f1c3ca8a7508520502552c7590f7612dc0b38485090e13ec07d879501c632240f88a50948311943ac87bb00961efc5208407090e04343ca863701c62a8632a81448d7b2a6c113822b0f72161c110822d15261af254dca33044e08ac3dc8587044208b4207841900962902549c37914f70dec26c4a75995a31cc0ea8c8294c307545bf4a418eb2059c07f8a19164a2c9c0ea8b2c9467160c115822d0eb22984520858b044e1ee411087bb0b0e10c453a84d90f7e0e245194a75801e0e1c04c8c2503e23172218c75902b61eec14882890a1a1f245258603070e1cec11e83f30f7a1bc42184a6d89421d643dd84b702ce0a2407f87c5143229442aa87cd0bf2299e28684fe94c3162c113822b0f7208b43ac82210f76161c25d816700f61af42c18a611daa03fc3e28a1914a215543e6847f073e07c4532cc81077e3212530c58b0b0e160c115822d0442089c3dc86bd00f61d643dd84b7090e121407d879501c629843df84cd09f632ec0f88c8894c300ac00782d5006e136439d809d10f91af603d84bb011a1af43ac87bb02ce01ec046848b09061f3407d8a110f8a1554528cc8d18fa075465f4a4186fa0de439d8a37806e1efa01cc0390ec90c3e187800f02ce067c0b5806909e602245d34a33806e1cea01dc03500761d0a518cb3116561eb45914a2b890a16ca514c11d18c5289e3dd803b0ff1287624383e894331eec07387c4942b1f5c16287d89423284440080e30f51284607280e70f351e1e3c18789058a1e1a506c1670f7628045498804941306043ac4a018f9e01f43be4973843a25ca4ffc50d00f50c960a083250bbd27ee301868e93a311cc23c8868937b0fd420b841d0ffe20244d3c52b042615da1b7c36f0916120c4e889a706aa26f40818cba937b0dbc4d3835508fa128424f808d0916120c4e889bd09760e7c19581e71c2a1b9468849a786de11f4250849f011a122c24184bb096e27ec08180fd043e07fc13985bd134d27ee4e8894093ef08d411b8d16937b26f464689ed8206277e07e89d384e628ea4e8c36f13a2274c61f834f18b9274e4e880df040612ec1b7848308fa0e7c4e981ef10020f0462849d3984e27461b783551b3a27441b7835501be) (ReplayFast.packedGroup 6 0x1e943cc84710bbe1cbc37880a10f2a28f429e40a1899e22e43d7403f896e140c4e8803f09a6133c05085df0e5e1cc4378865b025e20ac42683710a1104be09788b9103d02864e8886910a620dc5c5887a807f27440ab84b70a06059c113847510d2209442987f50f9a092c10784931472264414286550d5604c40a18145023a03943c98771027608b406780630056217c0508755007e283441b82dd1089124e0b3816f145d11d60ab81670bfa177c39887270cb604bc60b8c250fce074c0e8868e825f050c11a8c2481c305ac2d381671d6a089c01784bb0ade15342c781fd01be04bc07089d108ea2d3441287f50f9a092c10784930e52123a249c15710f62a844fd447581c205ac75a802f0b1e11d4412879304e201340dd848f83361f8a23ac9d1097615bc01781fd01be15345a6446184e20c762be85d681c3059c75a816b044e00bc2a6800f0b1e1e7c3d487b50ee61e6423882710bbe013439380e10f2a06ec0ecc19b0f2d03862fe8a3902ba038439c81c50f5d04be25d856f1d6a00bc0fe80fd01be05ac2d38167044e1534007858f025205640ec812f0bfa11d423884610f3e177c393831d01b511862a68930863b0344269879914721e52097c54d02d6169c25d856f1d6a00bc0fe80df0b1e076407e841d025e1ed2150c497131d04be2d38825023a093c25d856f1d6a00bc0fe80df10d211cc0a086571cf604bc4228461131d04be2d38825049e1b54031812e83b3076443487b5104a214c41b8473023a0b141fc8141079a1b3c32c41d9863a11d40ec881105421e8223ac7a910320a8608e832483b30fe40ec84930f4907661fc83250bbe047439688150d9e0b141e6416b9d6a00bc25d856f0a9a12dc2c785b50b6609cc0fe80df01fa1074150863302d62a7c0ec831d091e11d441a886710a20fe4249c2c5138a177a247c789063a1e1c3c185df07f2271218ec48f063911d60b584b7097616cc75a856f005e16d413981fd01fa107415086330a9a163c23181d90e920c76249847108ea0c7441747499d6a12dc25d85b50b6615bc139802f03fa03f420e82a10c660764231815902d617f406f854d0b1e2d3432ec7a90f4a19fc3d041d982be110c747416b896e12ec2d98eb50ade00bc2da827303fa03f420e82a10c66037c2a688690f6a220c429847302ae17fc11e82b50526092412f82630fc61fd43c984630cfe20dc1bf865d02c21f34107816b0e92076442f891d07611d2627484cd10f519fe1fc82c506ce253434a432593a20c92191c4eb09e621e218ec8490f4a214c1fc85ce854312dc75a802f097616d42d9856f04e60ad40fe80fd083a037c2a6800f0b1e0a8418e832302c208f4131808b0e2e19fc0078095063d1c5e2868a74863f31545c7831f186119fe1c387a1126220da1b6c16711210c8e25d891d1d6a12dc25d85b50ade09cc01781fd01fa10741d8823d04be098c06d431d805e12ec25b816706461e8c3ea884304b620e429084d311221d22150c4bb123a225c16a82d1096e3ad401784bb0b6a15bc13982b503fa03f406f854d001e059c2c782a1095e033c068823d01160a4c1248ebb0e922bac50c89a102ce0b646f6831f0cfd0a8675a84bb0ade00bc25b85b504e607f407e889705aa16cc2a6858f0736243426c871705423aec484803d16da0c7441f837106d92db60b389a19a6213246e8490d8e2e003c25b8513142e12841848448912f3ad401784b7097616d42d9856f04e607f407e841d112e243414f8a750a1a0584150841d0762036a486c50f14e9225e25d891c90732114421813f0e563bc42d88a9f0f091fa622f84610f211d263d188450f821fa40ab89d1041e2b5a1b6c8390f462db44224121912e048408e87aa863b0db415688550e921e9c42c885f07f2057423985df121a1cbc18e86f1134121de301860110ed280e00784b706be280c1ad4b998bc204fc23887a89727120413a815097170b141b44b8184e607fa5bcc27d01391c66063871896db0ffc2e74b67827a0ecc50880f10ebd2d3e23c8b4d925e17725a0c47914852cfe23d807a96770f0c0fa8800965f132c647499f933e37fa55bcc750996324a2f1c555156e178a596c5e518cd2cae2168409121f243c0844b27970a069c60a467f97322f3c5d88bcb0cfe2e8a592c55f12312c8e11082d095f301841214af78a3a0e7a57ac1e301b52bce02e80a911ad2bc601180150c2d2bb657680c70186319a576cc890182336a0c1c1f10305271639686cf079904060a881008bc715542f14913858a30fa486c47115d92426489890908b6117448649099226242423189c49227116422f84611225052e008835502960272577c53b07612bb62fe8ed0844f09ac1134aeb8fea24c43cc4333855a11641994a4386da11645214ad78bfa2b5a574c4cb192d2ade55b83ca8c9b2f4c0d28ba48a7b17f41938a38844f089c29e81e4826b193409a46d582be110c36a43eb8942129c1f54ae788fa120404e4441804e1102572c379070e025a571c33b06112b86067877c92a70d3c4a94ad985a22924251807a8d37130c2638b78857f0af415f869a95ab11ec2264ad383c60eb428c8547045a0362566c23713d12b2e28f82ab1d0d2b1e2638e16958b30bc61a818b185527e62538ea891e304f41d9810287bb0f741cf839b1daa292423e896300f5039e10580e70211)) (q (ReplayFast.packedGroup 6 0xb760b381a514ce3472152c7e30a9e1f7a12ac4b7097616d41df8167083a1f1c1cd8d8d098a3472107c3bf078e12ec1018c85050a0e6c1308415005e299c2c64131825e039c070803f041e080c12a82d11daa0a14130822102620d0c5b38c870316320a142c54f0aa62032130c8810aaa202212ac2030976320410283c316ce20346bc854f073620240688a810ded083e01f84bb096e040c07e821f170216f410784b71afa307c28183550682044c03d420583ea32020f5c2d108320b720ebc5210a7614fc06788670fda1e24104825703ae16c20e4c11301f905b663f84cb18d904be43480e701c2274401f858f027e1cc432d814501be07d410240ef9906101464340ed8cb61cc42f040eb84460db2074c00f10920df404a40e781c2274401f81670b1e039c69280eb0206323450880ed01de03a407881eb0eda21a42ef872d1d5a04bc18d8d7f02da015c61382551b120dbc03d826103921c3a130c00f096e0cac04b8d9d071213ea12ac00f096e0954387832b061a0c2404b8443070601ea12ac1671a4a072600f8d7282db00fc0738cde825f0fd420e857910c903b6073803f19be00fc07080e701d6040c64680ed13a2163c40685df0e5a3ab44008b670976309c097877d023e20142d3820f101635fc23183c10772173c6c8836315760582097c00f04c6033409d823d0fca0a244de89851cb503b64008b67097612dc2de87f7041e35fc1e08d910736337c08e8ae081d700fc07380e1097612dc2c7820301be03f410f8b810b7a337c0b6811d01be27445a680fd0f2636743c68c2702260d0415240e781c200fc075812f01ce27b44e8858f040620342ef87310cb625ec4e8858f040620342ef872b1cf63bc440080ed16ce030c3ff84bb0736055c25e84b702ce07246a98c511c2a140c0b5834d06aa1f941cc80cd100a047c3be41c980ae08c42c7838f039a2014340867d0b4e1914338880b024a116c12e856311b22572097c0e1007e163c09781e7020623f40ec81c884a70dbc65741d981e208d440c412f807e04bc0ec8e0502ce13146a641d9807e03ac25b84bb0b7a04bc25e81d8841f0b4420d82dc83b30dbc1cc41d189963712097c0e1007e163c097803f001e302404e834d1a2104be4e882350fee209410185df01be24ba075c0e113a2163c07380eb025e20342ef87310cb61fdc11a897a825f12dc25d80eb0b7a107c2da80e70742038401f858f0406037c07e821f082e1f1c09781c9846a05b65a78824825f27440ab8325028221a441288810cb2195430083fb0d9e0f2c06583930d861a0c0e4824b04261a3a075c03f13da08c407380e113a200fc2c78203101a177c398865b01da25ec073803f040603844008b6701a21f94070803f04062004075880d13a2055c2c78057025d05ae0e881d315ad04be10181cd12ae19ec7108adf001e059c107816d15ae3064124825504a602543e78a01154503b64e88203169a2032073c0e113a2055c01f816703ce040c073886901e2296c63e81e901da04bc3f181a115421a3a097c00f02ce098415a8289051606bc0c087cd17f2261475d40ed83b22092073c58f03de27445a640e1807e163c3d487b5025e080c3cd86f50e5a18ec070875707fa039a070c03f0f6a03843d3812f050a03b43d4858f04061e6c37a87330aaa17f4068879903de080c3cd820902ce296463e81d3132103b611887a90b1e080c3cd86f50e6215542fe8471155e32340768a110eae105c18d8d7f07820ee40b5886b146a058466f8d89083e169c1b186470eea1eca18dca491daa01ec1b783431b110a163d4858f0f6a00fc09782030f361bd4399855501c21e9c2fe800f0f3e0a14508875701a21e641258209038e2abc4c842dd9492148c76a4285801e1e7c64681d9846a31a2097c0e10f4e1ed42fe87a908e200fc25d800f096e163c06f810301fa079c10f8417170216d42de879f0f8e107c3d8854f07f6269c39687331d5a1b3c1e5812f033636743cb872909f904be0b380cb07261b0c34181c90426092c2bb8a7d132103863da87a9007e12ec25b83a1073604bc07085bd0f560e3c0b589df040505ae3d481030f3615546c881ef196104be3da87a9007e12ec25b858f0b6a1ecc097802f1702040c3cd85550dea1cac3968ef10c7605ac290853106da1e620b5cb810f361ecc1fb83a1097605ac2a485b10ee603340738756825f1ecc1d087a90976150c3d885250a9e04bc0b589d3020505ae6cf8203197e07bc3cd412f81fa1d5c1018a11197d03863d483f70f6a17f4238803f001e163c2d3879f01c21ec42a789a70e561cb43988e7b0d8e3ab431d84010f3204bc07e87570406284410c8108825f09ac0b38225019a07943b9852102b2093c22e86e312ba0ea41b1806306360ca43d140e18f6a003c2d3879f0f5200fc0b3802f025e1554070879a825f059c1138799001e169c3cf84bb07420e6c3d4803f025e040c3cd81c7191a364450883c10eae35fc098c689045904be00785a70f3e059c017803f01c307fc143828b03620762050c0cf01f900fe01f8eb502d600bc25d856f096e0284143826503fa16f407e847d083a088403d837b09b2043c2c140a19d6a0c740b5403f82d612ec2b784b7007e16f41328e88807f059c75a816b044e12ec2b7854d001e12dc2c785a701c20a1c0fd8503013a00fc3cf87a90f6a) (ReplayFast.packedGroup 6 0x12ec2a181d703da07ac18c83a503e2326a0ebcc8b03e232fa0e4c07701d204c401f8161020604dc0b5800f096e059c0eb8311082607240f581ed071e21bc2a988b083db216c44785530c5907260b381c91009075e0078167128229940f8880503ae023424489e509ee0d6420982eb09ae025406c8223038206620f5ccb103e232120ebc167038e01ec20981c98ffe0e3c55b41c7801e17ac04e8bf682d700fc074816100ee04c408185d90976003c25b857102d62a9403d808d08ca11fc1cf831104a629940f8879b0aae1ff440286ff0ebe1a0c0e387f9099a13c440341c782ae0d9c1fc82c5149e328464f8a6b084238f4325416b805e059c20a85851145058625d85e7141215b209bca3512da0582098cb6714221d5a074c03f01d200bc10e821b043e03f410185e700f63a8c26d40e9807e09ec0fe81ff01fa179c2af807b08360452070c89309b501de01f8077020603f413d821f03fe179c07081c900f5038601f8077020609ec07e821f03fe157c070811f01d23aea08fc4db070a135a074c293001e04dc0e081bb10c61d2c04a87d9130e20ec04484eb00d22e32073c00f023d038625780778f5200fc25d807701ce17a42f281fd100215b407080e30eda08b40f780e8823f02c404a40e98f52038c3b6800f03021f141518c2481c300fc07385e51912038440c823501ce2cb401f40e781c2206401f858f0406200408f886501ce168409880e9046a04ba074c58f01c2047c432803f01ce1684098881910ce09442ff81eb083e080c40087a902ae323464081ed18c603a432a868e81d300a464687a909762fac23b88491cbe03a40468abf190904c640c886704a2080c40087a90976038c3b686f70a4204c40eb88550a92116c06685cb0f121c8c08e88c08263080c0f7880081cf080c40088190f52218407381c702d5047e101880100ee038440c87a9007e04c408f85a110c2039c0e3c123127d047e2b882031002206425d886703ee1fb42a281c70a4e047a0fbc8670f52080c40080e30eda15c440c84bb01a207dc42a85430f12149408e893f19b904c62b8807701c220643d4803f02d61684104813103ee28a43c4413190ce15c425d81310fd90826101880110321ea40e387ed03ee1e2408e812e83ef12ec0b3826912fe07920b5c203100220643d4886101ce048c097c1f118d101de3d480e11032055c103802f10ca04bc3b680770fda086c1118a1102d6093412887d910ce1ca426b416b881218042484077825e1db401788650c02038440c824b02d6080c2a6807682d7073c097876d005e21940708819007e12ec4008a110ada071c07385a110ce04c62a28922825f00bc43280e1103200fc25d821f044a20042b687ed038e039c2d088670a8a149c645811f83ea367a073c8190f5221840918cdf03ea318a070c03f0b46219c070812f023e28443b68131005e08940734131807e168c433812f0a4216b425d839f06da1fb4298852710aa219420a83b0825f1ea401f82770b5a21842d1886708aa163c0978865005e07f44008ec50fda095c1048130825f03843d4803f0b5a21842d1886708aa163c0978801142208343b6813104ae09743f680cd0f1104c62ff8157065d04be2d188670bfe09dc0ab8203088e07f42a6829f040e087c3f6876d04ae27cc2c8411f8406111c2af829f01cf219429387ec81c31ea401f82770b5a218408f85a310ce039c09788010a420384098411f823e08f41318788826311b422a858f0282195c32c8ef10dae1a2c2e585c7087a0a040c581f6825f00fc3d480e7100203840b38c6d0992322a073c5a310ce12ec10184470abe179414f88650fda15142938cb881c316b443085a310ce09dc0b3858f03e207a407080e70fda29442f2852f1971039e1b6802f044a2194595876c81c3219c22a80e11d8a1fb2070c52110ce17fc0ab8257065d00fe01f80e7025e0384098820303e22002076c8250a9e2082070c12f01ce03844e8803f0262080c142826102d609542aa82a5039e083c29080ed0b4e14ec40287ff07ee0e3c22882dd0d8a0e9a16ec58f064d03b6101828504c209542aa82a5039e083c4e884bb0b1e152440580ed0a4215542c7831b1de20b7218dc2030b621df40678b6702890b762c782dc854b15541428261005e274425d84b702ce163c3f2836d044e14fc29085b310161ffc0f582a505bb1cac2f042a587ee116c77886c70b8e0e9c26289ba84ab080c0f8880c82d7039c01f813104060a14130812f097612dc0b385b5044e05ac4068825038e1fd20b5c0e7007e04c4101828504c212dc25d85bd03d6059c2da8227025e03844e881570b1e15543fb816b0fc9083e01789c90b1905ae10184b702ce066c3e7872909fa05ac522413181c2274401f81670b1e037c08180fd043e2e040ff8287051606c4098892f027d04c62478824825f039c07089d102ae00fc0b3858f025e04c41df820f020603f410f8b8103fe0a2c12a82a5157a0c6c25781671a3a06645a582dd030e1f3218dc03f01c2039c0978131041e040c0b382a5157a03f410f81ff09762e040ab89d1051609542c7839b095e033c0cc831b19860b74412811d0f250c6e0ab82dd104a1e4c3e6811d030e2cca16ec54f10421f2c29e87f2854b00fc073812f0262083c07e8103043e2e040ff8287051609541df816703620a9416e8a671b19))))) (q (q (q (ReplayFast.packedGroup 6 0x3be28684a7096e292c1bc84fe81d304d42d886230e42275c3a740e782ce21e43a988430fc201a4275866b17be0efc5eb40a7896e0df427f40a1830e0c0203bc341001e12dc04c838909fd019e1a0800f01660262024c8630e96219c1f987890dda3bc42d840438a1a059c26b84d505d2066201fc03f00ee03a42538a4901de019c050802f0086080c2c68941026208b4015804905d2136401e819506c612ec00781670b1e034409685ed146601341bb82490ba207842a480cf010e06cc07387390f661dcc053879681cf055c23980f1100e1fe43fd880b07f204ca021c06701d200fc2f2804301cd04ce22f860309ce36ac2e640e781a22fda024c3890d51010e01f80a10abe179403380e9149201dc098822d0056039c0248043007a133c096c12d0f421ce43d781330f4a0b1461e413386c6003c25b858f06ee0d6c3d18a3f0b4216b43d9879f08be139c12885cd0e421884052412d86c6003c25b815708e603c440387f90e7e180c1fc8a6d0c56188435b86dd066a1ff41bb835b0ff628fc22f85a1101501260158363026604b40a080f1100e05ac02487f906fa0fe43fe82df0cda22e20b5c38706021cfa0a0c1810f3504b61c483850091028603380e9007e12ec0508141025a019c07780e91492129c03b82030262047c1148e5b0056010c0b580f10ff213541bd89130ff905ae0b5879b0f621e8410684d506c60dec3d282c50d4d050606880e882671eec0788794825b03a4068806701de2fe403380e9007e12ec050c5e901410346007809506fa0272050c56d03fa087408f406781de03a4524836300ee00fc25d84b70b1e037c08180fd04f6087c0ff85e50abe019c1cf80d10b76028476285ff025a1eac43787ef02ae11cc1fd84b30426149c38586df0dc61e2c22d80cf10ad04b61b1846708aa04b409983fb07ee050455086488267055c22a84670bfe127436d88290ca63ab40a084b30fd6033c3bd825d0265050622a885b0fe6095c06781330f1d04b63d8879907f6095c25985270e0503462d189b7130e003c25b8a3f06c602740968389070a1ca404480d1109620c43a6883d0fb60b140348b8881a3003c04e80d102821ec43d187a10f4a1ce4300845302ba19fa0a0c16b028218044108889024629a2096c0d1001e12dc51f8363025a0fec43787b11042213c420812305e233ea096c877025a003c04e81410f461e941788c4482d70fec1fc88328283055c3338c0708521094620412d8f56212c278886c8143129c1b184bb096e16ec438887f1d8a119c30083fb0a8a02841bb838102d502863d981571086114c41483b110b9019e01f810304f603f410f81ff0abe037c07780e900ee168403380a1028204b425384a106c6057c1bb83810706034443b816b03861e9c39c845b02ba19720e1c15703a2070c42c81c710990746416882b0e86116c1b541c788b619fa0e1c15709e2211c22d866682d71ecc42884f110f10506250800f096e11244db8308826f0de426a412d87f60fdc42d40d188e611bc3d240a1894e12ec06885450761019e01f85ad0b42040c13d80fd043e07fc2af80df01de03a403b838d0a16019c09680a10ee61e440ab84730f1e18041b183cb0d961a5422f89870f0904b61fd80cf0f1d019e06f8363025a093c0338473023a050432c86cf05420f2a033c15906c61ec43d9860107f6118c49e846f0f4a0ddc1bd837d0f461ebc39c84e700ce2ca2096c1590f3a208441184730c020fec231893c81df00fc2a680ef0206264c07e40ef8a9a03a4524836300ee00fc25d8203025a0e344358a35073616842d680ef02620f1c1e283bb019e04dc1028cd30f361fdc08e877c826f059c2c781f30f36202c3fb85ff0efa0474530840519e103be2a6813702ce07c407741378406003c3fb81370ffa0df404a8724826f1c943cd8473001e2b940a287f90cb20fe416286cf079104b62a6820301d2292403b800f02ce05ac0968137077e070c5f78097015a19ac0d987ce8387003c1be809517dd04de101800f194204dc3fc82c50ffa0df404a8bf2826f003c5728bf2825b03a4524807702ce2cec1e3811881d304b409b80e101d1046669d84cb1b4d038620e811901c105860e88d5281d3003c01f808d00f6027425b847f062212ec1cf85e7026e0b44074810300ee0584129836f133e0f046f14161897600fc03d847f073e023409b82d101d2040c03b816b02c21ff20b5c1f103ea29920b0c00f007e023403d85eb013a11fc25d839f026e0b44074810300ee30940f887f9038e0b1459d8c38826f04b4074810300ee00fc00784b7083604dc552807b011a179c23f8311013a071c0b08b3b078e30e20b0c36f188d04b601f812d05a20b94552412d81d201dc09881c3025a0fec0eb412d838605ac09684d5007e03a40b080770262040c0f6816b025a135401f80e902c201dc0988103191a3204532888910d613dc4f241ed83e2329c44484f71975075e2a9820d0af21c0432a8b2b0eae11cc0a241c381d21d7c0b58809043201dc1fe879b08e604b43fc84db09aa070c01f81610262040c0b381c7093e075c3fe84f70bf20a240cc814500560b2c32c41d782ce0b140e4cb2f18e1071e03d808d038d04b60b5803f01d2058403b81310206163c09b81c90b4216b423f807b07ea104c0eb875f10121ffc40587f70432094422d812c83af) (q (ReplayFast.packedGroup 6 0x3fc251841d022904462a6841d0282022a032c03f097612dc240848d00ca16cc13a8265047902b60568291051200ec01f89db00ca01ec08b814e807300e439d8a370eb102b6144803f015a1234088821d154d02b6148803b007e02b42eb89db03ba019403d4111807600bc26d803f091a01ec20981110e69028e0488a7080cb12ec25b8481091a16f2021c02f09b500ee007804300ca0e041c4812d00760a4401780ad0e36175c04481f71d2a047a01dc06507120e1409680470a220e0425b800f06f6010c5248ebb02a6028c3948089009207dc09a803b00d2140c58540a380ca14441c48385025a011c75d8381096e003c1bd8043149200fc25d81670b6a09d454f82b5010e01a402481350076028c2628afe82a704b425b8043007e12ec0a985b504ea0db454f80d482a7175c53b827101a904b6032838906f6128401f800f025a054c2eb828703ad054e032838906f6010c053803e825b01941bd8389008600fc053812d00ca14441c48381008600fc00787290ba2054c04481f682a70e2425b837b0976013413c856f0a060594267808b02a505960b3811f044e14ec06d412d805e04b2056c291051225c2032c4a1007e059c056802f00ca0e1c26c81c7038206640588886809301243b440e78b72355a053c4bb001e12dc2da85b301322e4a032c0e706fe010c056802f001e019419080a7010a04dc0acc4d9097612dc0b281bb0b6a09bc026413782ce3a4a053c3770086128401f84bd0976003c25b809902a2221c13a88a10b79019601f8a49008604dc073837706fe05640b381b3014e12840078099038601940b5813b050e05420e1c7e30fb21f743eb87d308e228541b4415982ce06cc5e6815902ce0812073c03f008602b409b802f094e12ec0b381c30ade16340f681b303ee01a40738205975206945ee40e7897615bc3f187d90f9e15545f0406980d2039c3ea41f7897612dc09d85d104c616d20f6c4a1001e059c044808704da06c414581bb02a213641bc809883c3222c26c41d7813205420e1c00f0386026401f8279094205420e1c03f015a00bc13c81fd01e60de402384b703fe010c25d8167123a13640cc82930e1904de25b84fc815b010c25b80ad026e13ea056c043007e12ec2b480ad0282022c0cdc1671ac2132c6e94153801e026462e414184f228ea045c08b04c22192056c0ad0976010c2b4803f09ae2a4407f8ab10942059c0cd815305120a2c0cc408b850a21a42a88800808700fc02181410116157c0e1892483a3086459541c3815a066e0078137013101260b3876d0eca01243ad4159942a1f4a099c4cb177d039e03481590ef102b61c384d48117010c25384bb02ce15b404585a1044e0e7c0568aef01b501a60348065026501a639b80690f0902b6021808b097611842b6408b897600fc13e84a1096e022c4928aa7015a2a7c2dd40ad894212f400784b7015a0e0c1be8309114102b625084bd001e033c1cc833b0131022e0a0800f02ce02b40c280e7011606cc493808681170504056818501160de426c413382b21d12080c3230265028e0b38ba7030e2c22045c58f008617940a080ad01ce04041c3819b0116028c39b408b801e066c045815903c2003c0cd81590116070c2798bdc838712dc00783090336022c2c7873d0fba1f5c0e184e70b5a2f4c17887da82b3188c037873c820305044fa80ac81cf06141bf84d8815b003c0ac85ad0976010c2b681410bca00fc2c780ad06ee0e0c07340b783761362056c4bb073e00bc5248363001e059c38a808b015a02dc3a2883f1076210c3c2883d0b8a180c274862308ce19ac5eb83b514c102de017800f011602b425b8a3f09760e7c0e880b701471de43c8832300d2096c05140b78c46075c3ee87e109ce097405140ad84fa2924250838706fa02b409a8499020200f405b41d182ce1d3c3a987370e9a1cf4273806f0c9a139421b8bd682b3010c0a085e5001e163c0ac838706fe021c0cd81d10387059c0d981c30ef20c8c0348bdc8387059c0d98623038607863f081d786462f720cdc167001e021c0d98745107e210c3c285c509d2188c5ee41598282003c2c7815906ee0df404381d71026066c2e241d782ce003c04381b303a207843bc88e70f2201a40eb41e182ce06cc31181c30fc2208c19186a30ced070e0b381b30c461fa412e81d70fba1f440e184e70d45075e19180a283a3059c0d9874103361cf20e1c7dd0ef2188c44e41598976010c2b6802f0282153401f827d0942070c1c180ad0932040406f81c70f921f143e087c30f7e1ddc301846f0fd2056433f41c782ce070401e8198815b29240b380b3016202b475d81b30269070e01f800f01cd05ae0b387790f0e19aa0a0c03f001e0dec1c480e6826b059c3e287b70f8601243df4043807e12844ce850d007e12844ce8043005e12dc09b84fe8223044407f821b01b104ce3ee84e70fc104b6114811e81cf026449240a782ce1d2c39e87470e860126162866a8087128401f899d04fa292425d800f02ce163c0ff850d014e03bc2908735124a2a9c1a08067009a010c12485d1025a12941c584d303c2299c2a48449019e0c4c0438049056a039c09987450e6e1d1c3a6873d05e201bc326413382660fcc3768ef10b9216c42738784826720fc3e487dd061e1fc2096c16706fe1364087819881e306ec51983791481) (ReplayFast.packedGroup 6 0x102c2078411081a011c032406780ce1ca41378079096e059c27f84fd011a03c40d840798076019c394807902aa059c1378e9109b101e6033826f0e5200b40078167012e305c612813703621c7414c81bb00f207fc62e81f10e7e201c05087ba810f04fc2ee87b10aa21e6a033c61f001e059c059807b00ce0e0445589ee80cf02cc03d803b096e04dc043806706ee13fc4c3802f01c20562043c61f016604dc01d800f02ce021c13681b1037602ec06980e109ad034e25d84b7153e16d205dc00f02ce187c059808704da06c4078807a80cf00ec206806681730ddc1af80b787aa01ea059c03b097612dc23d8a2a8163074426a4067807612ec25b837f047e28ac03d403f98b6132460b402d816200fc0338b93005a00ec24384bb001e12dc0b380b300f60e1c1c1838906121854492896b01ea16d40eb84d4816700ec206840f094e02c401f8487096e054449285030516034a058c073005902ae03d8411017602e40e082408137102c06b4067807e00ec24384bb096e054449282750b7900fe01d803f01361044206895b00cd026e01d803f081612ec207809b0a8610440b380ab0522228a055c03b007e102c208813b01ad026e055802d007600fc206809b04fa103c058826b009a070426d40b1807600fc057c411015b102c06c40ab805a00ec01f8487094e10442058299017e090411180d8813700ec01f840d081e1354016809b015e00fc04884b70a06129c289409b807600fc033c40d0822103c205806580c6036201fc02d0076121c03d8387071202cc0588164805b00fc01d8487005a104403d80f500ca003c26a837b013202b201fc03b090e00b4208807b01ea01940338615029e00fc143831d07e102162ae83f080cf00ec24384bb096e1cd447185b4805b00ec24384bb096e059c042802d04d2026c017840f044e01ec2ba85b504fa038449280670099026e0328047005a018e2cf897c805b021405b82710076121c25d800f096e02ac09d80d9005a018c13e85bd12d60c8409b808880c702dc04282710bae00ec24380b701b200b40328151007e102c03184bb001e0eb429d83e90ad6179404d8098816f0194023803b090e12ec25b816701b2102c03d80b70a8a00bc05585b504fa2494070806703322902055c275015502de01d84bb096e02dc2d985bb04fa02aa05bc40b03b5021603280470076121c007816701f2021c04280b7037e0e040d8807b0522103c0a040b7816e05aa0e8c02f03c103e601d84bb096e03542ba81d11556102c07c85bb03b70e5c1d840f982ce0354032804701f2076a0e8c0d500ca011c07c816703a2076e11384da83a300ec24380d50aea019402380f90976003c25b85b50b7609f449284d903a2150c17d896b06f60e0418441d1881e038403b807a8387059c09a416b808e05960b384d5026b00bc56e411786f601ec08ac40f09b503e60b3822312760664556853f1555029e0f781f1116d019603280a7007603d406a811501f212ec25b813b1532281208ac0f9014e00ec03280f5096e003c0aa8487081a01ec1bf830901aa25ac54e40f9801e00ec243840d00f60dfc044808704da05540b3813701f206c2053c03b090e103403d837f02aa003c0b380a7011204dc13380f9826a0542053c03b001e055404c803b00ca03d40aa848702ce054449282870512029c0f2813b0a82035a070c55d0bf102b630a803a80cb00ec2438155001e02640a640638076121c00786ef00c60554206807b070e0262031c03b01f2080c13c81fd043a158426d403f867e0b3a01dc03f007602b4032807b00c6107408a82790b0207fa031c0630076019403d80ad007e1594456816501c2045608a806300ca00fc25d84b7110e03fc08b4165822a018c01d806500f600fc25d84b70836128c44381178e6a238c08b834d11c9045e25b87350a05045601d80650223265c03d40638076019403d8997007e02b4032803b00f6044408a854d01be0fd425d811704fa24940a9856d0f7205940b58413075e070c0e880631065070e01f811704fa12ec0568065007601ec088811502a615b43dc80ab02ca05ac1d78413124a153406f83f5096e16ec22482ef03a2219441981c3021218dc31e86b70c42076c048875106e600dc05241db9066213c444836708de0cc20e1c16704221fcc55680d38a261352055c23d04c6097c06a406382ce018c1db80d480c709c4069804d02761fcc05580630b161d420b5c03f04fa12ec0568065007601ec088811502a615b43dc854d01be0fd40b388a30a42150c2d0819510de216c228886508ce0e3c0b541958432243c2c84165807e09f425d80ad00ca00ec03d8111022a054c2b687b90a9a037c1fa81670eda059420988a30ed614842a185a10ede119c1c7845102d70f2c1d386c70d99059613e84db1276065426a89cb0099054e13e841d0abe2a9a08bc03f015a019401d807b0222045c08ac8ad022904460b2886b02a612dc25d803f0e6a019447185bd083e053c13c856f0b6a00ec03d816702d6070c088808b082a075e11380d8838734446f98cbb1c2a08d44e6416b9b3a322459d8d8e82cb00fc39a84bb00ca12dc47185bd007601ec4cb844882a712dc25d803f0e6a019447185bd029a00ec03d84bd12c60d441cc41419116136a09ac00f037a0262096c00f096e076a08fc4511051045e2c08eb4822b))) (q (q (ReplayFast.packedGroup 6 0xf3c1468208844f2334112c23b046e3342109c4c309821314699420f80f60ca423d8304840b00b41a284df0552083c1828443059e063c206807b070a081427d42118422006c00a8b3884232e8400b8b02841f08340168588841b0d14167820986fe0ca20dfc2e500f506d60da81bf09fd08162d484be83ef145c2e88544837706ec115403180c200c41a6809d0292112a0f6c41300f50786079809483bb0efc14741db805a16da0ebc411167d074620781c387062cfa0dec34b00f506c62558d2c8313262469a416b82d6364c21d8d8282d710dc21c8d8a80fb06f403e8a6e82cb277426a41598afa03842b6827b085d05062458886827f056c141411f87ee047a09bc3af131904be0638a88823b03044af4117821a04ba08ac4710bc5043606f893e8203032434240f981921822057c4a1015d03be02c891681d70aa44e340e9804a240a070c5151239035613c8a9281a709e43dc40bd803e02f205dc1e3046502d623e8a46815b104c0af408781960bca03fc0c7119d012e0618956808715f428a854304d624ca01fc05b12c100f62b7856b07d6121c207807a80771314617402d815a00fc25d803b0096103c20585430ba200b420880430a8e00f420684a707ea14842c780b5044624ec04d802b008e070426a8a17009a13dc03f80bb010e09cc06987d50f4621044228813027e180407040d381a620dc44080d510bd034e2fe80d30f421f4c4198811027e038610c824d1d49034e06987b10f4e035610c833281a717f423c813f14861cb442d8ead043215ea05dc0430eae1d943b588bf0ee22d043b3407f80fe0ca2043c0bb021a18dc31f87270e16021c2bd88808177082c10c8808816b00ec025840d022902b601d804b081e103426d803b009600fc20784bb0816151c2a185d1015a103425384b70446070402684d50d3e17b428140b199a2132c66140ad881a10442078063808e018a050cb27034606945c6404b807612dc02580a1011227fc27f40a1801e00b4050804b809600ec0aa84830311022624184850a05012e016803b001e012c0448483014302740334089809600b403d80d100cf01e405d404b807612dc0258067090601ec034c37b09f9019e02586bd00ce01ea025c03b090a01ec519802d0076121403d85e512e617b40b3815509ee0df41bb833d110a0fc407d804b021e19e2025c03d001e0224149813b052600b401e800f011200ec242807b06c600fc290858f00d208f41d686310b42012c3cb87790fa21f8408e80e880971ba405086a3009604043d140a19022205c41185871025012e08e85c10d45010e0ab815b0ead00fe02580a1015a00fc02180f9016102b614380d28087175c01d84110816028402184bb096e16d407580d88143010c01f803b090a17940508229044602b2050c03b007e179424281670142102c06a40ad81de02b403d40b1896e02c403d4067807612dc0a0404b809600ec04d8067007e00ec24285e5014303bc03d40678076026c03381db097612dc543406781ae036c112836c809700ec04d80a1007e01ec38b80ee808700ec0b3802d0086019c07084bb096e0794135836d0b7600fc2da85e5022e104402580b5026d045e07d83ed11450386021804b007e00ec25b859f016b0554206807b01670e1427f404b94ee02ca021c0b50076010c206807b096e05541c284ff007d010e02182930096175c059807b022a00ea025ca41007d010e01d804b0822010c08b8136808700ec0258411007e12dc021804d0bda038403d81418906140a070c03f0bda12dc058c4fd06f6140a025c04b01620384026803b022e045409bc03f148201ea08bc0b304ca0282069c27101a50386017822e8097038402581c309ad038601f85ed050e02c401d84bb01c215ac207850d00f603e62eb80b281c30a2401d89e309b502c601d845709b502be25383eb03f60fa2040c4790289019e01d84bb096e059c556821b157a0a7c0f2856704d616d201fc03d0076003c0b3803f02aa120c070806701120df403d840b0822020406c88a3155a088c538408180ce00ec01f8155090600f400780e101120df403d841112b6103c031803f007a003c0708067011200ec241837d0101019e057803b007e0384241803d005a03e4058837d01a2019a07cc03b007e03e42418155022e055426c40f9815e059c07c86791d2a066207cc03f0076055425d84b705160a4c14c893b0db2175c72740af807600fc0aa80f9015e04dc49d8ebb0db20a2c14985d701a504de148813a815f00ec07c803f02ce00f407080af005a0df40078095171e02ec18f81a30fa902be241807b0816104405740f9807600fc241815501f2103c0c440f9807600fc0aa84da81e3120c03d83d506ad038601d803f090605540b3837700f6102c20888a30b3e036206ac411114502ee0b38c16816b02cc54180a0815f065c45140a1807612ec25b847b0c690206057807a807f003c016809d02ce00fa033c069171d00f601d84bb096e187c033808100fa00f4206838700f611ec24287150b7900f630f8067014202d403e803b02ce02ec26c84d5007a103c03d80b3044e035205dc61f00ce028405a807d00761ca405980b180f6102c44a40a180ce028430f8067005a00ec00780d1013a120c03d840b082202c204dc411013502c603e80d6814321f40584079899630c2033c03b00ce) (ReplayFast.packedGroup 6 0x7b20e2c02d124a03f425880fa827b05ac01c802d027a03f407d81c5096207920f6c031005a08d411b8d1283cb00b412284b70a06070e6038c450f5a317a0b5c039005a091400784b702d6070c04d87630f3e079440d844d038a11fc40c80e50a062fda08ac1150fed07960168245001e070c3cf84bb083e0e7c0f281ed0fee038c5f3822b8f5a2fc20f6c02d048a12ec1cf84b70962140c60387ad1889079601684b717f6038c3fb853918bd07460188235006200b411b8c6a838b00b456a41c389761e0430a839e82d700e40afc02d089e091404d881b026a04e421d814f8872310209ccc49086e314a09ac02d048a113c40d8c0b180a10d4601409b806200b411a8237181500e6016800f096e00e4454830d0896120407e802d001e12dc4548ed5061a112c23f841f096e140c024803080cb28440f781311165018e0188c51186a0e445fc4049805a30f462f8c4d17ee08dc4e64039896e003c1868309087e018c0af807b0706011c146816703660b3c5558397075a221c02480fd00ca29e41438293052207f40cc8a1100722c4a032c383008e059c1c08aad026a261a031c4b7001e0c244b6899701360eac55580d9081e04e454b8062806300b400784b702d600c4032814f184a070c18484ff0a060e0423f807b132e112a0e1c14f184a0194018816b005a003c23e80b50896265c115414f80ca00c401680ab089605ac0a789970379053e0328031005a02ac225816b022312dc007830901320e0c08840ab801e2b9a032c03102d600b4007847b0896019417c80ab013a02640e183d3029e0a1c0cbca97013502ae0b5803100ca0be4016847b089607441cb84bb096e059c61284ff0a060e040eb8b3f04ba17d4143828901b207942a1880f013501960b58031005a11ec22584bb03da01ec55d800f096e0c240aa81d1072e0194016824502d600c423d844b072e07b412e807b07a6080c0e284a5029a003c25b830902aa074426a84f704fe143c26d84bb1576065c023804d015604e404d41c582d600c4016847b08960e5c0f6825d00f60f4c10183cf09762aec00784b7061205540e88245140626a412181c509b6093c048827f04a22bcc555425182d600c4016847b0896074400784b7061205540f6807b09762aec1cb8064849f003c0b388d7008e093a0e2c00f0516071446b424382d600c4016847b0896003c25b830902aa074426a41ed801e12dc1848247067230920e8c47b001e12dc207807b03a208ac1238c2483a311ec207807b001e12dc17c81d10702026427f8c24834b06cc3e840b186f207b2018c263005a0914018881b047600b41228031103609ac0b584b7001e0c3413181a50fb612a4438859304d221d2018c16b044a12dc007830d04c600c421c8d8f069a3082018c271005a0914058881902d60894121825119ae0f046318bfd0062336a138c16b096e003c186826304d6165c2ca823b034a09c4134c311091209a41a68bfc84e300b444184a90fc5069601681a50e0909a6058816b096e003c186802d0976059c2f988bd11de0a2420a857f083a228a121c4b711d6063c61240b182d6003c25b80b104a223ac1218c24816312dc007816b05fe1044207830d02aa0ecc112832b04c600b4122816701621d740078167087210ac2198d6b1a3a007c11d80570052204441087630e1e0b5c06085ae84a305ac1128263005a091466982511af2099e21c881a844b12ec00784b7062e0e7a0b5c263005a091425d822504ce05ac0dc8269095a09c43d68cd284e312ec1ce840b052a254c61241b9805a22ba0b5c267005a35dc0b58947089a06e2133c225005a12ec13484ad09061134133827104e7132c6b44271844a12ec0168269095a120c226826707660cac131802905921a84357895909963342134c02d048a113c131816b04d2206c133826f898a1c120b5c02d089e091466a826f02d6206a0dcc02d048a12ec6bb826f143606e464182031b1207d43fb426f84c608ec66a422584de099c265822484df00b4226847f044a12dc0b384cb0a063482112c263005a091425d84b7044a33446b488150f5a113c226847f08f6251c40c8d67058a35bc40884fb099a03b42b4836e84d700b44134269886a10ec66b426784c600b4122816719861eb468d426589762aec1e9888701f9098e01681671a4e13146cd4261819614bc299871084bf0f9c081425d8a3a2b0421f839c837b0cec0de425b9cb239240c1422b89be0c2418583390455095e0f88ab284ab00b4565425184a208d411d8d8084a3334c11b8cf6817f0b84030822b060e0a3405f424f8512066205bc3e3016d093644f80da817f026405f828b1251092e0168ec6848f0184571424187ae01ea0dfca49037e0b4211fc4c31a3d08365128ce6815b091c05642058986386a0dac4c31a1505ee67584c119cd02ce00e801915f502b6056838d040a0d1426f820d060a229c0c740ad815a090c1a282cf00be137c05984d102f623840da42098986252a056c209015a259a11ec4c3189508ce2618d8c81670d1426f84fe815b02b41a28ed5059e0f3c059822a815b02b457c8a0f045f131c2618c56841f130c6cb42098412083a059c34509be02ca115c43f00f5083e57c8c2c815b0d1426f82cf031e0f6c1cb80ad060908261a284df04120c2402f82cf031e1034059820e8413063c1a282cf07b6)) (q (ReplayFast.packedGroup 6 0x18c01c84bb037a23bc017841d03fa09e4034406581be00b4122803103de1fdc1018063007212ec1cd8065037a1054477406589760e7c21f81110071018e01c802d048a003c03184b10a6a20943cf806507ea1044207876310420864033820301be020432c863b0211019e0318039001e14d404e8065010a0a1c01684110816120c04a80d100cd02162078155010a033c0fe4085881e05541ec89a309b5019e25b83d101e2112c1858a9701ad0196007809d01a2120c03d4063805a091403287610fee00e4018800f03de060403187bd01ea08a40e3809480cb00b412287f7007200c425d8167020a056c105806701f6100c0a38943104a17f4042807b00ca11340f8818110361ef4235809b07c215ac52a8e7f0e66264412481a103761f4204dc02d1c12387421d8d10810b00c4016824507ea0f5c1ec83d3081e103422588211022206c2a8809b010a33b46ed84391b89026e67a8df9087237a2042c20b05b2029a033c02d048a1fdc01881ef00c5019600784b7048e0cec1c1809880c7059c023cae918f100e60168245001e019c02380630c2a026c3b1879f010a1fdc0718bf7005a091404d80630072120c032833900f6103c0aa800f00ce1d8c02386150f3e02143fb80e3102200c405181f117f1028e41084bb0a9a15ac27b808b103d0216033802d048a003c04d87630072018c0aa8811080e011c30a879f0906019425882030ac220942a6882108f2086404283391cfe01ec396840b1d5a205c2bb84010a421a5c55487e6810b026c0168245008e080c01c806302aa20442418065001e12dc05c830b1026112c1cb8c31055a205a031c09b0072019403183490916011c033802d048a01a45fb4063808e01940338039005a091425d888700c608941cd80b50162026c409806910220abc5f64069801e03343b14063808e00e4033806300ca05ac03d806900e60d7c25d80850ad213dc2f881fd043a135a045c371035102160b3802f082a15fc4514073897616042b64069805a112c0338887008e00c4122820300d2074440d87f7022e07ac0f88439198101a650881310ed9018e0238065007200b425d818f066e0b4414d8221073623b42f982030116018a023c067007202dc01c804702aa29ec02380390906019c04280fb02a20a2c144815500f6028c2078068808f00e42418067010a03ec0a8828b051205540b3819900e6011a042c03902aa0194033808506fa0dec0b5804707c2136410e8ebb0516268a042c0390906055403d826507b2103c04280cf843a136a042c065096e003c01c8483005a112c185807b081e05540ff82870516065c034c06702f10196033803900ca01a404280b7828203f2042c48304820d62034c02d048a00e4033806500d2021401881ef0136003c3b187f7040602dc241848b019b2064072879e816f12ec1ac80b7164615a2042c039037200b412281d110362fc45f3843b17f501a603280390372019c0168245097602340e289f912c60e7403481d1103604d4115813880d300e4032808d13f200c4016824503de01a4258809b0fed01a601c8489037d019601c81b900ce00c401684a1094e0df41bc8069019e0714066895301aa2c9408a808500c90456023802d048a003c0e88a310ec6204401b874081ab26dc01c40cf80720dec25b84fd019b00e40dc81c280d3019c01c837d06f2011c1bd84a102ce0544144828b15b9019e01c84b700ce122c492814d01aa03d456c80cd036601a41ad406780ce03360668039006200b41228c0b046e301c1a48339034a01ec112881b0822105c6028819071e205a033c0cd007200b412284bb001e06e4024879f1036055c2368c031816050c5168435084e19545318c0700ce12b406781b302aa30041b1837d06f6204434a8741103e0b6c18040cf869e0cf40d940cd807200c40168245097608d40a780cd037206cc40d837906ee2044409811502421dfc067839d152a205a08ac039029e03340d9837b096e24940a680d509fa03d456c835a819b00c411a802d048a00e40a784bb019a2aec03d83791022089405a8813067204f2066c14f006208d401682450976112c0b5881b00f60fd42088417083a206440b8821071e0454090877f019a048c2a3852b189d04560a78031046a00b41228925029a035441280df0229053e0188235007200b4122848308fa122c0338819103604843bf814f069231341c780cf102d053e0168245006208d401c847d1036019c0eb87ad029d075e01c8067005a0914018823508fa04e440d41b380f60d64208841b05a1069623e81b282d700b400784b70942112c51f413d855e30c2091c7e70f32048c3f740678976229201cc039009300b41378826807300e40168245001e12dc0b3806706120c3402481b3064205ac0d24049805a091401c8067001e12dc184830d027a206476a841f006210fc23f8481104a140c3cf8c3d0092313406f83bf126106ce01684bb08962aec03d416b801e12dc18481670642028209ec16703ae0c840d980a10fa1019e09e802d089a11fc25b850300cd04f60168245102a00e440d813d08220794242807b02d617cc2ae8c4505e2261c409416b882228cc03d415f806207c473f413d89760e7c0af4039805a091400784b7007205ac09e81c50a0607b43cf8243038700b412281c2848700b4240844c83db05ac0e284b70a06) (ReplayFast.packedGroup 6 0x14b444c40a78afa1454053851500ce0d741f384f901c1029e1ae83e711dd003e00780ea814b003c4464083801e020a051c00f1d2d027e00788e88137003c2cd4099801e38a2048c00f0a6d023e0078624811b003c75b4013801e004a045c1cf0e11021600782ab1d2e0eb431885a5137102060b789d8805b00b4168407792ea331203ac977041901ce710818280d307c44ec8617039e1994034817c80df064c0db807515a20b8c0478a2280d306140c14067801e0c0a032c47f0b561132031c00f097d01260c2889a807f00fc671402d805a0b3a01fc4c319f100e60078588806f00fc4d68e6a806b08dc3074031899635c2017ccb70986326a016c3cf0529003e0248039005a091425d800f006a00dc03380650bde17c403b807b005e207c27b809d0e6a0f640a989b2805f00b412280370976019c01a80650bde00e403b807b0dd6205c1fa87f70a9a00c400784b70a0a13fc1a681b9103607bc0c087bd00d21d0404881c10f3e11b40a280630cb200bc1118ead104210043f34069805a091403387f7006200d401c84b70a0a13fc1a684bb006e01942f7807700f61bac0dc81ef1036180c40b85f10a9a003c04f815d06ea235c08f83d910310196016824500ca2092033c037005a09140078065104a12c42af88191042019c06987350ec607e410c815b0e6a037c30083fb006e00d42f885ef0a9a00e4016824500ee01ec0348815025a11bc026824900de20444b684130896205c40d838f07962644369406f88de0b1419a86d1079901a60ad873501be180401b854d006a00e40168245069a13dc04881b9103e1d0440d83750116047c4088413102d019e0168245006e0194412855f096200e401a85f1001e019c0fe80fd013a025427b81c709ad019e007802d048a1e7c032882509622064103821f0ec601a423981450cb218ec32840658bb200dc2a68035007200b412284b700ee140c1a68355037201ec40d846b1cfe1cb47568581005a091401a803906aa01ec01b854d0976003c4108569082210b43b14037806a00e4018802d048a12ec25b8167006e13d436480770a0601ec1a6809107ea06e43a0881b02ba01943fb8535115a20642568207005e086c52a882101da01bc3f34065805a091401b84f5104a00d425b850300720d340dc881b08d61b2403b807b07ea13f401881f103d2060473f87bd0e5a133c7568579104100de0168245006e2094007879f006a00e4018809d012a03441a68355011a06e448c85f507ea206c3fb8289051611b4031810d01c60764208876080c700b412287f70062003c0b381450cb218ec0f481810f7a071c0cc861d0ec500de007802d048a1e7c01a80390bb200dc03187f70406037c04086590c760274068835500f6019440c80fd083a03b2032c03500720d5403d83f5005a09141a681b910360d4c06f87f7001e059c1d980f7081e0f4c3b1882114aa126c10c810b0c4e2972031c00f005a09143cf8479006207cc040865b0e62057a01bc00f005a09143cf8479006239fc398865b0102037c1018698806b00e40078035013a00b4122803700ca17cc41280631032019c0768555005e22b43fb4067806e066a032c037006a0194016824500c6206401c80310976019c3fb8a27104a1554039848102920e7c40d8117198210e46584073805a09140318819006a019c3fb8039144e20942aa8065001e24c43cf4037806a018c01c84bb001e00dc03389790add019e01c89d50292019a01bc54d006a018c01c84bb006e15a40168245007200d401b882500c6206440a846f001e026473f872f0d720cd44088387083201ea01bc02d001e2de42fb403580c600e401684bb006a00dc2b78489117a09f4068807300f500de0168245006a1fdc0328063103200e402288250aaa00dc1a5848b0206094a01bc02d048a018c40c80350fee01144128555006e00e404d81bd0109026e01682450fee019403180310976107420a80ff0736045c6608cb10896099a022c4890be500de0168245006a208401b876100c620643fb85530072011404281130379021601682450372026c40d406f8c0207540e98944808b00b41228063103200d43fb855300ca32ea01bc02d048a018c40c87f70aa60fec0328167020a03fc63e84c9032900d6032802d048a018c40c80390062003c0b3806f012209e40338741117a03cc41287630bfa00dc0ff89a3005e086c3de8045104203b43f3803504b2074c5a14037805a09140318819001e01bc03380f30ec60ff401c8279117a209423880910e82122c03284bb0a9a23bc110881106e600dc052862b027e1c9c36585df07960e34211844b103501be032802d048a018c40c800f0f3e11cc04288bd104a020432d873100de27841014085805a09140318819001e1e7c2398065007212ec144827b028a209406880950cb61cc4042820301fa06940e3839f1036028c20d841d09b5028e01c802d037a0a5424d809b077e2e64680843b1bf90216412881908e601be2a68e7e80cb00b41228063103200e401884bb001e059c06f81ef0fee080c223806500ce01a44ea821f065606e425688ef03fa206c20e822d050e295414a8095093602a41e081af02762f646fe87d10efe01bc0834067840612ec39a82790ad200bc0fe4065805a00e400784b700ca019c18680ab0895019e06f802d048a00c40f787f70406)))) (q (q (ReplayFast.packedGroup 6 0x8ec02c4149878e284c2204145920e02fa098c2ab0131049604c80bc8213107c05b8d34820b0aac03040a18142049a05ac0b501f101ae1768164804710dc064802300b6005454d8af10202190c33a806a816f0f8457b405980a6016400a8e6e80b3014c46c400381322e8a000c4cb006202dc06582ef017e00040018b5f1bb6008421a803700b201d2001c031016e032c001802100b60202001c1f105de02fc5b084351dc62c6448a8b5a80030004001801716be0206084808080e701cc33740a3854e0b0c26380a30a36247a078c23701d102fe05f806f00e9037e37c819c817f02fc06f806f1a92242c60940e983de00940c740df899602fc615890b1b6d02fe479806f016f001405b800512cd02de06f8d2c816b0ae4080407f8d0639b449c8182805b131c2658d4a800b00b400283df14921a4c1f2404b803205c2016c131005901162618d9a805b00b400280451216012c26184cb13622b4c68f404b9ada13142608d1915a635c2022c02d005f04146b7402d800a00b405a82d2805b00b4017802d1a22374c08e801f00320aec6b0402d805a012c02280bf03e2080c0df8245192e319c65e8aed046a29ac26184c713161a0433e85db0c8a1bec03f843b195501fe03f8145024a08542ce404b817e32ac0c58cb2805b02fc016804b099602dc078806f098e343c5bf8019023902de05f802d016d012e0df8025018607c4113804b01d206f205fc00502920d1c50382cf036e0f6c05f40459352011476a41bf80b6015c01f41bd9b6e34c4674805b046a063a016c02d000b00140568c3109863152002c005030106e626384c31c0506ce6da84c11b7106be2618e048353006400e8b04834334dc00e8bac833734ac0c4c4c31a8d060661584c31885054664884c3195101260c48180800b0124037800504aa0542024c0050092066412a8c30833300644964005826200120c7c999033e2342002c1a1009200141ef818f0336299c0cc8c3717fe246c35989a512b106960b88015172d068600283df0d1100160d0806f000a0124589801917d90686002804917d2007c5f64005800a01bc0028ad30221066e60e8019162d066600c84c7163906560598b87002a2c62002c049000a01d40ca8c0f181a306c60c82391cb20af434081978d6603ba0cac01f186a03a460e418f831e2c5400f8b18831f005c00c8c0e8313006400e8b0083032d1c00a8bae82fb13046ec417982f22d8400e8b1082f3005400c8bc682e32cd400e8afc82df05bc5af801d161d05be00a80191789058e2608bbe8213001400081f102e205dc4e7818281d307bc002817102ee273c074404982220bbc0b18049021104461178c2f098230ca024c14d02de016c0a68111009218120b7c05b02ba26c460e415f8c82057a0b1c51902c505ae4d88e8a82cf375c2608dcc82bf32642608c9482bb18140c2817d039e23da0adcdd1098237220abc4c3158d05560be8a8f02fd054e2608d6c82a300c460b408f811e06220a7c4c31c31053601d8134820705342658102829b31ec2638c6e8293127c1e781be80f3084c0a480791a5d052626384cb1ab1030663f80c119a1050e18a80ee80df0a9c03780128283031c03a413f93fa347a09ec515122102f605e8210806305a4018413982ae199a05ac3cf016904d64f58c14816f138c05b41318a3a0f72006c05901920032035c06b033904b621b8059046a1b944f8807e824736142618d68816b0f6c05a411f80b6044e0c380170c09034e302816f11ed00c62658031098a09546e44067818e010630b8a8a805b0104016403181c6019c01880fd00e9019e0188075023e016421b80670052080406984c507660484265807912563732033c4c5024226fc26e84c50a2e019c0894121898a132c6e4411f80ee03ce262860a806301dc079803b0036007c6b48baf013212e4018801f0076005c5a3801b175e01746b780a9023e35cc2f2857d01c215ac29a8094823f10146b640f380ee01d4079827300ae00a4064843712c2034c265832b1ade35cc08ac4dd0bca140a079c1150996359c153809101e5045e28b8066822b132c6b740f789ba146c2f288f501ed00c626480308227132c6d44111983a04362618c22801b003435a89aa8217130c6fd410997da130c5fa41078992132c6dc410589863652081c4c9193102063068e2103e202040c140ff8556076a07ec17502ee1c6207dc65f01d103de2f2851b09ba237207ac2a703b503ce2648d7081db08cc6b540a183ce23c201dc4cb0075027e2658da480f313246e54077813e01e403b81b080f301e4173407781da028403b40f1898e357a076c4c50142132c673406180c2004a075c5bf1a510286041803900f20284607801d17090286075807901e200a40768a8d0cea028446340f180f230440568c1681db01445c240a380ce028c6a140eb80f2346403c823e81cb076c6ab40e38996037e2628dbe81af132c2628d6c81ab03241d0838f049901e601c8078811f132c0474079810601e2047c4c51b9901e627082a900f200a42658b87183a006c097864f186a023c61940d3877e10c2068c021163101e60688351015a01e2068c2a909c2092c26484c51bdd033e26584c51b5103362618e1081730f0c46d40b78a32019a05ac07b05c200b2058ce211c4e179426e80291ca2079c2b988d50a0502ae0e58e310cfa) (q (ReplayFast.packedGroup 6 0x1ae025806b00da359c6ba8d691ad602fc0468435168e012401081e5006d01b6035806d0126370c6dc8dad1786032c02d80bf16ba33ac01080151201024e025809317722ef45e38b9711fe241448a8bc08127014c0498da7017e2d5c672809b80420842049c0530196022411b8093086a141c339819d033e05fc0e780aa8127012c6d280bf16aa29740f5803e8113012c6d880bf16c205e44a48cee80db30cc0eb806b170e30b40658089046e30ac21a85070d6219cc106819d185201b405f80d10c2502260258c3680d7012c0358dd91ae2370c6dc8dcb03d22f0a035c15302c6012c0148053098236fc6da8dcf019610d411b82610a0e27a4358861300da0832026c3ad15e9012e02582550099018e0f8818e809b012c0ab851f05560eb431883bd11362ad42d280628097013402580ec809b01ac026804b098605ac3738d9480d701ac026804b098635ec01480b519b101ae026804b098605ac0448d84809b0134035804b1ada062c6b980f51add0136035804b1ada01340c58d72809b012c026816a80d7012c6b4808902d5012e049806b0096130c10486e71c19024e025809300d636fc06a8bbd014a026a06ac20b16ae00840d380cd802a070c67240bb807202fa049c06b0096024c2618209040e37ea049cdb3015a3702037c01d00322c1a025c06b00de024c025805b0416032c05284c70986066410c80ba809701ac049808d00de01ac10580cb098e130c02580bb00421a6c3738b768177185c48d8d070dce3422025c2bf009502be1de889b03c60cb44cd409380d6026c052809300de016c035809b015e08d407088ff12361b8432283b301aa0b4c0f1815a815f339c0c58cec812701bc02d806b0136024c10580cb054e076c64b815d01d208d40d24093854e004c47c835d0656024c12f81e70dca33a204dc06b054e30c40488110811b013c0464087809e004a03fc053170d01be035806f014a0a9c009805f030101be035807f010e01bc04d8bd280df01bc04dc4e1010602b408b84c718b501be03780cb007e246c469802116d5021e03584c300ff01fc04d80af010d026e04d8db4815f02bc01f808317fd02be03780af010602b461840af96aa36ec0108015025d01fe03f80879776020c5c3407f854e004c027806f00fe1b9c08b84e11b6d01fe2608b5d19d6008400a8a8d123501f6029801d149901ae035807f1136064c0c2804d011201f404380af0176060c33284c31bce2d946ef80cb0032016c30b40bb80422d8c0c58b64815f01342618df0810f01fc026806b011201f46d28da9031636ba03ec0291136061405780bb00fa0e8406680870306198433184c30ce239043038cfe819b03dc066407d83c6145c09b80910022226c0c983bd03222ad42a380db01b217440dd807d1cb6051c04a40f7835e02d40da40bb8a2e078c44d8185005203dc0c186630dfa02ec6d9818b1b7d03de05784dd0a2e078c44d83bd1b76371407b8ab50a8e17442678e8d037503de1d08ced01c323fc35f40af8a2e078c44d818501c203dc05784c31c1903de28b81e3113606140708e150052382405a8d1081c300a46e981830cc2198c3388e410dfa181c67280bb83e2021c1df83a111f501ae03f806b01130aa4270824a80d7022430c8c28809b226c0c6819303c6145c0c889330afa01ac1d7856503ee1794026856b03f602ec53f8312811301fc44d818501ee022456280e1015e08f2070c4c318b1022626e85e501c2022408a871706b103de03f889b032606340c281e3032201ac6268c3118ba02be04382b3118901ae28b89330afa0ebc0fb804d0bd203842b580af00d501fe10e807f0412059a03fc1110106055c0658167005203dc03f814e81ef13742f2822301ee05a4281832b037e3a242b983b3126d053e263814e80ff021c03f893482cf055c10f81110106032c112802902ce07c404383bf00fe1a9436186ff15b60b241ca855b0ab20ffc1b3846908a217f42948ac91d55089628d85e501ee08c40b48a75037e3a242b584cf143d088e07b85e509ba05a4281832b11923a2433440f78bca146c26e870701ee05fa0eec0cb005201fc0ee422180b6032c21b88ff123608d437086bf0c8a1acc09383b5074626ac34382f482af055c0ad421f8d5a36fa019c03313cd087610d82cd1b59086e26384c11b5108660108b1a842b008458f418f846a031c014818e82d30a1c0ef81688427020c5904211802a246c0638616841b10d471d41eb8a0e008454d40a38996028a0acc51502b1074601381ea834307440d041a580960692090c12101cd05a60c8829c800305a4000420b85de02fa0f9c51903e502d615f80b4840f138408b41ff9a5e006459e41fd801e039a0fcc51d00c507ce155806283db31d40028c708173031405c4023846a008a0f5c3c70de626ba0f4c435046e22d20f2cd6b01923342021c57d0a32150c02185d480cf015c03341d9966e0b6467240a18c86390405041738c2e085c340817283af016c4b440a19ca6032c11c8439120a02840e641d592ca0354482401b803e006c5dc4133898a04ca0e0c01b0381074e029821683a3007c00d8bc683970014067409f813e34e20e3c4c31c25071619589828387015c0638e6f118d059611b81648383014c7378164837b132c073417180b608dc75986810cfa1acc71d85011a790596029895480b3) (ReplayFast.packedGroup 6 0xaa4062808d1afe350c6fc8daf1bc607bc00f894e811b0f0440181ef13850226155803d04060a9c1f78089011a07241df880303e205b2046c2ab156d022615582a703ea200c1e383c3023102160428af30062021407380a9055612e400884b50552052c2f6809511c6239201ec03d026a0214046403d855612e4153801101522bcc04a80890e6a00f2046c2a90556113c03a824504de207415582a90c35022e054801103c22bca044c01104f20252043c0ad017d02160078031026901f606380cb19c901de007807680e703fc69a404d801e02b4010804d017e2d12026c04d186e003c2658134809b008405680bf16e201345a888f9000101c60078d29006236c2001c01f0005010602b804080870eb4042804280df0d1c05681b716b5000e09a801d000501b600785be80d701ac265800f027d01ae06b800f1a3101a6007807480cb22d4697404b80b6012a031c00f005200940f64061801e01e202fc05b1599015621b8126809b00840128b308097014c5e4404980ae014c5cb403f89be07ca01bc3e10a3205641cf40238142184a007c049001e0aac01b802301323072011c037001e008c0b54037809200dc007804b00aa00fc0264055809200dc0078023009b03744ca817b033e073c38c4049809a003c02482ab01320432024c037001e01240418023009a012c26380dd1b42361c5db8cdd033e0c5403e404d8096003c026803f05560264088404d801e008c01b80dd132a067c0e7871912a100fe04585d5075a078c38f4037801e0aac0268099004605ac007804b00aa00dc5698227007e011606180c718c900de02a804d001e00141558105013206fc01b8b5319c2026c5dc4037801e0aac04c8023020a06fc0148037008a05ec063891b00c605bc30b40378052003c0bd80c71236063c031861703ce05bc01b8065016d015600782ab009a02640078023009a003c082800f000a0bf40df804b00522544063891b0c2e1acc0bc82bd01de06a2026c04b001e00e40884049801e012c1178039877a18c4533804d04da11ec09d80390899011615581f8806f14741f0856e8047078c0aa804c802b00940f7860e801f00540078023010630b2011c02301060052011c23d001f0054011804514160aa400780611839003e154803700be026461880ad09be003c61481dd186900de154804b00c200da022c015008a020c08640458046226c0c98023002a00e404180cb077a067c154804b016602bc043804500420854109825715f501160348c61172208dc0e9403f82be03a402b817a806f0344065807f032a30dc3098611046e390433880de804700540418110802b00540768015009600dc1de889b030a067c0f18995027a008c01f805b038e08dc0ce866f1c42130c5b98e110042060a01fc0150215008e6e38db31b8a2d5c11b805b004201cc0ce4015809600dc1de8015113606140f18191027a06ac0118123007e01142618c231b320174052806d1af6321c4c1814711bd00fe44d8185009635d46b98c1d00da017463f80a5028e359c0e2809c8047012c01b83bd03c604f44ca819f004600fc02d8049040a0154010896e80ab016c0658069098600645be404981960ef40cf804b1bb607c411389988047032c01b804b03c604f44ca889b030a008c0498a72804736f45aa8dbb046e008412d4015804603b401b8023002a012403582370986078c4ca806f17ae078c4ca83bd033e016c0ce86750d661a74314804b062a015403e88bb00e20cac09480db07420b0416a81d9059e1252035c3bd033e078c5de899516ae00840664049804600dc1de819f03c6012c6e38bdb003a364c4ca8b750042070c6824023802a00dc0f18995077a067c011803f00920224261805b011a2e54580802100d5023618a807d19b1022601b81e3132a0ef40cf8015004600fc024805b168e00840358cd0807f10d402d8521046e032c2e1819d133219d433981f10d661b0438982f711b63b742cc836508de0e8422c82b907ee24cc5678eaa8047012c01180451ae9008e025803703c6265400a8023011a2882011c0cb0096016c5e38b610112008c6774015806e0ef40cf804b002a2f446c18e0100a608dc0ce866f1c42226c0c281e3009626545b48021030604f46ff4015806e0ef40cf81e30096265400a81a9015602e45d98b4900a60084035803e812708dc01f891b11fe191404940b982aa036c01f83a1124102ae0f1899500960ef40cf8a73002b2eec6b48dbd16aa014c11b80cb0042005410b4093837e075401f40378126082401b4093806e024c26380aa816b00a405a40ab841e02342224093837200da046c0e1123610dc15c8e328117077c0d6817e806f087c0d9808b006e10d402d804b02d6032c11b8111013202940468dcb0126073c38489e90cfa13bc44c409382fe067c0d685c30ba6113c2768872811b032c02d80f10982086c561822119cd022e0258dcf009605f203ec23b0876170a036c0fb017101ae064812a806f05ac035807d00da082402580cb011a016c0458be5179e10d405f8b0d0042006401b408b81960c540498237086a08342e186b1033e3904045817e8127012c6fb80bf1706345401088d3123502360658de117aa02fc046801d16de008430b891b007d01f6035820900da00a403581b9016a2e7c0258029016a032c03e83150d6a1a4471d406d898e))) (q (q (ReplayFast.packedGroup 5 0x8c00e82ab001e00a403581c3034e068c6ae80e51ab5008e028801d0046050c35a800f149a05040354023898601ac007801d005202240338d5b130207f46a340178122003c07380311baa0aac00780031862005c09280e7006200a4046823709920704011803702622f0a011cb5b0052019c11b808d030e096c67640179862003c073803100520044001808d0092089c01e81c109922f1401b8bc28007000c0078079007e048200ac0830269000e011804703de009400a80270006132c0028071001e02344a780928007003c00282ab0006005c5a98011000a30a2013c005001e008c00dc06d00f50056023802503de003c011808d000a012c00d86170d023acc00a868d098e01ea00ac00f000a009c0188d41002a039a013c0051bee00546fa401b801e00141558003003601ea011c02300c2003c00a80e70062011c0f78027011a132c5ad8db700b600b4069804500220682022c0150062317a016c05b046e01144a74023808e008c016801500b6003c08980e6805b011c011800f023e00b4260802b03fe0214034402d823e039c0f78027011a34cc12a8019129e018a011c00f0046041c0168d2a8047008c07384cb1b6d011e02f804702a102560078134808f003c081803f001e011a048c00f0379017e007805f05de131c26580e7002a31ea02fc091011a016c0148c6f0062327411b817302ea05dc02f4091800a323c00289b4811b003c0a0407b800a34a2031c4c709963592011c023007303cc0cd4015802a008e155809100710056021801500ea132c0df838d00d6018c063808d18e631f4011807a811b08d40df8005011a34e46a68089056e0742046c1ef046a031c0e68023800a0aac33d86811c4e1acc30b800314ce18c41d9841f058e0ac471d401580ea0014011808d037e34a468c8d2b18de08d40f780951a6a01ec00a867b030a389c2a58148812b08d469780ff1a6e073421d86810cfa14040cb408d806214641d6808c8127001404f408d87362b54507408b807e01e202ac0c900a901f603e81e4811304bc0354085823a01aa03dca6b00d5010607e8040808b05d44cc403d80520202011c0450181007e06480228023004404c401380260046007806b00220aac15382a9089e01d41228235103a294c24d8a5f003e00a403340118062039c008814d007a01ec14b8419118501ee01e8011010a07ec0a68e2d01161c5c317807a810b00440a6803d0112043c465808512b5022601880e6810b12e42f284d30ad500460a6803d01520aac1538011021e232c4ad8085081a28741f4862f012d02164e08a91095d00f615582a7007a0fbc1018085011222c40b08025054e) (ReplayFast.packedGroup 4 0x3400e800f0052001400c80bf120e00ec006401f806a01aa00dc00d030e2d62007c00f00d60034065804100e9006600680150052001426480210996295c0538b5c802b00c4006c00f000606c400c800d002a34aa00cc01503120036177800d003201a405a8005017e18e200cc069026a003459c8011174201ac11a843700c90036073806b026a00ac0108069046a10dc00f84dd00322a14006801b014a017400283611a6a04b40f3857307661b8435d8e27006602c2006c06b046a016c0658613010a040400680f90402190c1b2845907ee11bc09c80548033008405a8019000a0224051401f80d2008402d806b0046046c261801918ee007c6ae402380060bbc034843700d608d42278245103a0084015805b019604d469b8d2f00b22e840118c6f03de273405281708047049400f401d8006038a00dc00f0179005e0ba817713d1001600780cf01d5000e001803b012a000e00284c500d6000c0468005001e005c00d8237003a069c55c808b098600e40f8810911690076002800f026217ea00dc005001e005c2618d3700ee34ac2028072800b003c00d80051a7a04c45d38d2f003a333200dc02300360182011c1310265006e035808d001e014c0e58043007a023a00bc01b002e00ba00dc005001e072c00d401d803a008c01480888047)) (q (ReplayFast.packedGroup 3 0x1400480cb1b8900260358007001a000400b8172800b01ac00a800f13ed0006035800f001600040f88c35005200140a2800d00d6003c00081f1098a00845bd4001801e01ac006800b005200140008021001200440378b548023003400484c504310026006806b0016002400881650052001401080bf0176021c0378b8e802300540058029000a01346ea400980d600540058029000a008400486731c823acc5b0804d18be01bc05f400b89960032003c00d0996003403580190016004c00381f1003e0044262801a8027003400784c500ae342a008c04f0022004c03f40118022012200cc00d0996005402b8cee801f) (ReplayFast.packedGroup 0 0xd00d6000c00580070002001403e8080800b003c001800b00d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25637 : (runProg 6 (evenMask 217) (s25637,get4 s25637 0) p25637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h19 h21 h23 h50 h66 h67 h73 h74 h77 h83 h85 h89 h98 h110 h115 h116 h118
  have u19 := posOk (f:=f) (i:=19) ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mpr h19)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u87 := (R u23 Z1148 23)
  have u24 := (R u23 (R u21 (R u19 Z1149 19) 21) 23)
  have u31 := (R u23 (R u21 (R u19 Z1159 19) 21) 23)
  have u7 := (R u23 (R u21 (R u19 Z1160 19) 21) 23)
  have u55 := (R u23 (R u21 (R u19 Z1161 19) 21) 23)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s25637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4490,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1409 u89 89),(R Z5986 u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2254 48),(R (R Z7073 u7 7) u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7802,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z289,Z4726,Z289,Z289⟩,⟨(R u32 Z1632 32),(R Z6360 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2431 112),(R Z7344 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3560⟩,⟨⟨(R Z563 u67 67),Z5145,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1906,(R Z6720 u89 89),Z1906,Z1906⟩,⟨(R (R Z2838 u87 87) u115 115),(R (R Z7470 u55 55) u77 77),(R (R Z2838 u87 87) u115 115),(R (R Z2838 u87 87) u115 115)⟩,Z3858⟩,⟨⟨(R u23 (R u19 Z941 19) 23),Z5603,(R u23 (R u19 Z941 19) 23),(R u23 (R u19 Z941 19) 23)⟩,⟨(R u112 Z2070 112),(R Z6879 u55 55),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u116 Z3086 116),(R Z7704 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z4148⟩⟩,⟨⟨⟨(R u19 (R u1 Z91 1) 19),Z4542,(R u19 (R u1 Z91 1) 19),(R u19 (R u1 Z91 1) 19)⟩,⟨(R u96 Z1446 96),Z6076,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2300,(R (R Z7121 u7 7) u89 89),Z2300,Z2300⟩,Z3335⟩,⟨⟨(R (R Z374 u7 7) u24 24),Z4875,(R (R Z374 u7 7) u24 24),(R (R Z374 u7 7) u24 24)⟩,⟨(R u96 Z1656 96),(R Z6498 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),Z7363,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3645⟩,⟨⟨Z628,Z5203,Z628,Z628⟩,⟨Z1954,(R Z6747 u7 7),Z1954,Z1954⟩,⟨Z2946,(R (R Z7518 u55 55) u89 89),Z2946,Z2946⟩,Z3877⟩,⟨⟨(R u21 Z1100 21),Z5707,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2136,(R Z6949 u98 98),Z2136,Z2136⟩,⟨Z3134,(R Z7731 u89 89),Z3134,Z3134⟩,Z4214⟩⟩,⟨⟨⟨Z186,Z4610,Z186,Z186⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6158 u7 7),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2333,(R Z7145 u7 7),Z2333,Z2333⟩,Z3439⟩,⟨⟨(R u1 Z417 1),Z5056,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1734 u33 33),(R (R Z6550 u98 98) u118 118),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7397,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3704⟩,⟨⟨(R Z747 u31 31),Z5267,(R Z747 u31 31),(R Z747 u31 31)⟩,⟨Z2013,Z6803,Z2013,Z2013⟩,⟨Z2991,Z7536,Z2991,Z2991⟩,Z4006⟩,⟨⟨(R u96 Z1244 96),Z5760,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2204,(R (R Z6997 u55 55) u98 98),Z2204,Z2204⟩,⟨Z3163,(R (R Z7750 u55 55) u98 98),Z3163,Z3163⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4674,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1547 96),(R (R Z6306 u77 77) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2363 48),(R Z7172 u7 7),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3501⟩,⟨⟨Z513,Z5091,Z513,Z513⟩,⟨(R u116 Z1850 116),Z6624,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2724 113),(R (R Z7444 u77 77) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5414,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2029,(R Z6847 u98 98),Z2029,Z2029⟩,⟨Z3035,(R Z7562 u55 55),Z3035,Z3035⟩,Z4078⟩,⟨⟨(R u74 Z1352 74),Z5849,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2231,(R Z7032 u55 55),Z2231,Z2231⟩,⟨(R (R Z3235 u31 31) u55 55),Z7773,(R (R Z3235 u31 31) u55 55),(R (R Z3235 u31 31) u55 55)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4502,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1414 32),(R Z6030 u7 7),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2261 48),(R (R Z7080 u7 7) u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7813 u55 55),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z296 u66 66),Z4751,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1644 96),Z6374,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),(R (R Z7349 u55 55) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3572⟩,⟨⟨(R Z588 u10 10),Z5158,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1920,(R Z6726 u118 118),Z1920,Z1920⟩,⟨(R (R (R Z2865 u24 24) u52 52) u55 55),(R (R Z7480 u77 77) u118 118),(R (R (R Z2865 u24 24) u52 52) u55 55),(R (R (R Z2865 u24 24) u52 52) u55 55)⟩,Z3862⟩,⟨⟨(R (R Z1015 u24 24) u52 52),Z5661,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R u112 Z2076 112),(R Z6892 u7 7),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3094,(R Z7710 u89 89),Z3094,Z3094⟩,Z4166⟩⟩,⟨⟨⟨(R u19 (R u1 Z104 1) 19),Z4556,(R u19 (R u1 Z104 1) 19),(R u19 (R u1 Z104 1) 19)⟩,⟨(R u96 Z1456 96),(R Z6106 u7 7),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2304,(R (R Z7128 u7 7) u98 98),Z2304,Z2304⟩,Z3378⟩,⟨⟨Z380,Z4910,Z380,Z380⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6516 u89 89) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2482 112),(R Z7372 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3656⟩,⟨⟨Z671,Z5221,Z671,Z671⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z6769 u98 98),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R u50 Z2960 50),(R Z7522 u98 98),(R u50 Z2960 50),(R u50 Z2960 50)⟩,Z3881⟩,⟨⟨(R Z1121 u24 24),Z5723,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2162 u10 10),(R Z6955 u55 55),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3143,(R (R Z7736 u98 98) u118 118),Z3143,Z3143⟩,Z4230⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4626,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1519,(R Z6168 u7 7),Z1519,Z1519⟩,⟨(R (R Z2343 u77 77) u110 110),(R Z7151 u7 7),(R (R Z2343 u77 77) u110 110),(R (R Z2343 u77 77) u110 110)⟩,Z3451⟩,⟨⟨(R u1 Z424 1),Z5062,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6557 u98 98),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7403 u77 77),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3710⟩,⟨⟨Z768,Z5287,Z768,Z768⟩,⟨Z2017,(R Z6831 u89 89),Z2017,Z2017⟩,⟨(R Z2997 u114 114),(R Z7542 u55 55),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4022⟩,⟨⟨(R (R Z1278 u17 17) u57 57),Z5807,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2211,Z7001,Z2211,Z2211⟩,⟨Z3180,(R (R (R Z7759 u55 55) u98 98) u118 118),Z3180,Z3180⟩,Z4298⟩⟩,⟨⟨⟨Z263,Z4690,Z263,Z263⟩,⟨(R u96 Z1557 96),(R Z6315 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),(R Z7305 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3510⟩,⟨⟨Z524,Z5101,Z524,Z524⟩,⟨(R u116 Z1863 116),Z6642,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2749,(R (R (R Z7449 u55 55) u77 77) u98 98),Z2749,Z2749⟩,Z3823⟩,⟨⟨Z883,Z5459,Z883,Z883⟩,⟨(R u48 Z2038 48),Z6856,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3046 u115 115),(R (R Z7689 u89 89) u98 98),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4090⟩,⟨⟨(R u19 Z1362 19),Z5865,(R u19 Z1362 19),(R u19 Z1362 19)⟩,⟨Z2236,(R Z7054 u7 7),Z2236,Z2236⟩,⟨Z3250,Z7780,Z3250,Z3250⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4514,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1425 32),Z6046,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2275 112),(R Z7086 u7 7),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3321,(R Z7825 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z335,Z4773,Z335,Z335⟩,⟨(R u96 Z1648 96),Z6393,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2457 48),(R Z7354 u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3615⟩,⟨⟨(R u74 Z594 74),Z5173,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1927,Z6730,Z1927,Z1927⟩,⟨(R u116 Z2885 116),(R (R Z7484 u55 55) u77 77),(R u116 Z2885 116),(R u116 Z2885 116)⟩,Z3869⟩,⟨⟨(R u116 Z1030 116),Z5679,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6899 u7 7),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3108,(R Z7716 u89 89),Z3108,Z3108⟩,Z4182⟩⟩,⟨⟨⟨Z155,Z4570,Z155,Z155⟩,⟨Z1466,(R (R Z6126 u7 7) u89 89),Z1466,Z1466⟩,⟨Z2310,(R (R (R Z7133 u7 7) u55 55) u98 98),Z2310,Z2310⟩,Z3395⟩,⟨⟨Z386,Z4940,Z386,Z386⟩,⟨Z1725,(R Z6528 u89 89),Z1725,Z1725⟩,⟨(R u112 (R Z2487 u110 110) 112),Z7381,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,Z3666⟩,⟨⟨(R Z693 u10 10),Z5258,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R Z1999 u7 7),Z6778,(R Z1999 u7 7),(R Z1999 u7 7)⟩,⟨Z2965,(R (R Z7527 u55 55) u98 98),Z2965,Z2965⟩,Z3885⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5733,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z6983 u89 89),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3151,(R Z7740 u98 98),Z3151,Z3151⟩,Z4242⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4642,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1523 32),(R Z6274 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),(R Z7156 u7 7),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3456⟩,⟨⟨(R u74 Z501 74),Z5067,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6564 u98 98),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u116 Z2673 116),(R (R (R Z7434 u77 77) u89 89) u98 98),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3721⟩,⟨⟨(R Z774 u77 77),Z5304,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z2021,(R Z6838 u89 89),Z2021,Z2021⟩,⟨Z3006,(R Z7547 u118 118),Z3006,Z3006⟩,Z4038⟩,⟨⟨Z1309,Z5814,Z1309,Z1309⟩,⟨Z2218,Z7009,Z2218,Z2218⟩,⟨Z3191,(R (R Z7763 u55 55) u98 98),Z3191,Z3191⟩,Z4326⟩⟩,⟨⟨⟨Z272,Z4702,Z272,Z272⟩,⟨(R u96 Z1561 96),(R (R Z6330 u77 77) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2407 48),Z7311,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3521⟩,⟨⟨Z531,Z5137,Z531,Z531⟩,⟨Z1873,(R Z6680 u118 118),Z1873,Z1873⟩,⟨(R u50 Z2753 50),(R Z7453 u77 77),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3829⟩,⟨⟨(R u50 Z899 50),Z5499,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u48 Z2047 48),Z6862,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3052,(R (R Z7694 u89 89) u98 98),Z3052,Z3052⟩,Z4118⟩,⟨⟨(R u19 Z1375 19),Z5871,(R u19 Z1375 19),(R u19 Z1375 19)⟩,⟨Z2240,(R Z7060 u7 7),Z2240,Z2240⟩,⟨Z3255,(R Z7789 u118 118),Z3255,Z3255⟩,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4530,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1432 32),(R Z6062 u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),(R Z7093 u7 7),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3327,(R Z7846 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R (R Z349 u67 67) u87 87),Z4804,(R (R Z349 u67 67) u87 87),(R (R Z349 u67 67) u87 87)⟩,⟨(R u96 Z1652 96),(R (R Z6493 u89 89) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),(R Z7359 u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3619⟩,⟨⟨(R u74 Z606 74),Z5186,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1934,(R (R Z6738 u7 7) u98 98),Z1934,Z1934⟩,⟨(R u113 Z2927 113),(R (R Z7512 u89 89) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3873⟩,⟨⟨(R Z1036 u83 83),Z5700,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z2131 u73 73),(R Z6937 u77 77),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7725 u89 89) u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4202⟩⟩,⟨⟨⟨Z160,Z4594,Z160,Z160⟩,⟨Z1485,(R (R Z6150 u7 7) u118 118),Z1485,Z1485⟩,⟨Z2314,(R Z7138 u7 7),Z2314,Z2314⟩,Z3433⟩,⟨⟨Z401,Z5051,Z401,Z401⟩,⟨(R u50 Z1729 50),(R Z6535 u98 98),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u113 Z2518 113),(R Z7392 u55 55),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3684⟩,⟨⟨(R u74 Z714 74),Z5263,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z2006,(R Z6796 u98 98),Z2006,Z2006⟩,⟨Z2982,Z7531,Z2982,Z2982⟩,Z3982⟩,⟨⟨(R Z1147 u118 118),Z5745,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2198,(R Z6992 u98 98),Z2198,Z2198⟩,⟨Z3155,(R Z7745 u98 98),Z3155,Z3155⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4658,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1533 32),Z6285,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2359 48),(R (R Z7165 u7 7) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3463⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5071,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1822,Z6602,Z1822,Z1822⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R (R Z7439 u77 77) u89 89) u118 118),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3756⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5309,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2025,(R (R Z6843 u98 98) u118 118),Z2025,Z2025⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7558 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4058⟩,⟨⟨(R Z1333 u10 10),Z5831,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2225,(R Z7018 u55 55),Z2225,Z2225⟩,⟨Z3211,(R Z7767 u98 98),Z3211,Z3211⟩,Z4346⟩⟩,⟨⟨⟨Z281,Z4714,Z281,Z281⟩,⟨(R u96 Z1604 96),(R Z6344 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),(R Z7316 u55 55),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3528⟩,⟨⟨Z557,Z5141,Z557,Z557⟩,⟨Z1899,(R Z6696 u55 55),Z1899,Z1899⟩,⟨Z2827,(R (R Z7463 u77 77) u118 118),Z2827,Z2827⟩,Z3852⟩,⟨⟨Z920,Z5505,Z920,Z920⟩,⟨(R u112 Z2061 112),(R Z6875 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3077 u52 52),(R Z7698 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4130⟩,⟨⟨Z1396,Z5951,Z1396,Z1396⟩,⟨(R u48 Z2247 48),(R Z7066 u7 7),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3262,Z7796,Z3262,Z3262⟩,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4492,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z5992 u98 98),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2255 48),(R (R Z7074 u7 7) u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7809 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z293,Z4730,Z293,Z293⟩,⟨(R u32 Z1638 32),(R Z6362 u98 98),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),(R Z7345 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3561⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5146,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1907,(R Z6721 u98 98),Z1907,Z1907⟩,⟨(R (R Z2839 u87 87) u115 115),(R Z7471 u77 77),(R (R Z2839 u87 87) u115 115),(R (R Z2839 u87 87) u115 115)⟩,Z3859⟩,⟨⟨(R (R u19 (R Z960 u17 17) 19) u51 51),Z5624,(R (R u19 (R Z960 u17 17) 19) u51 51),(R (R u19 (R Z960 u17 17) 19) u51 51)⟩,⟨(R u112 Z2071 112),Z6882,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z3087 116),(R Z7705 u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4150⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4546,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 Z1450 96),(R Z6084 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2301,(R (R (R Z7123 u7 7) u89 89) u118 118),Z2301,Z2301⟩,Z3337⟩,⟨⟨(R (R Z377 u7 7) u24 24),Z4900,(R (R Z377 u7 7) u24 24),(R (R Z377 u7 7) u24 24)⟩,⟨(R u96 Z1657 96),(R Z6504 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),(R Z7365 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3647⟩,⟨⟨Z634,Z5211,Z634,Z634⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z6764 u77 77),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R u50 Z2957 50),(R Z7519 u89 89),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z3878⟩,⟨⟨(R u21 Z1101 21),Z5712,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2142,Z6950,Z2142,Z2142⟩,⟨Z3135,(R Z7732 u89 89),Z3135,Z3135⟩,Z4218⟩⟩,⟨⟨⟨Z187,Z4614,Z187,Z187⟩,⟨(R (R Z1516 u77 77) u85 85),(R Z6160 u7 7),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2335,(R (R Z7147 u7 7) u118 118),Z2335,Z2335⟩,Z3446⟩,⟨⟨(R u1 Z420 1),Z5057,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1765,(R (R Z6551 u98 98) u118 118),Z1765,Z1765⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7400 u77 77) u89 89),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3706⟩,⟨⟨(R (R Z748 u7 7) u31 31),Z5272,(R (R Z748 u7 7) u31 31),(R (R Z748 u7 7) u31 31)⟩,⟨Z2014,Z6804,Z2014,Z2014⟩,⟨(R Z2993 u114 114),Z7537,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4010⟩,⟨⟨(R u96 Z1245 96),Z5785,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2205,(R Z6998 u98 98),Z2205,Z2205⟩,⟨Z3167,(R Z7751 u98 98),Z3167,Z3167⟩,Z4282⟩⟩,⟨⟨⟨Z247,Z4678,Z247,Z247⟩,⟨(R u96 Z1548 96),(R (R Z6308 u77 77) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2364 48),(R (R Z7296 u77 77) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3503⟩,⟨⟨Z518,Z5093,Z518,Z518⟩,⟨Z1851,Z6628,Z1851,Z1851⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z7445 u77 77) u98 98),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3762⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5445,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2030,Z6848,Z2030,Z2030⟩,⟨Z3037,Z7564,Z3037,Z3037⟩,Z4080⟩,⟨⟨(R u74 Z1353 74),Z5859,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2232,Z7034,Z2232,Z2232⟩,⟨(R (R Z3236 u31 31) u55 55),Z7774,(R (R Z3236 u31 31) u55 55),(R (R Z3236 u31 31) u55 55)⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1419 32),(R Z6032 u7 7),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),(R (R Z7081 u7 7) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7817,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z298 u66 66),Z4757,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1645 96),(R Z6382 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),(R Z7350 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3575⟩,⟨⟨Z590,Z5161,Z590,Z590⟩,⟨Z1922,(R Z6727 u55 55),Z1922,Z1922⟩,⟨(R (R Z2866 u24 24) u52 52),(R (R Z7481 u77 77) u118 118),(R (R Z2866 u24 24) u52 52),(R (R Z2866 u24 24) u52 52)⟩,Z3863⟩,⟨⟨Z1027,Z5662,Z1027,Z1027⟩,⟨Z2079,(R Z6893 u7 7),Z2079,Z2079⟩,⟨(R u116 Z3098 116),(R Z7711 u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩,Z4170⟩⟩,⟨⟨⟨Z141,Z4558,Z141,Z141⟩,⟨(R u96 Z1457 96),(R (R Z6110 u7 7) u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2305,(R (R Z7129 u7 7) u98 98),Z2305,Z2305⟩,Z3392⟩,⟨⟨Z382,Z4916,Z382,Z382⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6520 u55 55) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2483 112),(R Z7373 u55 55),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3660⟩,⟨⟨Z679,Z5242,Z679,Z679⟩,⟨Z1977,Z6771,Z1977,Z1977⟩,⟨Z2962,(R Z7523 u98 98),Z2962,Z2962⟩,Z3882⟩,⟨⟨Z1133,Z5727,Z1133,Z1133⟩,⟨(R u74 Z2166 74),Z6957,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3145,(R (R Z7737 u55 55) u98 98),Z3145,Z3145⟩,Z4234⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4630,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1520 32),(R Z6252 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2344 u77 77) u110 110),(R (R Z7153 u7 7) u118 118),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,Z3452⟩,⟨⟨(R u1 Z426 1),Z5063,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1796,(R Z6558 u98 98),Z1796,Z1796⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7404 u77 77),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3716⟩,⟨⟨Z770,Z5293,Z770,Z770⟩,⟨Z2018,(R Z6832 u89 89),Z2018,Z2018⟩,⟨(R Z2998 u114 114),Z7543,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4026⟩,⟨⟨(R (R Z1279 u17 17) u57 57),Z5809,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2212,(R Z7004 u118 118),Z2212,Z2212⟩,⟨Z3181,(R (R Z7760 u98 98) u118 118),Z3181,Z3181⟩,Z4302⟩⟩,⟨⟨⟨Z264,Z4692,Z264,Z264⟩,⟨(R u96 Z1558 96),(R Z6320 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),(R Z7306 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3512⟩,⟨⟨Z525,Z5122,Z525,Z525⟩,⟨(R u116 Z1864 116),Z6648,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2750,(R (R Z7450 u77 77) u98 98),Z2750,Z2750⟩,Z3826⟩,⟨⟨Z894,Z5476,Z894,Z894⟩,⟨(R u48 Z2039 48),(R Z6858 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3047 u115 115),(R (R Z7690 u89 89) u98 98),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4094⟩,⟨⟨(R u19 Z1368 19),Z5868,(R u19 Z1368 19),(R u19 Z1368 19)⟩,⟨Z2237,(R (R Z7057 u7 7) u89 89),Z2237,Z2237⟩,⟨Z3251,Z7781,Z3251,Z3251⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4518,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u32 Z1426 32),Z6048,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),(R Z7087 u7 7),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3323,(R Z7826 u118 118),Z3323,Z3323⟩⟩,⟨⟨Z341,Z4779,Z341,Z341⟩,⟨(R u96 Z1649 96),Z6394,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2458 48),(R Z7355 u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3616⟩,⟨⟨(R u74 Z595 74),Z5176,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1930,(R Z6732 u7 7),Z1930,Z1930⟩,⟨(R Z2890 u118 118),(R (R Z7485 u55 55) u77 77),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3870⟩,⟨⟨(R u116 Z1031 116),Z5692,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6932 u77 77),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3109,(R Z7717 u89 89),Z3109,Z3109⟩,Z4186⟩⟩,⟨⟨⟨Z157,Z4578,Z157,Z157⟩,⟨(R u21 Z1474 21),(R (R Z6130 u7 7) u98 98),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2311,(R (R Z7134 u7 7) u98 98),Z2311,Z2311⟩,Z3397⟩,⟨⟨Z389,Z4996,Z389,Z389⟩,⟨(R u50 Z1726 50),(R Z6532 u89 89),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u113 Z2515 113),(R (R Z7388 u55 55) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3668⟩,⟨⟨(R Z694 u10 10),Z5259,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z2001 u7 7) u55 55),(R (R Z6782 u77 77) u89 89),(R (R Z2001 u7 7) u55 55),(R (R Z2001 u7 7) u55 55)⟩,⟨(R u50 Z2966 50),(R Z7528 u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z3886⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5738,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2189,(R Z6984 u89 89),Z2189,Z2189⟩,⟨Z3152,(R Z7741 u98 98),Z3152,Z3152⟩,Z4246⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4646,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1530 32),(R Z6280 u55 55),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2350 48),(R Z7157 u7 7),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3458⟩,⟨⟨(R u74 Z504 74),Z5068,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6566 u98 98),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u116 Z2674 116),(R (R Z7435 u77 77) u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3724⟩,⟨⟨Z775,Z5305,Z775,Z775⟩,⟨Z2022,(R Z6839 u98 98),Z2022,Z2022⟩,⟨Z3009,Z7550,Z3009,Z3009⟩,Z4042⟩,⟨⟨Z1312,Z5815,Z1312,Z1312⟩,⟨Z2219,(R Z7011 u118 118),Z2219,Z2219⟩,⟨(R Z3206 u118 118),(R (R Z7764 u55 55) u98 98),(R Z3206 u118 118),(R Z3206 u118 118)⟩,Z4330⟩⟩,⟨⟨⟨Z275,Z4704,Z275,Z275⟩,⟨(R u96 Z1599 96),(R (R Z6336 u55 55) u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),Z7312,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3522⟩,⟨⟨Z544,Z5138,Z544,Z544⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6684 u118 118),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2754,(R Z7454 u77 77),Z2754,Z2754⟩,Z3830⟩,⟨⟨(R u50 Z901 50),Z5501,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u48 Z2048 48),(R Z6864 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3055,(R (R Z7695 u89 89) u98 98),Z3055,Z3055⟩,Z4122⟩,⟨⟨Z1376,Z5872,Z1376,Z1376⟩,⟨Z2241,(R Z7061 u7 7),Z2241,Z2241⟩,⟨Z3258,(R Z7792 u55 55),Z3258,Z3258⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4534,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1440 96),(R Z6064 u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2286 112),(R Z7094 u7 7),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3328,(R Z7848 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R (R Z351 u67 67) u87 87),Z4812,(R (R Z351 u67 67) u87 87),(R (R Z351 u67 67) u87 87)⟩,⟨(R u96 Z1653 96),(R (R Z6494 u89 89) u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2469 48),(R Z7360 u98 98),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3620⟩,⟨⟨Z616,Z5189,Z616,Z616⟩,⟨Z1937,(R (R Z6743 u7 7) u118 118),Z1937,Z1937⟩,⟨(R u113 Z2930 113),(R Z7514 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3874⟩,⟨⟨(R u23 (R u21 Z1044 21) 23),Z5702,(R u23 (R u21 Z1044 21) 23),(R u23 (R u21 Z1044 21) 23)⟩,⟨(R Z2133 u73 73),(R (R Z6941 u77 77) u118 118),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z3128 u57 57),(R (R Z7726 u89 89) u118 118),(R Z3128 u57 57),(R Z3128 u57 57)⟩,Z4206⟩⟩,⟨⟨⟨Z161,Z4598,Z161,Z161⟩,⟨(R u21 Z1486 21),(R (R Z6152 u7 7) u118 118),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2315,(R (R Z7140 u7 7) u118 118),Z2315,Z2315⟩,Z3434⟩,⟨⟨Z403,Z5053,Z403,Z403⟩,⟨Z1730,(R Z6540 u98 98),Z1730,Z1730⟩,⟨(R u113 Z2519 113),(R Z7393 u55 55),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3699⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z5264,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z2007,Z6798,Z2007,Z2007⟩,⟨Z2984,Z7532,Z2984,Z2984⟩,Z3986⟩,⟨⟨(R u96 Z1238 96),Z5746,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2199,(R Z6993 u98 98),Z2199,Z2199⟩,⟨Z3156,(R Z7746 u98 98),Z3156,Z3156⟩,Z4266⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4662,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1534 32),Z6287,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2360 48),(R (R Z7167 u7 7) u55 55),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3465⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5072,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1827,(R Z6612 u118 118),Z1827,Z1827⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R (R Z7440 u55 55) u77 77) u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3758⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5312,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2026,(R (R Z6844 u55 55) u98 98),Z2026,Z2026⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7559 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4062⟩,⟨⟨(R u74 Z1347 74),Z5834,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2226,Z7021,Z2226,Z2226⟩,⟨Z3223,(R Z7768 u98 98),Z3223,Z3223⟩,Z4350⟩⟩,⟨⟨⟨Z283,Z4718,Z283,Z283⟩,⟨(R u96 Z1605 96),(R Z6346 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),Z7317,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3555⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5142,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1900,(R Z6713 u7 7),Z1900,Z1900⟩,⟨(R Z2834 u115 115),(R (R Z7464 u55 55) u77 77),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3854⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5506,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u112 Z2064 112),(R Z6876 u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3078 u52 52),(R (R Z7700 u89 89) u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4138⟩,⟨⟨Z1405,Z5954,Z1405,Z1405⟩,⟨(R u48 Z2248 48),(R Z7067 u7 7),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,(R Z7798 u118 118),Z3264,Z3264⟩,Z4478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4494,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z6012 u118 118),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2259 48),(R (R Z7075 u7 7) u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7810 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z294 u66 66),Z4732,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 (R (R Z1642 u24 24) u31 31) 32),(R Z6363 u98 98),(R u32 (R (R Z1642 u24 24) u31 31) 32),(R u32 (R (R Z1642 u24 24) u31 31) 32)⟩,⟨(R u112 Z2433 112),(R Z7346 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3564⟩,⟨⟨Z565,Z5147,Z565,Z565⟩,⟨Z1918,Z6723,Z1918,Z1918⟩,⟨Z2840,(R Z7473 u77 77),Z2840,Z2840⟩,Z3860⟩,⟨⟨Z989,Z5649,Z989,Z989⟩,⟨(R u112 Z2073 112),(R Z6887 u7 7),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z3092 116),(R (R Z7707 u89 89) u118 118),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z4154⟩⟩,⟨⟨⟨(R u19 (R u1 Z102 1) 19),Z4550,(R u19 (R u1 Z102 1) 19),(R u19 (R u1 Z102 1) 19)⟩,⟨(R u96 Z1451 96),Z6092,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2302,(R (R (R Z7124 u7 7) u55 55) u89 89),Z2302,Z2302⟩,Z3339⟩,⟨⟨(R (R Z378 u7 7) u24 24),Z4903,(R (R Z378 u7 7) u24 24),(R (R Z378 u7 7) u24 24)⟩,⟨(R u96 Z1658 96),(R Z6506 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),Z7367,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3651⟩,⟨⟨Z643,Z5213,Z643,Z643⟩,⟨(R (R Z1972 u98 98) u110 110),Z6765,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2958,(R Z7520 u89 89),Z2958,Z2958⟩,Z3879⟩,⟨⟨(R u21 Z1102 21),Z5720,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2144,Z6951,Z2144,Z2144⟩,⟨Z3139,(R Z7733 u98 98),Z3139,Z3139⟩,Z4222⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4618,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z6162 u7 7),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2338,(R (R Z7148 u7 7) u55 55),Z2338,Z2338⟩,Z3447⟩,⟨⟨(R u1 Z421 1),Z5058,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1770,(R (R Z6552 u98 98) u118 118),Z1770,Z1770⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z7401 u77 77) u98 98),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3707⟩,⟨⟨(R (R Z749 u7 7) u31 31),Z5281,(R (R Z749 u7 7) u31 31),(R (R Z749 u7 7) u31 31)⟩,⟨Z2015,Z6805,Z2015,Z2015⟩,⟨(R Z2994 u114 114),Z7539,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4014⟩,⟨⟨(R u96 Z1247 96),Z5800,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2208,(R Z6999 u98 98),Z2208,Z2208⟩,⟨Z3176,(R Z7752 u98 98),Z3176,Z3176⟩,Z4290⟩⟩,⟨⟨⟨Z261,Z4682,Z261,Z261⟩,⟨(R u96 Z1549 96),(R (R Z6310 u77 77) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2401,(R (R Z7297 u77 77) u98 98),Z2401,Z2401⟩,Z3505⟩,⟨⟨Z519,Z5097,Z519,Z519⟩,⟨(R u116 Z1852 116),(R Z6636 u118 118),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u50 Z2745 50),(R (R Z7446 u77 77) u98 98),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3763⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5453,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2032 48),(R Z6851 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3041,Z7565,Z3041,Z3041⟩,Z4082⟩,⟨⟨(R Z1355 u89 89),Z5862,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2233,Z7035,Z2233,Z2233⟩,⟨Z3248,Z7775,Z3248,Z3248⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4510,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u32 Z1420 32),(R Z6042 u77 77),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),(R (R Z7084 u7 7) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3319,(R (R Z7823 u55 55) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R Z299 u66 66),Z4763,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1646 96),(R Z6384 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),(R Z7351 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3613⟩,⟨⟨(R Z591 u10 10),Z5163,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1923,Z6728,Z1923,Z1923⟩,⟨(R u116 Z2872 116),(R (R Z7482 u77 77) u118 118),(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z3864⟩,⟨⟨(R u116 Z1028 116),Z5663,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2083,(R (R Z6896 u7 7) u118 118),Z2083,Z2083⟩,⟨Z3101,(R (R Z7713 u89 89) u118 118),Z3101,Z3101⟩,Z4172⟩⟩,⟨⟨⟨Z152,Z4562,Z152,Z152⟩,⟨(R u96 Z1458 96),(R (R Z6111 u7 7) u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2306,(R (R Z7130 u7 7) u98 98),Z2306,Z2306⟩,Z3393⟩,⟨⟨Z383,Z4926,Z383,Z383⟩,⟨Z1723,(R Z6522 u89 89),Z1723,Z1723⟩,⟨(R u112 Z2484 112),Z7374,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3663⟩,⟨⟨Z680,Z5247,Z680,Z680⟩,⟨Z1978,Z6776,Z1978,Z1978⟩,⟨(R u50 Z2963 50),(R Z7524 u98 98),(R u50 Z2963 50),(R u50 Z2963 50)⟩,Z3883⟩,⟨⟨Z1138,Z5730,Z1138,Z1138⟩,⟨(R u74 Z2172 74),Z6958,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3147,(R Z7738 u98 98),Z3147,Z3147⟩,Z4236⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4634,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1521 32),(R Z6254 u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2345 u77 77) u110 110),(R (R Z7154 u7 7) u55 55),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,Z3454⟩,⟨⟨(R u74 Z497 74),Z5065,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1812 u115 115),(R Z6560 u98 98),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u116 Z2671 116),(R (R Z7406 u77 77) u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3718⟩,⟨⟨(R Z772 u77 77),Z5298,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z2019,(R (R Z6835 u55 55) u89 89),Z2019,Z2019⟩,⟨Z2999,Z7544,Z2999,Z2999⟩,Z4030⟩,⟨⟨(R (R Z1280 u17 17) u57 57),Z5811,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2214,(R Z7005 u55 55),Z2214,Z2214⟩,⟨Z3182,(R (R Z7761 u98 98) u118 118),Z3182,Z3182⟩,Z4310⟩⟩,⟨⟨⟨Z266,Z4694,Z266,Z266⟩,⟨(R u96 Z1559 96),(R Z6322 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R Z7309 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3515⟩,⟨⟨Z528,Z5127,Z528,Z528⟩,⟨(R Z1866 u98 98),(R (R Z6676 u55 55) u118 118),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u50 Z2751 50),(R (R Z7451 u77 77) u98 98),(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3827⟩,⟨⟨Z897,Z5477,Z897,Z897⟩,⟨(R u48 Z2041 48),(R Z6859 u55 55),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3049 u115 115),(R (R (R Z7692 u89 89) u98 98) u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4098⟩,⟨⟨(R u19 Z1369 19),Z5869,(R u19 Z1369 19),(R u19 Z1369 19)⟩,⟨Z2238,(R (R Z7058 u7 7) u98 98),Z2238,Z2238⟩,⟨Z3252,(R (R Z7787 u55 55) u118 118),Z3252,Z3252⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4522,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1430 32),(R Z6058 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),(R (R Z7090 u7 7) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3325,(R Z7828 u55 55),Z3325,Z3325⟩⟩,⟨⟨(R (R Z347 u67 67) u87 87),Z4787,(R (R Z347 u67 67) u87 87),(R (R Z347 u67 67) u87 87)⟩,⟨(R u96 Z1650 96),Z6398,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2460 48),(R (R Z7357 u98 98) u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3617⟩,⟨⟨Z600,Z5184,Z600,Z600⟩,⟨Z1931,(R Z6734 u7 7),Z1931,Z1931⟩,⟨(R u113 Z2921 113),(R Z7487 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3871⟩,⟨⟨(R u116 Z1034 116),Z5697,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z6935 u77 77) u89 89),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3115,(R (R (R Z7723 u55 55) u89 89) u118 118),Z3115,Z3115⟩,Z4190⟩⟩,⟨⟨⟨Z158,Z4582,Z158,Z158⟩,⟨(R u21 Z1483 21),(R (R Z6132 u7 7) u98 98),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2312,(R (R Z7135 u7 7) u98 98),Z2312,Z2312⟩,Z3399⟩,⟨⟨Z392,Z5001,Z392,Z392⟩,⟨Z1727,(R Z6533 u98 98),Z1727,Z1727⟩,⟨(R u113 Z2516 113),(R Z7389 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3670⟩,⟨⟨Z695,Z5260,Z695,Z695⟩,⟨(R (R Z2002 u7 7) u55 55),(R (R Z6783 u77 77) u98 98),(R (R Z2002 u7 7) u55 55),(R (R Z2002 u7 7) u55 55)⟩,⟨Z2978,(R Z7529 u98 98),Z2978,Z2978⟩,Z3974⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5743,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2191,(R (R Z6987 u89 89) u118 118),Z2191,Z2191⟩,⟨Z3153,(R (R Z7743 u98 98) u118 118),Z3153,Z3153⟩,Z4250⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4650,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1531 32),Z6282,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z7163 u7 7) u55 55) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3460⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5069,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1818,(R Z6568 u98 98),Z1818,Z1818⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7436 u77 77) u89 89),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3733⟩,⟨⟨Z777,Z5306,Z777,Z777⟩,⟨Z2023,(R Z6840 u98 98),Z2023,Z2023⟩,⟨Z3018,Z7551,Z3018,Z3018⟩,Z4046⟩,⟨⟨Z1316,Z5816,Z1316,Z1316⟩,⟨Z2223,Z7013,Z2223,Z2223⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R Z7765 u55 55) u98 98),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩,Z4334⟩⟩,⟨⟨⟨Z276,Z4706,Z276,Z276⟩,⟨(R u96 Z1601 96),(R Z6338 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),Z7313,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3524⟩,⟨⟨Z545,Z5139,Z545,Z545⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6686 u118 118),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2815,(R Z7459 u77 77),Z2815,Z2815⟩,Z3831⟩,⟨⟨(R u50 Z902 50),Z5502,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u48 Z2050 48),Z6868,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3056,(R (R Z7696 u89 89) u98 98),Z3056,Z3056⟩,Z4124⟩,⟨⟨(R u19 Z1380 19),(R Z5883 u7 7),(R u19 Z1380 19),(R u19 Z1380 19)⟩,⟨Z2242,(R (R Z7063 u7 7) u118 118),Z2242,Z2242⟩,⟨Z3260,(R Z7793 u55 55),Z3260,Z3260⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1444 96),Z6066,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2287 112),(R (R (R Z7118 u7 7) u89 89) u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3331,(R Z7851 u55 55),Z3331,Z3331⟩⟩,⟨⟨(R (R Z352 u67 67) u87 87),Z4848,(R (R Z352 u67 67) u87 87),(R (R Z352 u67 67) u87 87)⟩,⟨(R u96 Z1654 96),(R (R Z6495 u89 89) u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),(R Z7361 u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3639⟩,⟨⟨Z621,Z5192,Z621,Z621⟩,⟨Z1941,(R Z6745 u7 7),Z1941,Z1941⟩,⟨(R u113 Z2933 113),(R Z7515 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3875⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5704,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R Z2134 u73 73),(R (R Z6942 u55 55) u77 77),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7728 u55 55) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4210⟩⟩,⟨⟨⟨Z184,Z4602,Z184,Z184⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z6153 u7 7) u55 55),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2319,(R (R Z7141 u7 7) u55 55),Z2319,Z2319⟩,Z3436⟩,⟨⟨Z404,Z5054,Z404,Z404⟩,⟨(R u50 Z1731 50),(R Z6542 u98 98),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u113 Z2520 113),(R Z7394 u55 55),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3701⟩,⟨⟨Z724,Z5265,Z724,Z724⟩,⟨Z2009,(R Z6801 u118 118),Z2009,Z2009⟩,⟨Z2985,(R Z7534 u118 118),Z2985,Z2985⟩,Z3990⟩,⟨⟨(R u96 Z1241 96),Z5748,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2201,(R Z6994 u98 98),Z2201,Z2201⟩,⟨Z3157,(R Z7747 u98 98),Z3157,Z3157⟩,Z4270⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4666,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1535 32),Z6288,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2361 48),(R (R Z7168 u7 7) u55 55),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3467⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5077,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1840,(R Z6616 u55 55),Z1840,Z1840⟩,⟨(R u113 Z2718 113),(R (R Z7441 u77 77) u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3759⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5362,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2027,(R Z6845 u98 98),Z2027,Z2027⟩,⟨Z3031,(R Z7560 u118 118),Z3031,Z3031⟩,Z4064⟩,⟨⟨(R u74 Z1349 74),Z5845,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2229,(R (R Z7027 u55 55) u118 118),Z2229,Z2229⟩,⟨(R (R Z3233 u31 31) u55 55),Z7769,(R (R Z3233 u31 31) u55 55),(R (R Z3233 u31 31) u55 55)⟩,Z4354⟩⟩,⟨⟨⟨Z287,Z4720,Z287,Z287⟩,⟨(R u96 Z1608 96),(R Z6348 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),Z7318,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3557⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5143,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1901,(R Z6716 u77 77),Z1901,Z1901⟩,⟨(R (R Z2835 u87 87) u115 115),(R Z7465 u77 77),(R (R Z2835 u87 87) u115 115),(R (R Z2835 u87 87) u115 115)⟩,Z3855⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5508,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u112 Z2065 112),(R Z6877 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u116 Z3080 116),(R (R Z7701 u55 55) u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4142⟩,⟨⟨(R (R Z1407 u83 83) u89 89),Z5956,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2249 48),(R (R (R Z7071 u7 7) u77 77) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7799 u55 55),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4482⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4498,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1413,Z6026,Z1413,Z1413⟩,⟨(R u48 Z2260 48),(R (R (R Z7078 u7 7) u55 55) u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7811 u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z295 u66 66),Z4739,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1643 96),(R Z6364 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),(R (R Z7348 u89 89) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3566⟩,⟨⟨Z574,Z5152,Z574,Z574⟩,⟨Z1919,Z6724,Z1919,Z1919⟩,⟨(R (R (R Z2862 u24 24) u52 52) u55 55),(R (R (R Z7479 u55 55) u77 77) u118 118),(R (R (R Z2862 u24 24) u52 52) u55 55),(R (R (R Z2862 u24 24) u52 52) u55 55)⟩,Z3861⟩,⟨⟨(R u19 Z992 19),Z5658,(R u19 Z992 19),(R u19 Z992 19)⟩,⟨(R u112 Z2074 112),(R (R Z6891 u7 7) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u116 Z3093 116),(R Z7709 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4158⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4554,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1452 96),Z6100,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2303,(R (R Z7126 u7 7) u89 89),Z2303,Z2303⟩,Z3341⟩,⟨⟨(R Z379 u24 24),Z4904,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6508 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2481 112),Z7368,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3654⟩,⟨⟨Z644,Z5217,Z644,Z644⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6768 u89 89),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2959,(R Z7521 u89 89),Z2959,Z2959⟩,Z3880⟩,⟨⟨(R u21 Z1105 21),Z5721,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2159 u10 10),(R Z6954 u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3141,(R Z7734 u98 98),Z3141,Z3141⟩,Z4226⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4622,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z6166 u7 7),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R Z2342 u110 110),(R Z7150 u7 7),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3449⟩,⟨⟨(R u1 Z423 1),Z5060,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z6556 u55 55) u98 98),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7402 u77 77),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3708⟩,⟨⟨Z767,Z5283,Z767,Z767⟩,⟨Z2016,(R (R Z6829 u89 89) u98 98),Z2016,Z2016⟩,⟨(R Z2996 u114 114),(R Z7541 u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4018⟩,⟨⟨Z1255,Z5801,Z1255,Z1255⟩,⟨Z2209,(R Z7000 u98 98),Z2209,Z2209⟩,⟨Z3179,(R Z7753 u98 98),Z3179,Z3179⟩,Z4294⟩⟩,⟨⟨⟨Z262,Z4686,Z262,Z262⟩,⟨(R u96 Z1556 96),(R Z6314 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R (R Z7303 u55 55) u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3506⟩,⟨⟨Z522,Z5100,Z522,Z522⟩,⟨(R u116 Z1854 116),(R Z6640 u55 55),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2748,(R (R (R Z7448 u77 77) u98 98) u118 118),Z2748,Z2748⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5455,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u48 Z2035 48),Z6854,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3044,(R (R Z7688 u89 89) u98 98),Z3044,Z3044⟩,Z4086⟩,⟨⟨Z1360,Z5864,Z1360,Z1360⟩,⟨Z2235,(R (R Z7053 u7 7) u77 77),Z2235,Z2235⟩,⟨Z3249,(R Z7777 u118 118),Z3249,Z3249⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4512,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1424 32),(R Z6044 u77 77),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2274 112),(R (R Z7085 u7 7) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3320,(R Z7824 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z330,Z4767,Z330,Z330⟩,⟨(R u96 Z1647 96),(R Z6388 u55 55),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2456 48),(R Z7353 u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3614⟩,⟨⟨(R u74 Z593 74),Z5164,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1924,Z6729,Z1924,Z1924⟩,⟨(R u116 Z2873 116),(R (R Z7483 u55 55) u77 77),(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z3868⟩,⟨⟨Z1029,Z5678,Z1029,Z1029⟩,⟨Z2084,(R (R Z6897 u7 7) u55 55),Z2084,Z2084⟩,⟨Z3105,(R (R Z7714 u55 55) u89 89),Z3105,Z3105⟩,Z4178⟩⟩,⟨⟨⟨Z153,Z4566,Z153,Z153⟩,⟨Z1463,(R Z6115 u7 7),Z1463,Z1463⟩,⟨Z2308,(R (R (R Z7132 u7 7) u98 98) u118 118),Z2308,Z2308⟩,Z3394⟩,⟨⟨Z385,Z4932,Z385,Z385⟩,⟨(R u50 Z1724 50),(R Z6525 u89 89),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2485 112),Z7375,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3665⟩,⟨⟨(R Z692 u10 10),Z5253,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1988,Z6777,Z1988,Z1988⟩,⟨(R u50 Z2964 50),(R (R Z7526 u98 98) u118 118),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z3884⟩,⟨⟨(R Z1142 u85 85),Z5731,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u74 Z2178 74),(R (R Z6982 u89 89) u98 98),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3150,(R Z7739 u98 98),Z3150,Z3150⟩,Z4238⟩⟩,⟨⟨⟨Z194,Z4638,Z194,Z194⟩,⟨(R u32 Z1522 32),Z6259,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z7155 u7 7),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z3455⟩,⟨⟨(R u74 Z498 74),Z5066,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6561 u98 98),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u116 Z2672 116),(R Z7410 u77 77),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3719⟩,⟨⟨(R Z773 u77 77),Z5303,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z2020,(R Z6837 u89 89),Z2020,Z2020⟩,⟨Z3005,Z7545,Z3005,Z3005⟩,Z4034⟩,⟨⟨Z1307,Z5813,Z1307,Z1307⟩,⟨Z2217,Z7006,Z2217,Z2217⟩,⟨Z3184,(R (R Z7762 u98 98) u118 118),Z3184,Z3184⟩,Z4322⟩⟩,⟨⟨⟨Z267,Z4698,Z267,Z267⟩,⟨(R u96 Z1560 96),(R Z6324 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2406 48),(R Z7310 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3519⟩,⟨⟨Z529,Z5133,Z529,Z529⟩,⟨Z1871,(R Z6678 u118 118),Z1871,Z1871⟩,⟨(R u50 Z2752 50),(R (R Z7452 u77 77) u98 98),(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3828⟩,⟨⟨(R u50 Z898 50),Z5480,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u48 Z2045 48),Z6860,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3051 u115 115),(R (R (R Z7693 u55 55) u89 89) u98 98),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4102⟩,⟨⟨(R u19 Z1374 19),Z5870,(R u19 Z1374 19),(R u19 Z1374 19)⟩,⟨Z2239,(R Z7059 u7 7),Z2239,Z2239⟩,⟨Z3254,(R Z7788 u118 118),Z3254,Z3254⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4526,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1431 32),(R Z6060 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2281 112),(R (R Z7091 u7 7) u55 55),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3326,(R (R Z7843 u55 55) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R Z348 u67 67),Z4802,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1651 96),Z6400,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2461 48),(R (R Z7358 u55 55) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3618⟩,⟨⟨Z601,Z5185,Z601,Z601⟩,⟨Z1932,(R (R Z6737 u7 7) u89 89),Z1932,Z1932⟩,⟨(R u113 Z2924 113),(R Z7488 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3872⟩,⟨⟨(R u116 Z1035 116),Z5699,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2110,(R (R Z6936 u77 77) u98 98),Z2110,Z2110⟩,⟨Z3121,(R (R Z7724 u89 89) u118 118),Z3121,Z3121⟩,Z4194⟩⟩,⟨⟨⟨Z159,Z4586,Z159,Z159⟩,⟨(R u21 Z1484 21),(R Z6142 u7 7),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2313,(R (R Z7136 u7 7) u98 98),Z2313,Z2313⟩,Z3432⟩,⟨⟨Z400,Z5007,Z400,Z400⟩,⟨(R u50 Z1728 50),(R Z6534 u98 98),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u113 Z2517 113),(R Z7390 u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3680⟩,⟨⟨(R Z697 u10 10),Z5262,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z2004,(R Z6786 u77 77),Z2004,Z2004⟩,⟨Z2979,(R Z7530 u98 98),Z2979,Z2979⟩,Z3978⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5744,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2192,(R Z6989 u89 89),Z2192,Z2192⟩,⟨Z3154,(R (R Z7744 u55 55) u98 98),Z3154,Z3154⟩,Z4254⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4654,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1532 32),Z6284,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2352 48),(R (R Z7164 u7 7) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3462⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5070,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1819,(R Z6584 u118 118),Z1819,Z1819⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7437 u77 77) u89 89),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3735⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5307,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2024,(R Z6841 u98 98),Z2024,Z2024⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7557 u55 55) u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4054⟩,⟨⟨(R Z1330 u10 10),Z5830,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2224,(R Z7017 u118 118),Z2224,Z2224⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7766 u98 98),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩,Z4338⟩⟩,⟨⟨⟨Z277,Z4710,Z277,Z277⟩,⟨(R u96 Z1602 96),(R Z6340 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),(R Z7315 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3525⟩,⟨⟨Z548,Z5140,Z548,Z548⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6688 u118 118),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2821,(R Z7460 u77 77),Z2821,Z2821⟩,Z3832⟩,⟨⟨(R u50 Z903 50),Z5503,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u112 Z2058 112),(R (R Z6874 u55 55) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3075,(R Z7697 u89 89),Z3075,Z3075⟩,Z4126⟩,⟨⟨(R Z1383 u31 31),(R Z5934 u118 118),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u48 Z2243 48),(R (R Z7064 u7 7) u55 55),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3261,Z7795,Z3261,Z3261⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4538,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1445 96),Z6074,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2295,(R (R Z7119 u7 7) u89 89),Z2295,Z2295⟩,Z3333⟩,⟨⟨Z353,Z4854,Z353,Z353⟩,⟨(R u96 Z1655 96),(R (R Z6496 u89 89) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),Z7362,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3644⟩,⟨⟨Z622,Z5197,Z622,Z622⟩,⟨Z1943,(R Z6746 u7 7),Z1943,Z1943⟩,⟨(R u113 Z2936 113),(R (R Z7517 u89 89) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3876⟩,⟨⟨Z1095,Z5706,Z1095,Z1095⟩,⟨(R Z2135 u73 73),(R Z6943 u77 77),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3133,(R Z7730 u89 89),Z3133,Z3133⟩,Z4212⟩⟩,⟨⟨⟨Z185,Z4606,Z185,Z185⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6156 u7 7) u55 55),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2332,(R Z7143 u7 7),Z2332,Z2332⟩,Z3437⟩,⟨⟨Z405,Z5055,Z405,Z405⟩,⟨(R u50 Z1732 50),(R Z6544 u98 98),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7395,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3703⟩,⟨⟨Z737,Z5266,Z737,Z737⟩,⟨Z2010,(R Z6802 u55 55),Z2010,Z2010⟩,⟨Z2988,(R Z7535 u55 55),Z2988,Z2988⟩,Z4002⟩,⟨⟨(R u96 Z1242 96),Z5749,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2203,(R (R Z6996 u98 98) u118 118),Z2203,Z2203⟩,⟨Z3158,(R (R Z7749 u98 98) u118 118),Z3158,Z3158⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4670,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1546 96),Z6290,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2362 48),(R (R Z7169 u7 7) u55 55),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3500⟩,⟨⟨Z512,Z5083,Z512,Z512⟩,⟨(R Z1843 u52 52),Z6620,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2719 113),(R (R Z7442 u77 77) u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3760⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5368,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2028,(R Z6846 u98 98),Z2028,Z2028⟩,⟨Z3032,(R Z7561 u55 55),Z3032,Z3032⟩,Z4074⟩,⟨⟨(R u74 Z1350 74),Z5846,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2230,(R Z7029 u118 118),Z2230,Z2230⟩,⟨(R Z3234 u31 31),(R Z7771 u118 118),(R Z3234 u31 31),(R Z3234 u31 31)⟩,Z4358⟩⟩,⟨⟨⟨Z288,Z4722,Z288,Z288⟩,⟨(R Z1624 u87 87),(R Z6358 u89 89),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u112 Z2430 112),(R (R Z7343 u89 89) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3559⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5144,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1905,Z6717,Z1905,Z1905⟩,⟨(R (R Z2836 u87 87) u115 115),(R (R Z7469 u77 77) u118 118),(R (R Z2836 u87 87) u115 115),(R (R Z2836 u87 87) u115 115)⟩,Z3857⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5597,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u112 Z2067 112),(R Z6878 u55 55),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3081,(R Z7703 u89 89),Z3081,Z3081⟩,Z4146⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z5970 u77 77),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2253 48),(R (R (R Z7072 u7 7) u77 77) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7801,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4486⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25637 ok25637)
