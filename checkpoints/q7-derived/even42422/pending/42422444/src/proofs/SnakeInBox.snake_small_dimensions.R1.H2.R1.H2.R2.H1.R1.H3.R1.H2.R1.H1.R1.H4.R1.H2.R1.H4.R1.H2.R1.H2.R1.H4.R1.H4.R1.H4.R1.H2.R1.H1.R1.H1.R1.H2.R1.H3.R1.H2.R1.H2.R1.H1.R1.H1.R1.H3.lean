import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s29638 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 11879702695) (lf 8043744288718243676218) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 9076545758776975998988) (lf 14027432081) (lf 14027432081)) (node (lf 136905775538359) (lf 891803990382493734) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9961593105863934074890) (lf 7896134288639582126104) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639541) (lf 1157515273583230988) (lf 8120639541) (lf 8120639541)) (node (lf 5973401673) (lf 9002758783581515202574) (lf 5973401673) (lf 5973401673)) (node (lf 69827243728959) (lf 9076897070334237114436) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 10404368998033204142090) (lf 8043591150937750011934) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 499769) (lf 1157560354500165658) (lf 499769) (lf 499769)) (node (lf 14967070935) (lf 127550328553494) (lf 14967070935) (lf 14967070935)) (lf 3522845)) (node (node (lf 1368103) (lf 9372026947921477763116) (lf 1368103) (lf 1368103)) (node (lf 12101532535098593321030) (lf 1098993765584617505) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136905372803241) (lf 9224254827052323602458) (lf 136905372803241) (lf 136905372803241)) (lf 3244363))) (node (node (node (lf 11342585991) (lf 1117002666804314147) (lf 11342585991) (lf 11342585991)) (node (lf 7583703057) (lf 9298140907827865796680) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970954113170) (lf 8560181039900245147660) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9372063017957162926262) (lf 9076743931454231822374) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10035389090458612408332) (lf 7822131141761518780444) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 34638576115739) (lf 738678859104550926) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869907) (lf 9224254820455253835790) (lf 6241869907) (lf 6241869907)) (node (lf 2105585) (lf 134154512400466) (lf 2105585) (lf 2105585))) (node (node (lf 51129237069837) (lf 7896134291938117009438) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105529) (lf 891803996489564198) (lf 2105529) (lf 2105529)) (node (lf 663585) (lf 1126008766681628694) (lf 663585) (lf 663585)) (lf 3457321)) (node (node (lf 1035927981531652230) (lf 9372080992216517935150) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107537419) (lf 1157560360539963508) (lf 6107537419) (lf 6107537419)) (node (lf 15369609389) (lf 134150754304026) (lf 15369609389) (lf 15369609389)) (lf 3375457))) (node (node (node (lf 106507) (lf 8043492064049366286352) (lf 106507) (lf 106507)) (node (lf 64325524299827) (lf 9372026966613175435342) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470319301) (lf 78068681195534) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827377979451) (lf 13288128562) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12147990681) (lf 7896026204447548293148) (lf 12147990681) (lf 12147990681)) (node (lf 4094074909) (lf 91270269943830) (lf 4094074909) (lf 4094074909)) (node (lf 999920078253867162) (lf 135249460641806) (lf 999920078253867162) (lf 999920078253867162)) (lf 3547567)) (node (node (lf 52228882882575) (lf 7895990182247599030312) (lf 52228882882575) (lf 52228882882575)) (node (lf 125908377215173) (lf 1318962) (lf 125908377215173) (lf 125908377215173)) (node (lf 23757406242) (lf 738675004639838234) (lf 23757406242) (lf 23757406242)) (lf 3424565)) (node (node (lf 128105521160359) (lf 7896107283534492270646) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027432133) (lf 747674506507763724) (lf 14027432133) (lf 14027432133)) (node (lf 16577880275) (lf 891802890870865956) (lf 16577880275) (lf 16577880275)) (lf 3285391))) (node (node (node (lf 112711552966797) (lf 6715317487938654404632) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258007) (lf 9372081016405773746266) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232641372183) (lf 9002704740385986658318) (lf 52232641372183) (lf 52232641372183)) (node (lf 138005018534075) (lf 8560181070686570725444) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1252047979033116695) (lf 8855419025868775440412) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309039) (lf 137449758998550) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 90163309215766) (lf 14832853197) (lf 14832853197)) (lf 3293463)) (node (node (lf 1319057) (lf 7896134297435675148328) (lf 1319057) (lf 1319057)) (node (lf 127008023060679) (lf 1157560357318737988) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 9076545766473557393434) (lf 15638257863) (lf 15638257863)) (lf 3260741)) (node (node (lf 1351112876580175884) (lf 9371909859828724056118) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 1712209) (lf 9224065668171392303116) (lf 1712209) (lf 1712209)) (node (lf 9298276040563618513108) (lf 9076689887159191650340) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3309943)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 12819226767) (lf 9150566947541339553850) (lf 12819226767) (lf 12819226767)) (node (lf 1522266157846528083) (lf 945832893065084940) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775440087) (lf 7305793449980110340134) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 113811198713999) (lf 9298239960631389061144) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639157) (lf 945844441829752844) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 945833992576712718) (lf 8120901717) (lf 8120901717)) (node (lf 140204578889919) (lf 127556637229126) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 120407194837147) (lf 8043600158137004769310) (lf 120407194837147) (lf 120407194837147)) (node (lf 1056825) (lf 891802896977936420) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 891820483057057814) (lf 14967038159) (lf 14967038159)) (lf 3195173)) (node (node (lf 1324087979945549858) (lf 7600878309163263246382) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 13490512069) (lf 1157560358258262098) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063144) (lf 9002902905366661087258) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162451))) (node (node (node (lf 13490266247) (lf 6715299469142098378768) (lf 13490266247) (lf 13490266247)) (node (lf 16174686383) (lf 9372062992111659581512) (lf 16174686383) (lf 16174686383)) (node (lf 51132995625029) (lf 9224263826554996965388) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393817) (lf 134151559610406) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11879456909) (lf 9150296715071022415900) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751533025091610) (lf 891801246435426318) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6376087579) (lf 9002902898769591320590) (lf 6376087579) (lf 6376087579)) (node (lf 3219847) (lf 135255500439656) (lf 3219847) (lf 3219847))) (node (node (lf 10537361549) (lf 8043744273325080887326) (lf 10537361549) (lf 10537361549)) (node (lf 9445588753034933305504) (lf 17248337958) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 1108000964973576214) (lf 1827025) (lf 1827025)) (lf 3440941)) (node (node (lf 57727112241189) (lf 9150485879449511854132) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181295627) (lf 5682236762817187397644) (lf 7181295627) (lf 7181295627)) (node (lf 131956697825452) (lf 9224470999834437779482) (lf 131956697825452) (lf 131956697825452)) (lf 3490145))) (node (node (node (lf 1155085) (lf 7896026197850478526480) (lf 1155085) (lf 1155085)) (node (lf 12416622757) (lf 9372081013107238862932) (lf 12416622757) (lf 12416622757)) (node (lf 16443416773) (lf 1044913185855029262) (lf 16443416773) (lf 16443416773)) (node (lf 69827243630683) (lf 1044950569250865202) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 98966516727954) (lf 7527109337371195686940) (lf 98966516727954) (lf 98966516727954)) (node (lf 8389107741) (lf 107760797122582) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967331868826) (lf 738675003700232214) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211535)) (node (node (lf 122608365592719) (lf 9297969753449839362088) (lf 122608365592719) (lf 122608365592719)) (node (lf 125358554284229) (lf 135250735710258) (lf 125358554284229) (lf 125358554284229)) (node (lf 16242229476) (lf 8560027925209495666714) (lf 16242229476) (lf 16242229476)) (lf 3473723)) (node (node (lf 15637749925) (lf 7896125297933001785398) (lf 15637749925) (lf 15637749925)) (node (lf 13758931085) (lf 945832893064855564) (lf 13758931085) (lf 13758931085)) (node (lf 68727597867093) (lf 1098968476816916516) (lf 68727597867093) (lf 68727597867093)) (lf 3457393))) (node (node (node (lf 918828892453732493) (lf 8043483061248158040088) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802505322663) (lf 9372081032898448162936) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 7305649321597894688782) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135045111048782010) (lf 9224263857341322543172) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10330573028833030774806) (lf 9298239962830412316700) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341871) (lf 88521021210650) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 1044925280483049494) (lf 14832803997) (lf 14832803997)) (lf 3473689)) (node (node (lf 1351717) (lf 9150548923247225389096) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 1157540566243360838) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 945840589646479386) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 12684992677) (lf 9150666024534118629430) (lf 12684992677) (lf 12684992677)) (node (lf 5436465169) (lf 7305649320498383061004) (lf 5436465169) (lf 5436465169)) (node (lf 9298262528114529304756) (lf 9076743930354720194596) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3506553)))) (node (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 3288719401) (lf 9372026955618059157562) (lf 3288719401) (lf 3288719401)) (node (lf 120410953392339) (lf 1125976880844259340) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310323415) (lf 9224254833649393369126) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 927828394321764486) (lf 6198817663272125448220) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416622745) (lf 10805673996) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 1107963581577969678) (lf 8120901657) (lf 8120901657)) (node (lf 2105473) (lf 134153707094086) (lf 2105473) (lf 2105473))) (node (node (lf 120409073901723) (lf 7896044219945569435678) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 17248321572) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 1098986069003108374) (lf 14966972575) (lf 14966972575)) (lf 3162407)) (node (node (lf 127005338443943) (lf 9150512897748741242926) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 1099005861085216872) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052578913616040) (lf 115459056353306) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3293523))) (node (node (node (lf 13490266265) (lf 6715317483540607893520) (lf 13490266265) (lf 13490266265)) (node (lf 11289668611578937106466) (lf 9372026965513663807564) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 64327672045637) (lf 9076743917160580661260) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955257345633878072) (lf 945863679390810162) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1728659) (lf 8043537106642709839900) (lf 1728659) (lf 1728659)) (node (lf 16845889723) (lf 1157552657113350158) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694811) (lf 115458251046926) (lf 67626072694811) (lf 67626072694811)) (node (lf 3293443) (lf 135256305746036) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 9371927861033094037534) (lf 1302559) (lf 1302559)) (node (lf 46734143692805) (lf 1157560355305472038) (lf 46734143692805) (lf 46734143692805)) (node (lf 2105565) (lf 1126027458379579414) (lf 2105565) (lf 2105565)) (lf 3457327)) (node (node (lf 10920940896786848227366) (lf 9298239976024551850036) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1486246156383649802) (lf 7305550241306580729868) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 13577380161131920359472) (lf 7305658340891777351716) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3195235))) (node (node (node (lf 42333143965709) (lf 9371873810140984098832) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675520925860) (lf 9372026971011221946454) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106488855) (lf 1125977980355657742) (lf 48934106488855) (lf 48934106488855)) (node (lf 13946306041455445885018) (lf 15570108466) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 116560313417880) (lf 9150422815860589019164) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091067) (lf 141301337702422) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 891797393312530454) (lf 6241869853) (lf 6241869853)) (lf 3375377)) (node (node (lf 1318945) (lf 9150404808059149271080) (lf 1318945) (lf 1318945)) (node (lf 1468220762757857351) (lf 891820483057057825) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241445) (lf 9224110711864247484442) (lf 15638241445) (lf 15638241445)) (lf 3408193)) (node (node (lf 12483674284) (lf 9298086854736732602422) (lf 12483674284) (lf 12483674284)) (node (lf 5436465223) (lf 1125976880844029964) (lf 5436465223) (lf 5436465223)) (node (lf 1675407239156768820) (lf 8560172045895129923620) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3178869))) (node (node (node (lf 43432789811215) (lf 8043492068447412797464) (lf 43432789811215) (lf 43432789811215)) (node (lf 135252279746726) (lf 134151224172660) (lf 135252279746726) (lf 135252279746726)) (node (lf 135804653068487) (lf 9076536752677232869390) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020102025499227619388) (lf 9076743947946906239044) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 32437673631771) (lf 9372080982320913285148) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 945844442769276954) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 882796790993436694) (lf 8523604059) (lf 8523604059)) (lf 3244315)) (node (node (lf 10773096719422698307588) (lf 9372026945722454507560) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035945575865442438) (lf 1098987171535028294) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642281) (lf 1107970178647736346) (lf 66528037642281) (lf 66528037642281)) (lf 3342663)) (node (node (lf 1548461) (lf 9372080996614564446262) (lf 1548461) (lf 1548461)) (node (lf 7583965257) (lf 9224110704167666089996) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511223) (lf 9076843009546522525732) (lf 69827109511223) (lf 69827109511223)) (lf 3244411)))) (node (node (node (node (lf 11208351879) (lf 774704900767768604) (lf 11208351879) (lf 11208351879)) (node (lf 3288702993) (lf 9371864833728054919240) (lf 3288702993) (lf 3288702993)) (node (lf 1089990970954121427) (lf 107761535320076) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9372063017957968363734) (lf 9076689888258703278118) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1187857) (lf 6862900449926877265948) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 1107974028415385612) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 8560172033800502018062) (lf 14564368585) (lf 14564368585)) (node (lf 1056881) (lf 9224471024023693590598) (lf 1056881) (lf 1056881))) (node (node (lf 981886983818403986) (lf 9297996769550045495326) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548449) (lf 1125990077601628196) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 1044943972181000214) (lf 761937) (lf 761937)) (lf 3309863)) (node (node (lf 127005875364007) (lf 9150566940944269787182) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107553869) (lf 17248977012) (lf 6107553869) (lf 6107553869)) (node (lf 16980517037) (lf 127553684439066) (lf 16980517037) (lf 16980517037)) (lf 3539285))) (node (node (node (lf 109962438312070) (lf 6346391609265000529936) (lf 109962438312070) (lf 109962438312070)) (node (lf 1482805) (lf 8855401038958056620110) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 135249326424076) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854496202495295672) (lf 1107993268392067122) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14295441555) (lf 9297933718055750565916) (lf 14295441555) (lf 14295441555)) (node (lf 4094124077) (lf 1107974028549603342) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066907) (lf 127552879132686) (lf 122610245066907) (lf 122610245066907)) (lf 3416479)) (node (node (lf 34636696870927) (lf 9372080983420424912926) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463588810756) (lf 108860308766770) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1777825) (lf 1108019656671526934) (lf 1777825) (lf 1777825)) (lf 3277107)) (node (node (lf 11342766245) (lf 9372080995515052818484) (lf 11342766245) (lf 11342766245)) (node (lf 5436448837) (lf 9002650696090946486284) (lf 5436448837) (lf 5436448837)) (node (lf 16577896691) (lf 9002758795676143108132) (lf 16577896691) (lf 16577896691)) (lf 3342691))) (node (node (node (lf 81000834017453136196747268) (lf 9372026932528314974224) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 34638307680295) (lf 9298239996915272777818) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003847) (lf 7231817309306648477710) (lf 65426781003847) (lf 65426781003847)) (node (lf 13946306040904549089338) (lf 16509747250) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 47832447049751) (lf 8043708243428550230044) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341815) (lf 134149076582422) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 1098962979258581014) (lf 8389369933) (lf 8389369933)) (lf 3490065)) (node (node (lf 270353) (lf 9371783751342576058408) (lf 270353) (lf 270353)) (node (lf 179226167328839) (lf 13154656324) (lf 179226167328839) (lf 179226167328839)) (node (lf 16443547845) (lf 7748380193164053757978) (lf 16443547845) (lf 16443547845)) (lf 3522881)) (node (node (lf 1417261) (lf 8043744286519220420662) (lf 1417261) (lf 1417261)) (node (lf 122059751022790) (lf 8559982881516640485388) (lf 122059751022790) (lf 122059751022790)) (node (lf 139104933028053) (lf 7748524313849688014884) (lf 139104933028053) (lf 139104933028053)) (lf 3162487))) (node (node (node (lf 43433863536651) (lf 7527091320773662916632) (lf 43433863536651) (lf 43433863536651)) (node (lf 3825655833) (lf 141296639590412) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270019068102) (lf 7305658328797149446158) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980599029) (lf 9076843027138708570180) (lf 16980599029) (lf 16980599029))) (node (node (lf 50029859659787) (lf 7527046288075924013086) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325167) (lf 10335821850) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 1125991174495322134) (lf 6376054815) (lf 6376054815)) (lf 3391773)) (node (node (lf 125906229502117) (lf 8043618180232095678508) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 1126008769299300422) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621361843598065704) (lf 8560172040397571784730) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3490121)) (node (node (lf 11611185293) (lf 9371846811632964010042) (lf 11611185293) (lf 11611185293)) (node (lf 14027448521) (lf 7748380185467472363532) (lf 14027448521) (lf 14027448521)) (node (lf 1684412239320891446) (lf 9076897052742051069988) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (node (lf 11879702671) (lf 9298122885732774887482) (lf 11879702671) (lf 11879702671)) (node (lf 16174948553) (lf 9224119711366920847372) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672231) (lf 945847186716246054) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9961593105864873598986) (lf 9371909843336049639448) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825541145) (lf 747686058225090572) (lf 3825541145) (lf 3825541145)) (node (lf 8120901719) (lf 9224119712466432475150) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634616894) (lf 115462009143366) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10404369013426366930954) (lf 6863008537417445982238) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 499761) (lf 1157562553523453978) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 409622) (lf 14967070927) (lf 14967070927)) (lf 3440927)) (node (node (lf 30239724216359) (lf 9298276000423524368428) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098593321028) (lf 1098993766457311314) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 132506789159081) (lf 7748524308352129875994) (lf 132506789159081) (lf 132506789159081)) (lf 3293515))) (node (node (node (lf 13490069639) (lf 1144026463994478627) (lf 13490069639) (lf 13490069639)) (node (lf 11879702701) (lf 9371927884122838220872) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 108861046964236) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 9224317884044176670758) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9731956877) (lf 7895918118056491204636) (lf 9731956877) (lf 9731956877)) (node (lf 67624193450035) (lf 747686058359308302) (lf 67624193450035) (lf 67624193450035)) (node (lf 51133398278171) (lf 7748524301755060109326) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 135254024044626) (lf 3162371) (lf 3162371))) (node (node (lf 10478020867438799962124) (lf 9150512888952648220702) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1450145) (lf 945847192018108454) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 1044950569250865174) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506473)) (node (node (lf 1384489) (lf 9371765743541136310324) (lf 1384489) (lf 1384489)) (node (lf 7181279243) (lf 1157562559563251828) (lf 7181279243) (lf 7181279243)) (node (lf 16980222125) (lf 135250265948186) (lf 16980222125) (lf 16980222125)) (lf 3408225))) (node (node (node (lf 1812062219) (lf 6641584550441164013584) (lf 1812062219) (lf 1812062219)) (node (lf 64324987412517) (lf 9372062995410194464846) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916741) (lf 882783596853772302) (lf 14295916741) (lf 14295916741)) (node (lf 68727732002907) (lf 1098987168514752562) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 14295474329) (lf 8043600157037493141532) (lf 14295474329) (lf 14295474329)) (node (lf 8389107765) (lf 141298384551958) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 137448483930126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3383707)) (node (node (lf 86441664369572614550798358) (lf 7379508369780556333096) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1026937276964864197) (lf 2105394) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1892581) (lf 7231862351899992031258) (lf 1892581) (lf 1892581)) (lf 3473717)) (node (node (lf 15637749927) (lf 8855337975369133785142) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 76969169567756) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846315731) (lf 945846087204618276) (lf 16846315731) (lf 16846315731)) (lf 3375473))) (node (node (node (lf 94568470151309) (lf 6862891440528599253016) (lf 94568470151309) (lf 94568470151309)) (node (lf 65424633159703) (lf 9298276037806919712880) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 9076491716680959082510) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663513306) (lf 108864805060676) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1253401) (lf 9150566931048665137180) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 738678859909857306) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 882795691481792534) (lf 14832853149) (lf 14832853149)) (lf 3326231)) (node (node (lf 303139) (lf 8855364989270316662824) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 1157562556342026308) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 9224119719063502241818) (lf 15638257831) (lf 15638257831)) (lf 3293509)) (node (node (lf 11879686309) (lf 9150566945342316298294) (lf 11879686309) (lf 11879686309)) (node (lf 5436465229) (lf 6125057699778824273932) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618513076) (lf 9224263839749136498724) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3408249)))) (node (node (node (node (lf 1196166) (lf 3441023) (lf 1196166) (lf 1196166)) (node (lf 105015105872015) (lf 9298140900131284402234) (lf 105015105872015) (lf 105015105872015)) (node (lf 185823237144659) (lf 1044912086343630860) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775440055) (lf 7748515307749944885286) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 96217938911367) (lf 9372026936926361485336) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416639145) (lf 1157540562351046668) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 1044913185855258638) (lf 5973385241) (lf 5973385241)) (node (lf 9445881521099733975230) (lf 9003056051943247773766) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102814874558611) (lf 7379535385880762466334) (lf 102814874558611) (lf 102814874558611)) (node (lf 1056817) (lf 945846092506480676) (lf 1056817) (lf 1056817)) (node (lf 17114587351) (lf 945863679390810134) (lf 17114587351) (lf 17114587351)) (lf 3260709)) (node (node (lf 1324087980348203042) (lf 7896107279136445759534) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14564270279) (lf 1126015366369067090) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 9076689881661633511450) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195219))) (node (node (node (lf 11342651537) (lf 7526956208386795044880) (lf 11342651537) (lf 11342651537)) (node (lf 11879686313) (lf 9372081006510169096264) (lf 11879686313) (lf 11879686313)) (node (lf 64327672045651) (lf 8560235083095773691916) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440393785) (lf 135251071254566) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14026940557) (lf 9297870667660967264284) (lf 14026940557) (lf 14026940557)) (node (lf 12685107355) (lf 891790800202547214) (lf 12685107355) (lf 12685107355)) (node (lf 67626341195803) (lf 9076689875064563744782) (lf 67626341195803) (lf 67626341195803)) (node (lf 3227907) (lf 137454523727976) (lf 3227907) (lf 3227907))) (node (node (lf 12684861581) (lf 8855419026968287068190) (lf 12684861581) (lf 12684861581)) (node (lf 1613893) (lf 1098969579348983846) (lf 1613893) (lf 1613893)) (node (lf 2105567) (lf 1126015363751493654) (lf 2105567) (lf 2105567)) (lf 3506477)) (node (node (lf 57727649128487) (lf 9371864822732938641460) (lf 57727649128487) (lf 57727649128487)) (node (lf 7181393931) (lf 6051171644292049518604) (lf 7181393931) (lf 7181393931)) (node (lf 138554572898476) (lf 9224480007033692536858) (lf 138554572898476) (lf 138554572898476)) (lf 3514795))) (node (node (node (lf 15944059559941) (lf 9371765723749927010320) (lf 15944059559941) (lf 15944059559941)) (node (lf 16443187381) (lf 9298140915524447191126) (lf 16443187381) (lf 16443187381)) (node (lf 9003002018649834406084) (lf 9529638926) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827243630651) (lf 14093533234) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 116558702772370) (lf 7600896313666168111132) (lf 116558702772370) (lf 116558702772370)) (node (lf 12685107381) (lf 141300398063638) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 747682203089190934) (lf 6241869909) (lf 6241869909)) (lf 3244303)) (node (node (lf 999903581619609754) (lf 7379517376979811090472) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125358554316997) (lf 141303753916466) (lf 125358554316997) (lf 125358554316997)) (node (lf 1908965) (lf 90170288537626) (lf 1908965) (lf 1908965)) (lf 3506491)) (node (node (lf 15637881001) (lf 7896134305132256542774) (lf 15637881001) (lf 15637881001)) (node (lf 14832738445) (lf 9395421196) (lf 14832738445) (lf 14832738445)) (node (lf 68727597867061) (lf 1107975676205875236) (lf 68727597867061) (lf 68727597867061)) (lf 3482023))) (node (node (node (lf 112161730035853) (lf 6862900447727854010392) (lf 112161730035853) (lf 112161730035853)) (node (lf 104465954168998) (lf 88520082333708) (lf 104465954168998) (lf 104465954168998)) (node (lf 135804250415303) (lf 7748371179367729233934) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052310303523002) (lf 8560235113882099269700) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1261056277933719577) (lf 9372026939125384740892) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341855) (lf 141297579343898) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 11006148630) (lf 14832738461) (lf 14832738461)) (lf 3490073)) (node (node (lf 29140078370853) (lf 9150566937645734903848) (lf 29140078370853) (lf 29140078370853)) (node (lf 963883583378350214) (lf 13288874054) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1108013067185733798) (lf 1044919782925025306) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3227975)) (node (node (lf 11611185293) (lf 9372026953419035902006) (lf 11611185293) (lf 11611185293)) (node (lf 5436448841) (lf 7748371178268217606156) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040562678857908) (lf 9224317882944665042980) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3539321)))) (node (node (node (node (lf 1171591) (lf 702640709056036880) (lf 1171591) (lf 1171591)) (node (lf 3288719377) (lf 9298276008120105762874) (lf 3288719377) (lf 3288719377)) (node (lf 133605361361107) (lf 7305793435686459179020) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204310323383) (lf 8560181054193896308774) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 927837190414786694) (lf 6346391615862070296604) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16711622837) (lf 17248124940) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 1125977980355887118) (lf 14564384981) (lf 14564384981)) (node (lf 1056895) (lf 135253218738246) (lf 1056895) (lf 1056895))) (node (node (lf 837756402579759250) (lf 8043618172535514284062) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564833) (lf 1157559255659610148) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 1107993268392067094) (lf 778333) (lf 778333)) (lf 3211559)) (node (node (lf 127005875314855) (lf 9371873826633658515502) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270277) (lf 1157559260223012968) (lf 14564270277) (lf 14564270277)) (node (lf 1007723) (lf 9002956948562189631514) (lf 1007723) (lf 1007723)) (lf 3342675))) (node (node (node (lf 92369178460294) (lf 6862891436130552741904) (lf 92369178460294) (lf 92369178460294)) (node (lf 1378131176279400482) (lf 9372062994310682837068) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 12544200349672429731908) (lf 127552744914956) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775554793) (lf 1044942872669356082) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161240211) (lf 9297915703657241051164) (lf 14161240211) (lf 14161240211)) (node (lf 16845856923) (lf 9529729038) (lf 16845856923) (lf 16845856923)) (node (lf 8255135771) (lf 9002956941965119864846) (lf 8255135771) (lf 8255135771)) (node (lf 3318163) (lf 137455329034356) (lf 3318163) (lf 3318163))) (node (node (lf 17044242358287) (lf 9372026940224896368670) (lf 17044242358287) (lf 17044242358287)) (node (lf 46734412128261) (lf 1125991177113255974) (lf 46734412128261) (lf 46734412128261)) (node (lf 1810593) (lf 16375513110) (lf 1810593) (lf 1810593)) (lf 3162419)) (node (node (lf 10920940896786848227364) (lf 9372026952319524274228) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1486246157188956170) (lf 7748272099076415275020) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 13577380161131920359472) (lf 7748380198661611896868) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3228003))) (node (node (node (lf 42334217707533) (lf 9150566924451595370512) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 9372062999808240975958) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 6051225688587089690638) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946306041455445884986) (lf 1099005860212703282) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 30238650343447) (lf 9297996768450533867548) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 141302814277654) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 945840589646282774) (lf 6241820749) (lf 6241820749)) (lf 3408145)) (node (node (lf 270367) (lf 9371765736944066543656) (lf 270367) (lf 270367)) (node (lf 1468220762757857351) (lf 891820487016497220) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2007269) (lf 747682203894595610) (lf 2007269) (lf 2007269)) (lf 3440961)) (node (node (lf 1425580) (lf 7896161326730020814902) (lf 1425580) (lf 1425580)) (node (lf 6375989319) (lf 6051225687487578062860) (lf 6375989319) (lf 6375989319)) (node (lf 1675405039931916340) (lf 107763145932836) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3277173))) (node (node (node (lf 43433863553039) (lf 8043537104443686584344) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974287311014) (lf 137449759055994) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9076798002144061571270) (lf 9224110705267177717774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 9224317900536851087428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 50029859676187) (lf 6862945487022662680606) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325179) (lf 1157552657918656538) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 945847186716147734) (lf 6376087583) (lf 6376087583)) (lf 3277083)) (node (node (lf 10773132748219717271556) (lf 9298275998224501112872) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1646665) (lf 1157559257941311558) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 1125984577425653786) (lf 62129453998121) (lf 62129453998121)) (lf 3408201)) (node (node (lf 1417357) (lf 8043681238323460374586) (lf 1417357) (lf 1417357)) (node (lf 5436416017) (lf 747674507313201164) (lf 5436416017) (lf 5436416017)) (node (lf 66528440148023) (lf 134151425392676) (lf 66528440148023) (lf 66528440148023)) (lf 3277179)))) (node (node (node (node (lf 13355835527) (lf 918820090991108124) (lf 13355835527) (lf 13355835527)) (node (lf 7583703085) (lf 8855401035659521736776) (lf 7583703085) (lf 7583703085)) (node (lf 981902380739747986) (lf 9002893890470824935436) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9372063017957968363702) (lf 9224263840848648126502) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 44531361898509) (lf 7379409283991684235292) (lf 44531361898509) (lf 44531361898509)) (node (lf 33539064487963) (lf 1157560353560641548) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885013) (lf 107761669537806) (lf 16711885013) (lf 16711885013)) (node (lf 2105599) (lf 9224480031222948347974) (lf 2105599) (lf 2105599))) (node (node (lf 981886983952621714) (lf 9371783745845017919518) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2105533) (lf 1157562554194542628) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 13288128534) (lf 729169) (lf 729169)) (lf 3326247)) (node (node (lf 819750800968704134) (lf 9298140893534214635566) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7181295693) (lf 17248993398) (lf 7181295693) (lf 7181295693)) (node (lf 16174915757) (lf 9003056027753991962650) (lf 16174915757) (lf 16174915757)) (lf 3359063))) (node (node (node (lf 109962438312080) (lf 6862900443329807499280) (lf 109962438312080) (lf 109962438312080)) (node (lf 31339638579237) (lf 9150548944137946316878) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368595) (lf 137448349712396) (lf 14564368595) (lf 14564368595)) (node (lf 2056315) (lf 1126007667169984562) (lf 2056315) (lf 2056315))) (node (node (lf 12147990675) (lf 8043564128240474112028) (lf 12147990675) (lf 12147990675)) (node (lf 4094124061) (lf 88521021014038) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356763) (lf 9003056021156922195982) (lf 138003676356763) (lf 138003676356763)) (lf 3449251)) (node (node (lf 52228882915343) (lf 8043555127638289121320) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857246212) (lf 115459526115378) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2105553) (lf 1126034055449444374) (lf 2105553) (lf 2105553)) (lf 3309875)) (node (node (lf 128104447402149) (lf 8043618185729653817398) (lf 128104447402149) (lf 128104447402149)) (node (lf 6241755205) (lf 9076437672385918910476) (lf 6241755205) (lf 6241755205)) (node (lf 16846332147) (lf 9076545771971115532324) (lf 16846332147) (lf 16846332147)) (lf 3178857))) (node (node (node (lf 95118293082253) (lf 9372062961325334003728) (lf 95118293082253) (lf 95118293082253)) (node (lf 65425170161715) (lf 9372026973210245202010) (lf 65425170161715) (lf 65425170161715)) (node (lf 47834326425623) (lf 7748326143371455447054) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204713140467) (lf 16778215474) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1252030385236410391) (lf 8043735265026314502172) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228341807) (lf 141303619682326) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 1107970178647539734) (lf 6241755165) (lf 6241755165)) (lf 3522833)) (node (node (lf 1319071) (lf 7600959370658021179432) (lf 1319071) (lf 1319071)) (node (lf 118211393167559) (lf 17248583748) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547813) (lf 8560036932408750424090) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 26941055082509) (lf 8855401025763917086774) (lf 26941055082509) (lf 26941055082509)) (node (lf 999913480378695822) (lf 84671790792716) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104933028021) (lf 8560181053094384680996) (lf 139104933028021) (lf 139104933028021)) (lf 3211639))) (node (node (node (lf 43433863667727) (lf 7600878297068635340824) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639543) (lf 725164211797442572) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621101254) (lf 7748380186566983991310) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16980549821) (lf 134153572876356) (lf 16980549821) (lf 16980549821))) (node (node (lf 50031738740763) (lf 8043555122140730982430) (lf 50031738740763) (lf 50031738740763)) (node (lf 516157) (lf 17248239642) (lf 516157) (lf 516157)) (node (lf 8523604047) (lf 107756703334422) (lf 8523604047) (lf 8523604047)) (lf 3440925)) (node (node (lf 125355869667493) (lf 8855419034664868462636) (lf 125355869667493) (lf 125355869667493)) (node (lf 57730333745223) (lf 1126008767151816774) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803303) (lf 107762474844186) (lf 136905372803303) (lf 136905372803303)) (lf 3539273)) (node (node (lf 1433647) (lf 8043699252721969889338) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 8560036924712169029644) (lf 16174948559) (lf 16174948559)) (node (lf 1684415537855774774) (lf 9224471005331995918372) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3391869))))) (node (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 12819226791) (lf 9371909862027747311674) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 882782497342373900) (lf 1728595) (lf 1728595)) (node (lf 140204444672215) (lf 1044926379994791974) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 87420906365063) (lf 8855419023669752184856) (lf 87420906365063) (lf 87420906365063)) (node (lf 8120639529) (lf 88520081686540) (lf 8120639529) (lf 8120639529)) (node (lf 5973401625) (lf 882783596854001678) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577273406) (lf 9002956972751445442630) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 10404369013426501148682) (lf 7600878300367170224158) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 499745) (lf 90170758414372) (lf 499745) (lf 499745)) (node (lf 17114587355) (lf 134148203626518) (lf 17114587355) (lf 17114587355)) (lf 3490079)) (node (node (lf 10846928735012546469922) (lf 9372062976718496792620) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 114912455614661) (lf 1157559258746617938) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 8560181047596826542106) (lf 136904835670185) (lf 136904835670185)) (lf 3342667))) (node (node (node (lf 11342651527) (lf 963883575726948387) (lf 11342651527) (lf 11342651527)) (node (lf 11879702697) (lf 9372026963314640552008) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369477) (lf 9002902897670079692812) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 127554489745446) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059469) (lf 8043492070646436053020) (lf 114908697059469) (lf 114908697059469)) (node (lf 67624193450011) (lf 88520215904270) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626206978075) (lf 8560181040999756775438) (lf 67626206978075) (lf 67626206978075)) (node (lf 3187075) (lf 137453047332946) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020239958042) (lf 9371873817837565493278) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105521) (lf 1044926383820439590) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 14093533206) (lf 1827037) (lf 1827037)) (lf 3522857)) (node (node (lf 26940786663461) (lf 8043618184630142189620) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181393999) (lf 1157562559697469558) (lf 7181393999) (lf 7181393999)) (node (lf 138554573095116) (lf 137449289236506) (lf 138554573095116) (lf 138554573095116)) (lf 3440993))) (node (node (node (lf 122891) (lf 7895963147455695224848) (lf 122891) (lf 122891)) (node (lf 11363716799950966136882) (lf 9372081009808703979598) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443416787) (lf 891790796242731022) (lf 16443416787) (lf 16443416787)) (node (lf 68727732002875) (lf 1107994367903711282) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 14295670937) (lf 9371765730346996776988) (lf 14295670937) (lf 14295670937)) (node (lf 4094009373) (lf 17247387670) (lf 4094009373) (lf 4094009373)) (node (lf 1126021967399051418) (lf 9076897040647423164430) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3178765)) (node (node (lf 86441664369572614550798350) (lf 8043591156435308150824) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 116561924391109) (lf 134149076582450) (lf 116561924391109) (lf 116561924391109)) (node (lf 1990885) (lf 7305649328194964455450) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 11879653541) (lf 9150485880549023481910) (lf 11879653541) (lf 11879653541)) (node (lf 14027432077) (lf 882782497342144524) (lf 14027432077) (lf 14027432077)) (node (lf 1126035163149394130) (lf 1044925280483164196) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3408241))) (node (node (node (lf 112160656195725) (lf 7526974227183351070744) (lf 112160656195725) (lf 112160656195725)) (node (lf 93696104730989123407757334) (lf 9372063014101892137072) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 738668407570071566) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052860663513274) (lf 9002902928456405270596) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1261038684137005078) (lf 9298140883638609985564) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8523341879) (lf 1157515274522755098) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 891802890870751254) (lf 14832804045) (lf 14832804045)) (lf 3408153)) (node (node (lf 319523) (lf 9150512894450206359592) (lf 319523) (lf 319523)) (node (lf 127007083520135) (lf 945864784204152902) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781959) (lf 882790193923768346) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 11879686285) (lf 9298140897932261146678) (lf 11879686285) (lf 11879686285)) (node (lf 5436465225) (lf 738667308058443788) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618382004) (lf 8560235096289913225252) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3424633)))) (node (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 855780697969049742) (lf 9371927876426256826426) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823505580115) (lf 9395650572) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775308983) (lf 107763280150566) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113810124955783) (lf 9372062965723380514840) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622839) (lf 1044923633632083980) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 9529868302) (lf 8120901705) (lf 8120901705)) (node (lf 1153061709118423230) (lf 9076843028238220197958) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 120409073885339) (lf 7527109338470707314718) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 1157540563961659428) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 1044942872669356054) (lf 14967038111) (lf 14967038111)) (lf 3309861)) (node (node (lf 100617059377319) (lf 7896134300734210031662) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012103) (lf 1157562557281550418) (lf 15638012103) (lf 15638012103)) (node (lf 9150634525732254580904) (lf 9224263834251578359834) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227987))) (node (node (node (lf 13490135185) (lf 7895891089861657165840) (lf 13490135185) (lf 13490135185)) (node (lf 16174686381) (lf 7896134317226884448332) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 115458116829196) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445950812216) (lf 137450094542886) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7674638256168252850316) (lf 9371657643955939688476) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16845873339) (lf 945844441963970574) (lf 16845873339) (lf 16845873339)) (node (lf 8255135827) (lf 9224263827654508593166) (lf 8255135827) (lf 8255135827)) (node (lf 3252619) (lf 9076897090125446414440) (lf 3252619) (lf 3252619))) (node (node (lf 14832345229) (lf 9150566932148176764958) (lf 14832345229) (lf 14832345229)) (node (lf 46734412161093) (lf 1157559255793827878) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 15570108438) (lf 1826977) (lf 1826977)) (lf 3522861)) (node (node (lf 57728185999399) (lf 9150512901047276126260) (lf 57728185999399) (lf 57728185999399)) (node (lf 1486246157188972620) (lf 639588116256112652) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 138553767592108) (lf 747687701452734500) (lf 138553767592108) (lf 138553767592108)) (lf 3539297))) (node (node (node (lf 42332338626565) (lf 8043618164838932889616) (lf 42332338626565) (lf 42332338626565)) (node (lf 12685058213) (lf 9371927891819419615318) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 1098956382188781582) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 1108000964973576242) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 116560313385106) (lf 8043618171436002656284) (lf 116560313385106) (lf 116560313385106)) (node (lf 12685107373) (lf 141300532297750) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 84665750994966) (lf 6241869901) (lf 6241869901)) (lf 3260687)) (node (node (lf 8191210140627843104910) (lf 7896026211044618059816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 137449758998578) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 9002749782979330211866) (lf 16443580645) (lf 16443580645)) (lf 3522875)) (node (node (lf 8560118009301034123428) (lf 8043708257722201391158) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 990906280989720716) (lf 1098955282677153804) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 66528305913909) (lf 1125990074983792676) (lf 66528305913909) (lf 66528305913909)) (lf 3506545))) (node (node (node (lf 1171471) (lf 7600770210677578252312) (lf 1171471) (lf 1171471)) (node (lf 1107989974287311014) (lf 141302814277665) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068499) (lf 90169483231246) (lf 135804653068499) (lf 135804653068499)) (node (lf 2072701) (lf 115461874925636) (lf 2072701) (lf 2072701))) (node (node (lf 1515673) (lf 9298275991627431346204) (lf 1515673) (lf 1515673)) (node (lf 12819325111) (lf 1157532866709061658) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 1098968476816801814) (lf 6376087639) (lf 6376087639)) (lf 3522841)) (node (node (lf 29139809902597) (lf 9298140890235679752232) (lf 29139809902597) (lf 29139809902597)) (node (lf 1035941177416278150) (lf 13288611910) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1908841) (lf 10335174682) (lf 1908841) (lf 1908841)) (lf 3260743)) (node (node (lf 1417381) (lf 9298276005921082507318) (lf 1417381) (lf 1417381)) (node (lf 7583965261) (lf 90169349013516) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 127554355527716) (lf 2023543) (lf 2023543)) (lf 3187075)))) (node (node (node (node (lf 1368199) (lf 774698303698001936) (lf 1368199) (lf 1368199)) (node (lf 7583703087) (lf 9372062984415078187066) (lf 7583703087) (lf 7583703087)) (node (lf 133605361377491) (lf 7748515293456293724172) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310192311) (lf 108862791794726) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 927837191354318991) (lf 6641539521041959993372) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16711622825) (lf 1098966829160628236) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 7305793436785970806798) (lf 14564384969) (lf 14564384969)) (node (lf 1056893) (lf 137452242026566) (lf 1056893) (lf 1056893))) (node (node (lf 981871590655615122) (lf 8855274911780210950174) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 2105535) (lf 1107975679092113444) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 1126007667169984534) (lf 778329) (lf 778329)) (lf 3227943)) (node (node (lf 127004935774343) (lf 8855401021365870575662) (lf 127004935774343) (lf 127004935774343)) (node (lf 15638012101) (lf 1108013062487457896) (lf 15638012101) (lf 15638012101)) (node (lf 16980517093) (lf 9076743924857162055706) (lf 16980517093) (lf 16980517093)) (lf 3391829))) (node (node (node (lf 109961364504710) (lf 7895909104260166680592) (lf 109961364504710) (lf 109961364504710)) (node (lf 1378133375302656034) (lf 9372081008709192351820) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 12544308438262711230546) (lf 9076842996352382992396) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445854497302812229816) (lf 13153894450) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537345171) (lf 6862963500321660567580) (lf 10537345171) (lf 10537345171)) (node (lf 1126004373065261210) (lf 17248141326) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139091) (lf 9076743918260092289038) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326211) (lf 137455463252086) (lf 3326211) (lf 3326211))) (node (node (lf 34636696870935) (lf 9298275992726942973982) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463857270853) (lf 107762944606258) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777873) (lf 16509747222) (lf 1777873) (lf 1777873)) (lf 3195187)) (node (node (lf 97318121824421) (lf 9298276004821570879540) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486246157188972554) (lf 8559928838321111941132) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 16175145137) (lf 8560036937906308562980) (lf 16175145137) (lf 16175145137)) (lf 3260771))) (node (node (node (lf 42333143932933) (lf 9298140877041540218896) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339772796967) (lf 9372081014206750490710) (lf 31339772796967) (lf 31339772796967)) (node (lf 65427317907539) (lf 6125012664882062114830) (lf 65427317907539) (lf 65427317907539)) (node (lf 13946306041455445753914) (lf 1126027458379579442) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 47830836387863) (lf 9371783744745506291740) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091061) (lf 1318934) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 1044919782924828694) (lf 8389369941) (lf 8389369941)) (lf 3440913)) (node (node (lf 270365) (lf 8043618178033072422952) (lf 270365) (lf 270365)) (node (lf 179225630408775) (lf 1044942874347372612) (lf 179225630408775) (lf 179225630408775)) (node (lf 1876165) (lf 7231871359099246788634) (lf 1876165) (lf 1876165)) (lf 3473729)) (node (node (lf 1523884) (lf 9150539923744552026166) (lf 1523884) (lf 1523884)) (node (lf 5302181903) (lf 693631311784656908) (lf 5302181903) (lf 5302181903)) (node (lf 1675407238955171892) (lf 9076680879959936892964) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3309941))) (node (node (node (lf 25840603750411) (lf 9297915701458217795608) (lf 25840603750411) (lf 25840603750411)) (node (lf 135252682399910) (lf 725157614727577612) (lf 135252682399910) (lf 135252682399910)) (node (lf 999917878962176198) (lf 747675606824828942) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 14020102025499227422780) (lf 127556503011396) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 50031738724379) (lf 8043537107742221467678) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 10335035418) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 11140382742) (lf 6376054863) (lf 6376054863)) (lf 3293467)) (node (node (lf 10773132750418740527108) (lf 9372062974519473537064) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964805) (lf 1107994370789785670) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 7305793443383040573466) (lf 66527500509225) (lf 66527500509225)) (lf 3424585)) (node (node (lf 97318390243469) (lf 9150485882748046737466) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965201) (lf 7231871351402665394188) (lf 7583965201) (lf 7583965201)) (node (lf 69826975031351) (lf 135250937036836) (lf 69826975031351) (lf 69826975031351)) (lf 3309947)))) (node (node (node (node (lf 13356032135) (lf 918828887084204067) (lf 13356032135) (lf 13356032135)) (node (lf 3288670225) (lf 9150548940839411433544) (lf 3288670225) (lf 3288670225)) (node (lf 1089988771796639890) (lf 9076680866765797359628) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9372063017957968232630) (lf 115459861659686) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 82209907429036952849072140) (lf 7526983236581629083676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67624059232307) (lf 1157562552583929868) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711884953) (lf 9002893891570336563214) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 127557442535506) (lf 2105597) (lf 2105597))) (node (node (lf 1286173) (lf 8043681222930297585694) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 91270270042150) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 1098987168514752534) (lf 1056857) (lf 1056857)) (lf 3408169)) (node (node (lf 1035923583082487942) (lf 9371927869829187059758) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231051) (lf 16778535034) (lf 5302231051) (lf 5302231051)) (node (lf 16980418765) (lf 9076843004048964386842) (lf 16980418765) (lf 16980418765)) (lf 3539287))) (node (node (node (lf 1006739467) (lf 7526983229984559317008) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 9298122896727891165262) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330785989) (lf 693632409685639182) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827377979499) (lf 945864778902454322) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 14295474323) (lf 8043591149838238384156) (lf 14295474323) (lf 14295474323)) (node (lf 8389107771) (lf 141297579147286) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 9076842997451894620174) (lf 138003407855771) (lf 138003407855771)) (lf 3482023)) (node (node (lf 52231030431771) (lf 9297933724652820332584) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111747322053) (lf 141301337702450) (lf 117111747322053) (lf 117111747322053)) (node (lf 1712289) (lf 1126035154961088534) (lf 1712289) (lf 1712289)) (lf 3326259)) (node (node (lf 11879653543) (lf 9297996782744185028662) (lf 11879653543) (lf 11879653543)) (node (lf 5167947789) (lf 693631310174011404) (lf 5167947789) (lf 5167947789)) (node (lf 16443662547) (lf 9224119724561060380708) (lf 16443662547) (lf 16443662547)) (lf 3211625))) (node (node (node (lf 112710479126669) (lf 9372080975723843518480) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 9298276025712291807322) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 8559982882616152113166) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067229371) (lf 1126035154961088562) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1252047977422454807) (lf 8043744272225569259548) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228341791) (lf 135250735710230) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 1125984577425457174) (lf 8389369885) (lf 8389369885)) (lf 3211543)) (node (node (lf 1319069) (lf 7896107275837910876200) (lf 1319069) (lf 1319069)) (node (lf 127007486189767) (lf 1098986069875916868) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369543845) (lf 91269800181786) (lf 15369543845) (lf 15369543845)) (lf 3178821)) (node (node (lf 11068316686594672459788) (lf 9150548930943806783542) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122059751022734) (lf 9002704739286475030540) (lf 122059751022734) (lf 122059751022734)) (node (lf 136905641074869) (lf 108862657576996) (lf 136905641074869) (lf 136905641074869)) (lf 3252619))) (node (node (node (lf 9961448981879765196810) (lf 9371765728147973521432) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3825639465) (lf 1157509776025010188) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553951430) (lf 8560036925811680657422) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445872513900345000124) (lf 135253084520516) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 50031738707979) (lf 6862972508620426952734) (lf 50031738707979) (lf 50031738707979)) (node (lf 516153) (lf 1098966830100152346) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 108856349179926) (lf 6375989279) (lf 6375989279)) (lf 3473693)) (node (node (lf 125356406538405) (lf 9150566939844758159404) (lf 125356406538405) (lf 125356406538405)) (node (lf 57729796874309) (lf 14094180434) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404841) (lf 9002893898167406329882) (lf 132506789404841) (lf 132506789404841)) (lf 3162443)) (node (node (lf 26941189316623) (lf 8043708259921224646714) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432137) (lf 91268860657676) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672243) (lf 9224480012531250675748) (lf 140204444672243) (lf 140204444672243)) (lf 3416479))))) (node (node (node (node (node (lf 141839281766404) (lf 3359103) (lf 141839281766404) (lf 141839281766404)) (node (lf 11745419407) (lf 8855419042361449857082) (lf 11745419407) (lf 11745419407)) (node (lf 50033618231379) (lf 891789696731332620) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672183) (lf 11140481062) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113809185431687) (lf 9150566928849641881624) (lf 113809185431687) (lf 113809185431687)) (node (lf 8120639513) (lf 891801246301208588) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 891790796242960398) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893308837950) (lf 9076743949046417866822) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 102815008792731) (lf 7896026205547059920926) (lf 102815008792731) (lf 102815008792731)) (node (lf 466993) (lf 141298250432548) (lf 466993) (lf 466993)) (node (lf 14967070879) (lf 137447141163030) (lf 14967070879) (lf 14967070879)) (lf 3178789)) (node (node (lf 1324083581899038754) (lf 9372080991117006307372) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 128106595147973) (lf 1108000967859552338) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 108861986488346) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391821))) (node (node (node (lf 13490135175) (lf 1144046255204073507) (lf 13490135175) (lf 13490135175)) (node (lf 11879702673) (lf 9298276015816687157320) (lf 11879702673) (lf 11879702673)) (node (lf 64327403610195) (lf 9076689873965052117004) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440393833) (lf 9003056034351061729318) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11879456911) (lf 8855148809891132719132) (lf 11879456911) (lf 11879456911)) (node (lf 67623924949019) (lf 1157532865903755278) (lf 67623924949019) (lf 67623924949019)) (node (lf 6376087635) (lf 108861181181966) (lf 6376087635) (lf 6376087635)) (node (lf 3195139) (lf 9224471030620763357266) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020239958028) (lf 8043735266125826129950) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105505) (lf 1157552658723962918) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 1098993765584617494) (lf 1827033) (lf 1827033)) (lf 3391789)) (node (node (lf 31338833174565) (lf 8855337974269622157364) (lf 31338833174565) (lf 31338833174565)) (node (lf 6107553803) (lf 639588114377064460) (lf 6107553803) (lf 6107553803)) (node (lf 138554573095084) (lf 9076897047244492931098) (lf 138554573095084) (lf 138554573095084)) (lf 3473761))) (node (node (node (lf 221195) (lf 7895990169053459496976) (lf 221195) (lf 221195)) (node (lf 11363716799950966136868) (lf 9372026969911710318676) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443482325) (lf 945833992576483342) (lf 16443482325) (lf 16443482325)) (node (lf 68727731871803) (lf 1126008766681628722) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14295670941) (lf 7379535384781250838556) (lf 14295670941) (lf 14295670941)) (node (lf 8389107757) (lf 107756703195158) (lf 8389107757) (lf 8389107757)) (node (lf 1126020867820241050) (lf 9224480000436622770190) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3162383)) (node (node (lf 122606218076303) (lf 8855247895680004816936) (lf 122606218076303) (lf 122606218076303)) (node (lf 125358017413317) (lf 141303619682354) (lf 125358017413317) (lf 125358017413317)) (node (lf 1990887) (lf 7748371185964799000602) (lf 1990887) (lf 1990887)) (lf 3506487)) (node (node (lf 12416524453) (lf 9371846809433940754486) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 891789696731103244) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 11006263332) (lf 2007157) (lf 2007157)) (lf 3441009))) (node (node (node (lf 112161729937549) (lf 7895909108658213191704) (lf 112161729937549) (lf 112161729937549)) (node (lf 135802102669479) (lf 9372081028500401651824) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 7231862345302922264590) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663316666) (lf 9076689904751377694788) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10330573028833030774806) (lf 9371927859933582409756) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228243487) (lf 747686059164614682) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 945846087204503574) (lf 16980353237) (lf 16980353237)) (lf 3424537)) (node (node (lf 417827) (lf 8855401018067335692328) (lf 417827) (lf 417827)) (node (lf 127008023109831) (lf 945864782056669254) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 891797393312727066) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 1450157) (lf 9371927874227233570870) (lf 1450157) (lf 1450157)) (node (lf 7583965263) (lf 7231862344203410636812) (lf 7583965263) (lf 7583965263)) (node (lf 9150688575524852891828) (lf 115459727441956) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3449251)))) (node (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 3288719405) (lf 9298239979323086733370) (lf 3288719405) (lf 3288719405)) (node (lf 185823505596499) (lf 1107962482066341900) (lf 185823505596499) (lf 185823505596499)) (node (lf 135805995245751) (lf 9076680881059448520742) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 783713206245908614) (lf 9372080980121890029592) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416622761) (lf 1157552656979132428) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 1098956382189010958) (lf 5973286937) (lf 5973286937)) (node (lf 1153061708849987774) (lf 9224416980828165046342) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 102815008776339) (lf 7600896314765679738910) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564857) (lf 1157552658589745188) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 13153894422) (lf 17114587343) (lf 17114587343)) (lf 3326245)) (node (node (lf 96218610196615) (lf 8855364992568851546158) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107132035269) (lf 17248878696) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579047833768) (lf 8560235090792355086362) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3277139))) (node (node (node (lf 13490266257) (lf 5829873768000938803216) (lf 13490266257) (lf 13490266257)) (node (lf 32439284441139) (lf 9371900864724097204300) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610181) (lf 9002956940865608237068) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445145505848) (lf 891820483057057842) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1269907) (lf 6862945485923151052828) (lf 1269907) (lf 1269907)) (node (lf 12819325083) (lf 1157540562485264398) (lf 12819325083) (lf 12819325083)) (node (lf 6107586587) (lf 8560235084195285319694) (lf 6107586587) (lf 6107586587)) (node (lf 3260675) (lf 9224480049914646020200) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939724) (lf 9298140884738121613342) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 42336097181701) (lf 1107976778603741222) (lf 42336097181701) (lf 42336097181701)) (node (lf 1810649) (lf 1099005860212703254) (lf 1810649) (lf 1810649)) (lf 3359023)) (node (node (lf 10920724719606218145828) (lf 9150566944242804670516) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1486237360290627594) (lf 7231763265011608305676) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 1657395039200477232) (lf 7231871364596804927524) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3162467))) (node (node (node (lf 24740957921293) (lf 9150512881256066826256) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443154597) (lf 9150666042126304673878) (lf 16443154597) (lf 16443154597)) (node (lf 48934106587207) (lf 1107963581577740302) (lf 48934106587207) (lf 48934106587207)) (node (lf 67627146502203) (lf 1126015363751493682) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 116560313417874) (lf 8855274910680699322396) (lf 116560313417874) (lf 116560313417874)) (node (lf 12685107357) (lf 115459526115350) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 882790193923571734) (lf 8389369947) (lf 8389369947)) (lf 3293455)) (node (node (lf 999903581619609742) (lf 8855256902879259574312) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 47834058006599) (lf 141304022384690) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 9076536759274302636058) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 12550791341) (lf 9150512902146787754038) (lf 12550791341) (lf 12550791341)) (node (lf 1695823) (lf 1107962482066112524) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 7305793448880598712356) (lf 68727329169461) (lf 68727329169461)) (lf 3539313))) (node (node (node (lf 25840603766799) (lf 7895918115857467949080) (lf 25840603766799) (lf 25840603766799)) (node (lf 135252682408119) (lf 141303619682337) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804116164807) (lf 9002749776382260445198) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619420) (lf 9002956971651933814852) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1269787) (lf 9372062967922403770396) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 891801247240732698) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 1125990074983677974) (lf 6376087631) (lf 6376087631)) (lf 3195163)) (node (node (lf 10773132750418941878306) (lf 9371927866530652176424) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1035945575462789254) (lf 17248600134) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642313) (lf 1098962979258777626) (lf 66528037642313) (lf 66528037642313)) (lf 3293511)) (node (node (lf 12684992653) (lf 9372062982216054931510) (lf 12684992653) (lf 12684992653)) (node (lf 5436448785) (lf 9002749775282748817420) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511255) (lf 9003056033251550101540) (lf 69827109511255) (lf 69827109511255)) (lf 3219847)))) (node (node (node (node (lf 1630343) (lf 918813493921341456) (lf 1630343) (lf 1630343)) (node (lf 3288703017) (lf 9372080998813587701818) (lf 3288703017) (lf 3288703017)) (node (lf 120410953375891) (lf 8560172032700990390284) (lf 120410953375891) (lf 120410953375891)) (node (lf 135805189939383) (lf 9002902911963730853926) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 927837191354310790) (lf 6715326497336932417564) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16711622809) (lf 1157559254048997388) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 7748515294555805351950) (lf 14564384921) (lf 14564384921)) (node (lf 1056889) (lf 9076897071433748742214) (lf 1056889) (lf 1056889))) (node (node (lf 981886983952629915) (lf 9150422816960100646942) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548465) (lf 1157560355171254308) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 945864778902454294) (lf 761945) (lf 761945)) (lf 3260711)) (node (node (lf 100617059360903) (lf 9150548926545760272430) (lf 100617059360903) (lf 100617059360903)) (node (lf 8560262142083443769540) (lf 1157560359734657128) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980517069) (lf 9224317877447106904090) (lf 16980517069) (lf 16980517069)) (lf 3424597))) (node (node (node (lf 109962438246534) (lf 8043483056850111528976) (lf 109962438246534) (lf 109962438246534)) (node (lf 1378133375436873762) (lf 8043744299713359953998) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 12544308438262711230532) (lf 134149814779916) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854497302006923448) (lf 1098986069003108402) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12147957907) (lf 8043555121041219354652) (lf 12147957907) (lf 12147957907)) (node (lf 4094124085) (lf 1157559254183215118) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 9224317870850037137422) (lf 138003676356819) (lf 138003676356819)) (lf 3350935)) (node (node (lf 52228882915351) (lf 9372062969021915398174) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459208065542299652) (lf 108862456250418) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 2105561) (lf 16778215446) (lf 2105561) (lf 2105561)) (lf 3227955)) (node (node (lf 101716168335525) (lf 9372062981116543303732) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 78074720927756) (lf 1679437) (lf 1679437)) (node (lf 1153054011328954544) (lf 91270471270436) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3309923))) (node (node (node (lf 42334217805837) (lf 9371927853336512643088) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508531) (lf 9150666044325327929434) (lf 65424767508531) (lf 65424767508531)) (node (lf 52232641470487) (lf 693632411296284686) (lf 52232641470487) (lf 52232641470487)) (node (lf 13946297033705294348346) (lf 16375513138) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 47832447000599) (lf 8043699236229295472668) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 2105366) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 10334978070) (lf 6241820701) (lf 6241820701)) (lf 3457297)) (node (node (lf 270361) (lf 9297996775047603634216) (lf 270361) (lf 270361)) (node (lf 179226167279687) (lf 1157552660737228868) (lf 179226167279687) (lf 179226167279687)) (node (lf 1876133) (lf 7305658335394219212826) (lf 1876133) (lf 1876133)) (lf 3506497)) (node (node (lf 1523886) (lf 9371900852629469298742) (lf 1523886) (lf 1523886)) (node (lf 6375989263) (lf 7748326142271943819276) (lf 6375989263) (lf 6375989263)) (node (lf 134706483601589) (lf 9224254832549881741348) (lf 134706483601589) (lf 134706483601589)) (lf 3342709))) (node (node (node (lf 43432789794827) (lf 7527046284777389129752) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825655861) (lf 88520081457164) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568621101266) (lf 7231871352502177021966) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 14020102025498824769596) (lf 9003056050843736145988) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 32437673615371) (lf 6862963501421172195358) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819226783) (lf 10805788698) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 1098969576328445974) (lf 8523604055) (lf 8523604055)) (lf 3326235)) (node (node (lf 99517413531813) (lf 9372080988917983051816) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 1157560357452955718) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551554600) (lf 7748515301152875118618) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3457353)) (node (node (lf 103915460010125) (lf 9298059835337991585850) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 7305658327697637818380) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537923154006) (lf 137449960325156) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3342715)))) (node (node (node (node (lf 10268844167) (lf 1144014369366392867) (lf 10268844167) (lf 10268844167)) (node (lf 7583703081) (lf 9371909869724328706120) (lf 7583703081) (lf 7583703081)) (node (lf 1089990970819895442) (lf 7748524300655548481548) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9150697582724241866934) (lf 9002956955159259398182) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035389090458612408334) (lf 7600770212876601507868) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 67624059232283) (lf 725164211931660302) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 9076680867865308987406) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 9003056058540317540434) (lf 2105593) (lf 2105593))) (node (node (lf 33537051025421) (lf 8043699237328807100446) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515681) (lf 141298384650278) (lf 1515681) (lf 1515681)) (node (lf 1056849) (lf 1107994367903711254) (lf 1056849) (lf 1056849)) (lf 3424553)) (node (node (lf 1035927981128999046) (lf 9372026949020989390894) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7181393997) (lf 17249026170) (lf 7181393997) (lf 7181393997)) (node (lf 16980418733) (lf 9224416956638909235226) (lf 16980418733) (lf 16980418733)) (lf 3318163))) (node (node (node (lf 1812045835) (lf 7895918111459421437968) (lf 1812045835) (lf 1812045835)) (node (lf 33538661834789) (lf 9371909873022863589454) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832804051) (lf 738668406630432782) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979483) (lf 1044943972181000242) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14295670931) (lf 6863008536317934354460) (lf 14295670931) (lf 14295670931)) (node (lf 4094074925) (lf 141298250317846) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967399051474) (lf 134149948997646) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3514795)) (node (node (lf 34636696838159) (lf 7600842277067709333544) (lf 34636696838159) (lf 34636696838159)) (node (lf 125907840344261) (lf 141302814277682) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445732885817342951584) (lf 6125057707475405668378) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391797)) (node (node (lf 12416524455) (lf 9371783759039157452854) (lf 12416524455) (lf 12416524455)) (node (lf 12249052440094493409292) (lf 738667307118805004) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16846348531) (lf 882795691481907236) (lf 16846348531) (lf 16846348531)) (lf 3309929))) (node (node (node (lf 112711552868493) (lf 5829873772398985314328) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258023) (lf 9372063002007264231514) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907527) (lf 84671925010446) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204578660539) (lf 7748524331441874059332) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1252047979033067543) (lf 9371909845535072895004) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341883) (lf 141303753916438) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 747687700647411734) (lf 14832853205) (lf 14832853205)) (lf 3277079)) (node (node (lf 1319065) (lf 9371846801737359360040) (lf 1319065) (lf 1319065)) (node (lf 113812943986823) (lf 1157559257807093828) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577798375) (lf 9002758790178584969242) (lf 16577798375) (lf 16577798375)) (lf 3195205)) (node (node (lf 1351112876781576204) (lf 9298122883533751631926) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 999913480378695822) (lf 9076491715581447454732) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104664330421) (lf 9002902910864219226148) (lf 139104664330421) (lf 139104664330421)) (lf 3277175))) (node (node (node (lf 9961593097067841052682) (lf 8043618169236979400728) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825639449) (lf 738678858970333196) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 91268994875406) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 137452107808836) (lf 2089087) (lf 2089087))) (node (node (lf 10404224882845128286218) (lf 7895990176750040891422) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 516145) (lf 1157559254988521498) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 115454224252950) (lf 8523603999) (lf 8523603999)) (lf 3490077)) (node (node (lf 125356406571173) (lf 9298239971626505338924) (lf 125356406571173) (lf 125356406571173)) (node (lf 99135754527527676485877828) (lf 17248698450) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803273) (lf 9076680874462378754074) (lf 136905372803273) (lf 136905372803273)) (lf 3195211)) (node (node (lf 1360121175547961358) (lf 8043735281518988918842) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 16174948557) (lf 9002758782482003574796) (lf 16174948557) (lf 16174948557)) (node (lf 136905775538391) (lf 882796790993535014) (lf 136905775538391) (lf 136905775538391)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p29638 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x172424484d510fa0b0c1408a6f0cee201407585d78d821bb222ac2a30d361a844f5869f13de15bc4e3857112a61a744f886910642169c2d28f6d1346172c161845506560cf44eb848909aa19dc3ff86bb0f2e10da22ac69b0d3e27bc35089eb0ade271c2b889530a6e14c4225803101a203340308fb685471a6c35089eb0d3e27bc2b789c70ae2254c2b6869d0a7614dc2a985a70b4a0edc7de839705461a7c34e8325064215242f1856902ee0732151c69b0d3e27bc35089eb0ade271c2b88953006221f42488287005e212c1fa822102b2171c34e89f10d2214c4193831b08aa175c4d182c301d61b9437386b90d761cfc3fd86d50ea6091433b867101420c3426e84cf00920a8c46289e7137e043409744558d361a7c4f78491050e1a844f583f5044205642e3856f0d3a27c434889d709aa03ac37286e70dd61ae435d86bf0f2a1b543d287e9086e10d405085230c5a003c19b84550bf61d743f687d89f7b1a8434e85530b4a1a6c4f5869f13de15bc4e3857112a61a4429b85310a560cac19e85e113ae16e42dd84bf13ce00bc1c4884b08e605641fa8f6913c13eee2a0875d1f731fb43d74fb78a620c9c18d80af025d3ed60928fb38dfe1afc40186769f630c6c18a879105693d062e18f409f5f01141d84fad835225c27d5c40f0f1f001c3c787c10d5d3d0634e869b0cc612f43c8471b8e363d041ab4fa984ba3c1a7d3c0b300153e9634d850f0a7d3e8e2c0863891733e8c15e82b911713e8e45a82c711a51f96241869704f60b842f9830d0c5e1f943a94f899f12049a7d0c3150a5605327cfc0bd00153e76085800a9f37153c1a54f879f0e148a7ccc5231f0e10da7cbc52b0a5a0ca23a8c75106193e5605781129f270d7c0054f91815e032230ec61d0a8e18827c7c6c10f593e360c6826a8fcb1aec3f24f898a461be43fe87a29ed3132c7c441239ed2048a0eec30d03ba1d447c5c7fd0e4d3e262768f8889d705742758061025d3e2623f84070a4610cc7c3c7a3100f1ff43ca47a98d7e1ea429146c38d86201c3434f859012201a36ec7ef0db93e0e2578dea9f031ff439f4eef803a3bba7bfc40d0fbb04143c686f18fba1bc27bec54f06913dee22482509ef3161431c4a81950229fc1944f7785da075a7bac33d08953dce09382470df61d063f387409ee316fc2a44f6f8b7615227b6c17705a609427b5c54b0a913da637f830d0d7e1d5a7b3c01d0015092612481b702f93bbe2b481a08e273bbc3894f658f021e327b1c2c91eb91c5604187151ec31f743654f5f8162002a343c6930d0d3d7634a84dd061a049c3a88f5b8ffa1be27acc5b1061a1f243e587549eaf110c20f47f18fba1fc27aac1f300c53d4e0f580628f3720243cd4f519e2a061a3d8c7b10a813c2638b86df8f821b7a530c53b064e0c9402f80ac8c7b1a7434d863d0c8a192c3278a60942f1704784463d8d3a1a6c31e8a0d0c86285a31ec6490c7a282a79ecf3d06a93d3e3cf876e8d571aac0034f4d802602427a5cef50e213d2677386f09e771a8434f8f3a9e8f001c358c6b30d613d1676b83548d6f1adc38d4f438e360d647a0c6b70ee11aa6354876906b13cfe099810501061bbc364c7ef0d913c1e0b28f0703153c0e0b2825f1e06275279ec76f0f3e1c62566c45d15993c16782876893d31a8434f85730aea27a279dc5730aea293a79cc4591e6f0d6479ac40f1e671da4777c7ef0f151e063ee87808f231a7434d8eef0cce198c14c85450a8e16ec2df85c30f213cc619d8f2f8eba1a94351c6a3000d3cae0f5817e9df700440ba49d582ca3bea3c8c181062a0c84136816516862dfc5cc8b9b04be08dc39a873b0d521acc3ed879113aa3cac796c45d15ad3cae5bf8b9b0d421a7c34e85370a5617e420586270b922e3c4ef8587070e11ca4eacb7f17321a7c34d85370a62112c5ad842d081627542f789d68e1f1adc3874f299daa1e2278bc6a10d3a3c5a767c0071d9e05d2777c5310a563bbc2604f278ade2e3a792c5cb0b9208d4791cf0f08193c863cf87908f6b1ed42a04f1f8b9e3c762a0840d0f6b1ed478dc7c10f1d3c660e785a69e2f07b42d34f158a821c4c3f787b09e27103c11b8f0f8f221e7c39d4eef83021a7434d85c30cca0a6477785491e122d0c7878f1184be3bf2787c1651e0e05942ab854b16222e3c786c1a903113c2e0b2825f1dd3150477482369e131a7c34d8321062a09ac30d4eef8b863bba783c7131e0b1aa439a8236846305941188f0383163c0675f87349dff08cc39a86a90e26062277ec25d15bd3bee12f82369df31ed42a04ef78e663bd63f687069de73bc477485409de3090c11a4eef9de23bba362c7ed0d893bc62a186a10d3a14ec298832706420c6c0588eeb0b4e07b40f98251025e0f3422180ce9d833b043c04eef8a863bb6350869d0b493bae34f869d088a1782774c7b50e731f0439c4ee78fba1aaa772c0a30026024a771c55f17353b862f98a429dbf1ab41da47838f3e1e0a76ec6ad07653b6e00d800a8d5b1ab43c04ed986b23b5e763877e9dab1fb43ae4ed38d3e1a6c23786189da3001c767c7070fda1a8a766c01300153b2e2a083591d931ec4763c7ef0ed13b1657d84af16fd1ab635687b38f661502761c4750c313b063ee87b29d7f1fbc3894ebd82ca062a75dc16704613ae60b382329d6f0c94190818d0399) (q (ReplayFast.packedGroup 6 0x3da4291408d96ae0cac1828107084615541a484330d3e1a6c29d852b015e023452f8109126e13f47a24109815e042400580270195023634f869b0a7614ac27784f3148624dc1ed808d001510ce26a869f0d361a44298852b1f96297c26084c5080a18ec219867508aa1e5a7e5c69f0d3614ac193831509e6052c49b4f6987ce3d161ec8a4291bf135434f869b0d2214dc298852b0f461ae43ca87fb086619d4202863b097e297c203847514a5041e34f869b09aa1a4429b852b06360b2415e82c711de28544c284eb021a041c7ce8a5f126e13cc04385231ed21e8c52986b90f2a10cc2028474810f1a6c34f86a114ca14ec29583e707ea290c42d808707b50c16211855506920dcc5ab83c906560edc26a869f0d3a1a4429b852b06420c542e48489086e1e543cb86b90d761b943d187e30ffe19dc3378301060a0b2431685ed01d63d142f085bd08e6237c2f9826f0545237e34d88df0186220a7a2c69116e62a5c02085931f963d141d84fcb87a20f4c2914b5788463f347e7869d0d4216ac4a981791dda152c5ab85c91f962d7a50fcb730d3614dc29580b1170a11d456d845b143d3f2e34e86a10b5607cc1de8a9696af14ec29b83970d3e1a6c1908fcb14522d7c5ab85730b9e25d47b689b69f9f254c0bc84230d421a7c34d853b0a6e29942e48fcd16be0cb451283970a963bb27e6c55506953f2e34f869b0a7614dc195832d072e28a27e4c0eb118a049a7e1c5fb1f831cd43edc7ef0fb52c1e0b18167160d1abe35780069f7f1a7c34d85650c353dee190831504d53bfe0b28efe9ee7178c4f785e09dfb15d44b8495f8ae2257a061c69f0d3a030c06085e49d9317cc5284ec18d3e1a7434d8a690be629525a5c009049e156c064802502f92cc65a58efd16612e5e34f869d017a02ec2f2462b889218aa5b0c321062a09ba587c32106363dea547c395068d28ce19d89bf02e528c6350869f0ac6070c2c44a2f84ba0a8a36dc20703391b0636086da86a30d4450ccec90a8127be05f800a93d705547b949e7848e3e0437249e1892203aa4e3c55b049e05fa4d5c5510d421a7c2b181bb0b11212e3d785409047150476083b082f3254c4d5823910961a7435085ab03b21a6c411869f146628d4518853b0a6e14c40bc85c9145e271c77685430a8a152c2aa844b13c2189c2b78a19072e3b4c5b08fc1162d27865478b0f16ae00347df49c78d3a1a840f685aa82f326ac425869d0d4216ac34d88230d3e28cc51889c702f216924d5c84b0d3a1a842d5869b10461a7c5198a35146226ac4a985cb03da271a4ebc0af0015271e54b869d0d4216ac0ec8b131dda00342a5855517262d7c2b7857113470cdc4df817092a71a8434e85530b49231637c87fd0dc921f635e87c890971a7435081f30b551646350869f0b1200c42c3458f8b22150c2c745eb8f961dda2f2c5eb0a8a17923e2c0b700151dce350869f0d3a15342f085470b0d18ae2ac834a8c5302e400545218142117e36a86bb0dce03aa1bfced50ecd0a8e34d869f13de1a744f8853b0a6e0a8c1bf85550a96154c5c985c90b96275c4d180bf08be271c1cb8483802e002a22fc69d0d3627c41bf85550a6e154c298869f13de152c1518b930b92275c2e589a3018e231426e82c90d2215142a1861b172e18a43158a6d018a21f407586e50d721fec33a86f9024a1ba435e87770dce1aec3d2844b0d4227ac1f883810a46117c25589e10822279a1bfc69b0d3e27bc350869d0a6e14c429585a50a420dfc2418489091a12444f089d7138e21f419e844b018a178c2dc847686ff1484350869d0b4a0a8c34d869f13de27c434885370a6214ac3e285c70b92172c4eb89a308960314063832b067a21f446289c702ae1374164837f0d721be43fd81250cea03bc26084b313cd0dfe34d86a113d60fc434f89ef050e055c34885370a561b943b987e301ce0dfc31784630bda11dc4f047c585461a6c34f89ef0d4227ac34e89f10d22212c46284dd0592207c33b8307050a0a1c3fd895310fa1ae43e285b307e200c44e3484b85461a6c34f89ef0d22212c31887e30fd21ae435f87fb0dd63f0c43e8fc782ae03aa7e2c22107ea16ca7e1c69d0d3627c434880c30182275c4d184d5058619da425c287050221f406089a2903f0b2426e86310cee1f1e3f186ed8ffa1fea290c69b0d3e27bc3768953050a101434e82a313e21a447e1881f1f8a1a6c35089eb043e1a7c4f7828505461a440d9871f0e421aec35e87c70dd216cc29083f107ea03ac4e3884b005a21f27e2c6910d3a1a6c4f8869f13de0a8c20286ed12a60a147e1881f0d4227ac10f851b0b661f1c35d871f03653f0e2e4848909aa18c421a88070fc5207e37686a10d3a16941db85a703b20a8c34d881f0d3e27bc4f889d71f8611142218b9316ae172c0088fbf9f7e0cea7e1c69b13ae1a7c4f783b70d3a27c435085890b22151c1b9833d1f8608e42e585e317313f0e34d881f16b63f0619a80111f7f1d9438781748ddb1bb47dec5bd1dd526fe38687d98f3e1d8a376c69b0d421a742d383210dda1a6c34f89ef0d3a27c42e58b988ddb3db44d142a385461a6c35089eb0d3e27bc2b789c70ae2254c0148f5e88ab1f9c3ff42a385461a6c35089eb0d3e27bc2b789c70ae2254c34e89f10d2214dc2988321063611542aa8557089609444eb80311346) (ReplayFast.packedGroup 6 0x9c44582870922055c190831b04a205a407586e903d61af44c08721042e06ba119c061004e00e20c6c69b0d420c841198f6d13020c6c128816911de24cc013888b0d3a299c35f8a4709aa1d8c0c687268d7f01844f74233834608e434d86a111de24cc34f8a65004e222c24881570d220c8418a85c7049e254c1db81dd0466034c151844184de17b435942338d361a7c3508a65050e12440ab88270d3a299c34880e7158a2afc56586e50dd6004451986b90d7e05cc26a87950fd21c1c21a862d0d4a10142f6873305ce08ca0eec69b0d4223bc499802711161a7c34e8321062a156458781dd0bc216e413782a301a60b9e34d869f0d42299429b852b15be11dc76441dd8d3e1a7422085bd0bc1063634e869b0d42299c16388ef1266021c34f8a65004e222c143815700921a440c6899f05ce083c0ee495f8fce1b9a49bc54d0b1123be030800b015e1152446c8eb09ba09ec46280e691071d4c186475d856a2842043c0610d361a84013888b010e002c350869b0a560c9c1908315015e1d72393c0d305450786190831b04a102fe2a78586810f018434d869f0d422994013888b050e12440ab869d14ce1a44074800b0dd61afc3f480870ada18c42e485cb148e02fc4d940878d361a7c3508a65004e222c143849102ae03a437286b90e4e2b0c192832115a6021c0e68fad157d021e34d86a100921a74533816903d6260416381e080c31a6c34f86a114ca009c44582870922012434e8a670636018418182c9058e23ac4c0812909d6016c0bc885907de1482030c69b0d3e1a84532802711160a1c24880490d3a299c043851909ba1364475817900c201744c08859043214860ab85208fcb1b9c3f386d4810f004c043475d829624cc069826b0545031e52380c71365021e34d86a1004e222c29b852b064e0c540a789330fca0354528801708f617b434d869f0d422994013888b050e12440ab80490d3a299c34880870eba291a42dc5531dd51f9634d869f0d422994013888b050e12440ab80490d3a299c34885310a56039c3b186e50b8e1ae437c87fb04f619cc475863b0252131455e87738966296a3aec0eb0d661b942e5875c8ec71a6c34f86a114ca009c44582870922055c024869d14ce2b6c07385c90b961b94523875d93661ae406386f904f623aa09fc69d0d361a84533869f14ca17242e58a47018a26ca013c0490d421a6c34e8a670d3e29943ae800b004a009c46f801f002625c42c7821b126621641428a6d15a62ac410e813f02663d8c579812911d51d76193869d0d361a84533869f14ca1a44298852b062a02bc05880b9016e02d40a58a4713661794475893309aa17241618a6f04f62bfc37f80f30d7e296c40184c30c7619ca359c2870c5a164607587e909df1eac37544338032002a13dc2c9024d0236058841c810f10cc04384890b9202345ab84230a7614dc13d839709de2e4c5af8b7306ee287c00543e7968e2cb4190831507ce2b6a277c69f0d3a0c9419085530bca178412783050a8e16e427781cd0f8a00d4530820716c20682277c7c5007109ee34f869d0d361a4429b852b06420c542b6854b146213bc2f085470b7216f42c8826d08e60a8c13d8b310c6217cc3f4888309fb1afc0ab86eb01d513be2a58a31076e2d7c5b984ef0abe1dca277ca31165a0594537856d0d421a7c2c3858906e6068c0e48b1300220cdc3ae87630d4a1acc38887670e1a06240c3835702e605c410782c30fc910ce04385c9011a108c350869f002a10cc2a584fd0ee6157c27785868ee72cb456d8321062a09cc5d08263054513f6350869f0d3a17843b9854709df00a42c44433802a14ec29b8321062a0e5c219821b15a62c9c1f38b3e88670054004832506420c5401281cd019a093c56d8b2d168e0f9e1358a2e860b1a8434e85530b4d086e350869b043615bc77e421b8d421a6c4af8a24810f02345ab84d508461a8434f869b14ca0c14219888d09160f9c00480cb010e23bc024806100ba04a44c2885b0436004c34f869b0d2214ec29583271f420f6c49b8a4309fa01c4291809d0dae1e9a1f3c69b0d3e1a845328b570a7614ac47784ef07ce0fd4521885b01460f6a477c53b0a620f322b9c6e70fce1e92277c69f0d3601242b9800b01762e5c4db85cf09dd15ce34d869f111a122c18284d508461a44298852b11de032c16480af0162041c7c484c114a613b452f44338d3e1a6c21985cf136e02dc2b9800a8daf1af436b45738d361a7c46f89370a7614ac009857307b6290a46fc52b064e0c54009814e8ae71a6c34f86a114ca007c0098027004a216c51489750b1e01c42b98ab088ab14ac1938315029510ce34f869b011a115447782c9060a1354211869d0d2214c4295831b062a19dc40186bf0dfe049407788df016e002c21985530bc216ec2de82b50986285407a8a5e91bf1a7c34e85e5019e13be5b9869f0d3602c40838b8515b6116c52944558d3e1a6c05a80c3018226dc2e7800b08672dcc5af80270d421a7c34d8a2906ee2e4c012858e860b1a7c34d815502ae23bc44680c3018229bc2e789b6811b108c34f869b0aaa0d24182808d02ae0564446802d10b5023634f869b060a108c2aa8349011a11fc2458a53111a041c084c0270015041e29b852b016211d2046c69f0d360c143508a6516ae0cac26a86910a7614ac08388df011a))) (q (q (ReplayFast.packedGroup 6 0x146e26b86bc87db1a7434d869f14d20094193853b064a146c28c83f507da217451a80ad005e00b402f805d009225dc447898711e20a1416286bc8d77009434e869b043e08844bb802f10b91ace29d852b064a0c5435941078d3a1a6c2958315064e053c49c835f0d421a7c2c8858f0386041c00546b986be002a083c69f0d360c8418a80b1020e09ac30e82c28b231a7434d852b062a0c9c0a7893906be2ac4569813313ae2bca1afc69d0d361a7c5348025064e14ec295831506be28ac2b78017029e24e435c8ab115a61644447801f10ba01c41ef8a448b23054c34e869b0d3e29a424680250ade1a4429b852b050e035452a847b0bda164431746b98d3a1a6c2958315002a005c29d83250c7a2174359c3df041a1ae21afc53b0a561acc1af83da8d731a7434d8a45134201cc55a46b38d3a1a6c522802310ba0c9c2958315029e24e40388ab48d4b1f34330c7ab0db118f6350869f004600842c7461784420fd404e45a1850a0a1c4bb8031111d135615a81d486d31a7c34e855309aa0da42f085bd0b7216821b4c4d50aa61a7434d869f088a185c2f18549018a223c1b4869f0d3a1a6c29b852b08ea086c09fc9f10c3a04fa1b4c69d0d3600742b28f7b06d204fc4f846178b72111426a85a18d3a1a6c46f82c3127113562a9869d0d361a7c193852b062a16842228f730b7213522d0c69f0aa61a742d085e08bcb02bc15a45a18a5616f42dc869d0d360c9c18a84d5858624e400580af029511562dc854d0abe1522173c7ab0f9a16c2161c69d0d361a7c53485370a560c8418a847704de295415185f301b22b7a13dc4dd1f6609ea119c389068d04fe34e869b1d8204fc52a40c793ae031a0eec7ab0dfd06be2dc854882f31a8434f85610b1104fe06b8ade818f0c6c18a80c7056a16ec34f869d0aa63dca097c5590a9104962a98548818f14c418d8327025e1a6c09280c7027e15142a381d503b2254c1db8455004e2bac0b381ed02f1009e01388e711aa03ec45641798d421a7c53e8b0315ca00340bc8af30b12161c0d18373070e268c57641798c7a009434f869d0d3615043d786a50e0e05c40d18571017a29a43238a5e804f009c48d80f3141904fe34f869d0aa61784298853b12a611241e641258d3a1a6c2dd8664818f154c298852b1f7a130a061c69d0d36199a05ec0250d3e1a6c50a857112b1009e07a80f112610096350869b004e00944758fb70906009c34d86a1004a23ac7db800b0d361a7c3508a65004a23ac06381250186222c0ab869109221acc2f685370a560c8418a801504e611ec05e4125818e009c193869b0d4214ec2958325062a04940098017015a2adc0a78859126601c41ed8a40824b009c34d86a1004a23ac7db800a818f1a6c350802511d61a74533869f14ca17242e580c6804b1a7434d86a114ce0b2426e869f14ca06bc5238025027e222c2488124827f009434e869b0d420772012c0270d421a6c29d85310a560c9c18a80ef029624cc07880f31422296c26284c10cc20094445813f10b6110c54b8b5f079a0ef40bc41af8d3a1a6c3508a670592137434f8a650d2214c42958327062a1724244823301de052c49980f314b61314260863b080a19cc3ff86bb035d08ce34d869f0d42299434e8a670b920b2426e81550d223ed2092c155050e03ac462812484370c8418a826b0ace09ba0eeca67059213740aa8691027e3ed20d7c7970869009634d86a1062a14ac0128327029624cc34e8a670d3e299434885370a62124414380d501a62944151841108ee130c2f686170c1e18ec2a481af0b8e172c22589b30aba2c3a0d7c2c909ba19cc3e3862c804b1a7434d86a114ce0b2426e81550d22009435c86f90ff619d409280ef0c761a8434d85310a5613143b941098aae3c5a05bc55d0691021e16484dd00c3055409340258d361a840aa869f14ca1b94012888b09220a1c07340258d361a8403089b30fc61a7c53280b7018a291c2448087050a25c4012800a810f0c8409f8adb12a6009c53c83150d361a7c3508a650d2218c431681af0bda2164137804f0546260417385bd0b423baa030c6e50d361a8434f8a6500c2222c0438489091a291c51280b9021106be015802d0435021e34d869f0d422994140869d14ce172c34887e30c5a17b43728061010e222a05eca510be60a8a043c69d0d361a84533869f14ca172c11c8321062a2b6c2f2844501720b9c00582a3002a09aa030c28102aa124407340278d3a1a6c3508a670d3e299402480271116055c2488287017a223405e869d0d361a84533869f14ca021c4d985cb00c2002c5cb8ada817b1a7434d86a114ce1a7c53280871366172c4778933004e222c143849100921a44190831501a60a8c13785ed0c5a1f8c35c86f9035e23ac09480bc835f055c26e827a817b1a6c34f86a114ca009c445828709221a4434e8a67010e26cc2e588ef1266034c1518321062a09bc2f6862d0fc61ae43fd873f0586018418d824500162e5c05e8aff148e1354339863b054e1d720c6caf30c4e2c02043c0870d421a7c190831b031a06bc4d58563126e09420d7c233035e07742ac818d088307ac0bd4233831a08cc04380610a7614dc1cb8569033e06bc2e384408d7b055c7e444418d361a7c3508a65004e222c24881570d220c8418a8440835f1a6c350818d12e2021c0c0869f14ca) (ReplayFast.packedGroup 6 0x44400c82070bca1a6c2a3869d0cca0acc193852b062a164437c423782ce08da2f2c111156a10cc088831b062a081c2f281d691cf1c6c50e857112b91c1e2a08fb90e0d23160b18a328223151c34e869b118a04444738edb1569217611c85e2804b1a7c34d802514be15c44b7427396fe2e6c59485370a560c8418a827308ee217456b48e78222239c475c5310a56131405984be8b6716cc2d088ea91cf159447348eb8d3a0a8c2d9864113c9239e18a832104da0c6c5cf8b2917362d0c0b2825f11ce2dfc05982b515f60a9c2d948e785461a7c34e84ad13ca278c32085ef1e25237e350869d004a29643208a068223044446ac69b0a8e1a74462c66505661e4459448ad9e863af2447c69d0d3628f451f863f146d223679e8ebc8c531a7434d86290b42281431f8a0291172dfc22d8ad690bb098c22e89d890b712bc79c47c58b26011c25983b48c531a7434d86291401044655a81110f8a1d8a42cc1671dd1209e19087fb821207323b1c69f0d3614dc29587628f8b1f140598ecc8fc72ca45a1825d15ad1f1e0c586b1800e1ac438c47c586360c5415a81d703f62e7c5948b4315f62b5c1538fa882232ad429b852b16de044423987b9862a0c84136869d173e2ca45cd8b4316fe059412f84590546277c32087b58c7e3c4a088cb6f0a6e14ac08881fb08f61ebe18a832104da1b2c151869d173e2ca45a1872713be190478347978a82001c35887b682230c542a3853b0a6e14ac18d81d7056a02cc23d842107b2044400980968f2b2dbc393cb9b08c62b5a390c7210e4e2dda390c7250e411dde32089ec8ee707ec7834763843611d430e475d939617c451d473f8d421a7c52785f113b51c9e5668b688e4b11642318ad08e371a8438d46cb8d962b0c5988261163d1c865c4845b15bd1c6e4b38f3b14351bfe350869f132e25042b889948df3052c04b46eb889a3b2a374c3590dcf001c3b487ef0d4d1916322864b00551b663da840e8d7f1a8434f86bf13d2270c2b889c48d972cc412f826315891afe350869f129e25442b7894a8d773c540c446b993b625342b889dc8d67258c4b2856f12b518be2b789688c53292c3208a4c8bbf1ee42a045b38d3a0a8c4dd863f1379168632686470055164629d852b0ad20f622b9cafb09662e7a28dc1651ea1139e0998083000e3b9c365448d8a0a1a3a1fec3fd09c214fa22fc6990b610fc610a85ae87db177c273867c87cf1a7414985db0c690da6164867486bf153c54742e78aaa0d1a161c4950a120fe429f412782b2014426d812682f30554162804f024d03fe0038f4901fd03ae2de80b1088a107a073c287092200c6291857301cd00ae34d869d01d6223c018801306d21a7c53483270a560c543e2800b137202c405c80af1492052c2e6893907ce0b0c2b38207033a00ac04740eb8062004c036869d0d361a7c53480250d220c9c295831502ae0a1c24880eb0dd61b9c3d587e70fd21b5400580b1015e052c49c82c30bda18bc2b78571145625dc35d802f10ba0fd404f41418b7e199209fc71b031103060ac82870922117c04f405b840e075a018c69d0d361a7c534802500b600c40608107156215bc1c48a2a820f1a8434f8561017f0e1c05f405d8aca0172060c59100622a9c1b48ab70d3a1a6c29b8531020e2aba018c05b01820e3401840c58a9605e2018c0c10212016c34e869b0d3e29a401283270a560c54062857112ee00bc018885d111e053c49c806f00e226845228eb706b604fa062c0c10d3a1a6c0628141111d031634e869b0d3e29a424880c48283030402d869d0d360c9c2958315005a21740a78ad3127204cc0388af3148a02bc7c940c587da1a7434d869f14d20a1c53680250d2203ac35d82e70dd5030602d834d0d3a1a6c34f8a69004a28ac1f8856f091a0e043bb87cb0dd2146c53680c1111e0a1c07540c18d361a741af89b9004a1a7c5348a2b0ade146c53683f1091a016c1a683810eea1f9c3d28691064e14ac18a80c50182053c5698a4911e224e40a084d70a450d7e012869d0d361a7c5348a2b0ade146c536836917260fc4246805b069a0e043bb87cb0dd20d7c14085cd01d62924314888e8a371a7c350805b0ac2161c2a2835f06de163c28d859181621ae228dc05b0a6e14ac190831508ee3efc0e1826a820f112c2168a4880bb1704769405b8d3a1a6c34f8a69004a016c2b78571145625dc35d8031005e223c42e828709220fd4290869b0d3a009434f8a6900b615bc515857112ee00bc42e805d03721aca02ec049004a1a6c34e869f14d2016c2b78a2b0ae225dc017885d006214ec29b856d072e0d7c1b4805d03c203347db80d080bb1a7434d833d146a01447cf88f080b71a7434d869f14d2041c2d081070d760fb434d869d00b621740ac805d0f5616443e7875b0e4a1bac34f8a690a3625dc01889e1111d164601286910b65146e0d881810d65017634d869d00b6217408385910d761a7c53487230d6606040e18977050a06c202dc1070b220e5435d835f06d21a7434d869f14d20c9c29d8325015a00bc016804912ee223c14281570922017435f8a490db2261c02d88f10a3603ac16086eb13721eac0f0872302d206ca36cc69d0d4207642d546bf86d214dc2988f5f0895017634e869b0d3e29a4248804906d214dc298805f00ba002c4c388f1058a146c52480b10895)) (q (ReplayFast.packedGroup 6 0x17d43d7872707a21cfc10a85b103fe1f0c404872e827f1a7434d85310a5609cc09f85bf0d66050209fcb6f027e0654139413f96de09cc31d810f00e61a8434f869d0d362ca40b28621056619942a285870b120dcc0d187210d9604fa139c27316dd18be0b2813e84e714c429584bf04e61bbc5cf85370a5611d429d83df156a222c31746ef821e01cc1a0c2070032070c0ce4273868209ca239c3f50a461e9c3e587c91f8909ce13985310a5612fc29b847317361be455a46458a96161a139c6ff0a6214ac25f8b9f16fe12b4139410f821e2dba2f2c299064f07640ea410f8bca043c34f869b00e6170430c844d0d3a0c9c29d852b062a19140a08663142e0a64159849f02960f643758ad715f6011c55a871b02660d6408287690fde1bba375c2070032025a322c10f00e6179450b85c10d3e1a6c30d8253173e2d0c322805b156a059c2c9871b008a3ba435685a1076919165cf8b4302ce0a642c98ee88bcb043c039869f0d3614dc29585e50b7e3b0a30ec1671e251796295810f0a6e11d45a18b7f02ce2e7c34f869b0c3a094c2f2888b0b42191436c4643895a3cda2f2cb9f16862dfc44581671e263ba432486430055043e08786eb165214ec29583d900e61a7c190831b171e2e7c5cd8b43032a170c2a486ff156a1c6c084855316222e6412886270ec506565cd869d0d3617945bf86ff156a1c6c79b849f032a3b122fac5f50d3e1a6c3ae46eb821e2ca42c9853b0a560f645a181670dfe2ad438d80450dd61c9c38a4763848626b238ac88f06b2127c35f46ff80e60c8418a826f03151afe76b83b48317081c00c81a0821f062c08786ff173d062e087818b1e822e7a35cc2b303ad18863c88b9e8b1f08340e9410f96de060403987150d72163c35f81810166043a2c7c63b0a6e14c42958473097e163c310410f862a0c84136852b0a8a1a8434f85370d9611ec5c7841d021e1c9c4e089db0ade277235fc18100e61afc38aca1706811bfe3c886cf8566050634e869b02811afe0c58f41173e06040c580730a920c54190826d0b7a1a7c34e8b8f17362e6431486bf0c4e1ddc15146bf96862e6c2c98f0a8d731e445cf85310f2214ac26281811f620c54190863d84da1b2c2d946299e222d0a0c5c58f03ae07ec5b7816503021b2c0c587190f3e1dbc18a832104da14dc29584730d3e1c844ee86a113b63c9c1ab46218e4218a22c7c1811f620acc3dc416f82ce05ba20bcec70e690d06039869f0d3614dc2958321062a09ac23a8620832b0acc33341938e2a3af20b7c24302dd06463cf86ce8223118c1ac410f8a7614dc1a0839680e701cc1908569021e0c942b087fa80e7163c0878191032a01cc0eb8fa70222163c08781950a8e1a7434d831b062a0ad4331871b001614ac29d811100da163c1ef856700e6105c3ca81928b1f044438d811100da0c54295853b07be01cc19386ff0ec602cc5b78ee3029e0c54190855f04da043c2fa83590ede1e7c38c81c9062a0c842af826d022201b4192820d0b1e043c0d1869f0d362c1c31e86bf0d7217c40c48b288c7b18f40054763862a04440368325041a211c0eb46ff864a209c08746bf924a01bc42846b9924601bc42745f58d3e1a6c2fa8ee1054517d62f785f5139d043e087807306cb02c410dc0150015043e088806d064a0c54106810e8307189c2fc410f86ca043c2b28b9a821f060c1b2811100da14ec29583df0e36043c7718b8e83072ca41b281d71dc6086c5a18b6f0ad6059414c869f0d36060c30e8373089a0d5c3f18f048b1f262434f869b132617c44c8436583ae0d9459485ed062a0c84136869f0d42163c1b9856105322dbc5a1825f0d7e113435c83568d7f0a8c295853b022201b41ef869f0e36272c2f789ce86cb075c37f8b290bda0c54190826d00e63ec45c78b430166097c35f836500151bfe2f6856a8d731da43f7873513a916461ac85f90eda0d9e3e087de8333058c77d414d8f821fca087c6a10d3e24fc4c88571131d01ce0cc80730aca2e6c7968b7e815b0c9c2958315029d01ce088806d033215a418a8325041a15942b083270a7614dc295832103a6075c1b38591039a07ac00b80ad0016043c23b83cf00e5043e193852b062a043c0a645918332159429b852b08ee06642b483150aca15841908b9b16522e3c1368b4304be1ae21b3c1990ad20c942b083210ff606642b285610a6e14ac1b384770d421a7c4b08a39147615c45c743678ac20d741b38591171d064e2b385630d421a7c34d8a39147e28ec5cd8b8f0be215c44e5819312c1066629585470d3a1a6c29881990cca1ace33182b30981066635985670e421acc37f81d7033214dc295856708e614c425f852b0a76044403683df0d3e1a6c314871b174a1d763ae8a3e8dff1acc2b38721053214dc29586b30ace11cc29d811100da0f7c38d876280e71bfc039807b107d1d8e34f869d0d3628fc4128a3b147a2e6c5a18b7f173e17c43da46b38ec623520c1c52b0a76044403683df0abe2e3c35f81830e361a8434f86b291ab23543dc48479f622ca23dcc52b0a6e11cc3dc8b6e8d731a8434f86b88e4b07cc0ea46ff8d421a7c4c68995132e23fc0388b8f108e1bfc2b7802f13151c6e1ea8b6e8b231a7c2c888e68df314ac29d806d07be2e7c5b785e50c5f0f5444745e58e4a2dba2c8c69f0e363cec3174111956a) (ReplayFast.packedGroup 6 0x279452c860f07ea292c1f884f70d861f0a015c69f0d3600ac52f85cb0b923c8c75c405f821e1e8c02e8b7f0b7e2e7c25685310a5612fc350869d0a8a169c2d280730d3614ec13a885700be0a8a13ac10f0a8a1a7435085a50b4e1e8c02e8b7f0b7e2e7c25682751686164c2dc8b990a6214ac25f83b70d3e190439f823710a61cec530878314220f3c1d642758a62017429585bf097e01cc34e853b10aa279402fca6100be183c00d82750799266634f869d0d3626744cc899b0e7f190439f47a38a8a1a7435085a7143207cc350869d0a8a169c0ec85a5021e14ec2988a93079a04240838b8f16522c4450087a314371c2475f81889433043c0398321062a09bc4f04a1783e60f32508c10f003601cc1b685450d3a1a842d283890a7614c477283cc8d631ac40c44a0d87e221f44064a05837227c2501c95f1f8d13f627e830c940301cc0d481a3165227c600a819c93db0ddc19b89eb86fe0d524f4c6a10d3a0edc2d589e903e62a5a4f4c3b7077a2d7c2aa8eec93c70a3431049e1803a06824efc5c3097a02cc20f49dd88b20d6220bc4171d71276e0dd8985033e05f414482f504dd27463768750939f117420549cd8846127c20f49c584a6067a4e1c25f031126f61318188937311344dbc423083926ce25e80b3126d26b6130823693571abc377810093470b4c1118328934319b44c8499f95162a2419449978c4e15e20c2c25f0309265621685d49327097c75c49918c4e17424c7c23902f926360e4817c93170d9c38b49858ac62612428c45d10a1262622c8356930f0fec1b64985837606724c0c7b50eb525de211849f081925d60578d5c92e302bc6af496f881625a61b9844d06dd259e1ca8f7c92cb1aac49987810761258e39c86ae92c3170c20f841d08ce24fa4aeced102e1256e265833a92b30a342fa49418b86107c20e8345096e25023bbc3d50eed0c3e1db834484eb0e241b7427184ea0c3c13847778eee0d524a8c29913a9253e0fd8ebc929b02c421f841e87630dcc1d8494b852a17d24a0c49508f524fe25a84b70a7d24e61318272926f170c21049339e5e0cda492c3d51e9e0d62491c3b511ff3d9420648f18cfe17ea477c5bb0a9a1522473c49708ed235613087fa911f0d2c211840c9117007440f485184c60382427c3890691211e1c2836c904f15841c3836c903f158440f482584c63af23bcc78b0dba03823aac3670ea91d2e3bc87e08e0b1c143a5481f870e0dba407ca1906ad20261db842306951ff62a785488ff7090c75c47f386e6108c1a447ef8bf215d40c447c186e61f041a4479f86ee0d5a2fbc5f90bee1a4c172879f0d091fb631385d28fcf1de42a047df868e0d2c1b984230fa70d5c3e8cf3308151f2e7a387c98e763ae23e0c42308151ef6145826e8f7709340bf47b98cb615221e3c3c706950ec61d8836c8f6f0ed43dac44d079e0dc23d7c4af06da0dbc1e7844d076a3d943ad47ad88161eae7878eb88f4f090c3d2ceb91dee05d23d1c00d02e104be2dd812e8f431f6c2fc479f8f52203a3cac2610b7608dc14c87548f231c6c33e4787825201aa1d8c3cf07611de6790840a8eef0ec41b98775876e0d1a3b7c6431d8e0d5a3b4c40b1e520cea273c0af09cd1d8e1c4875d802e00d23adc4af081d1d661ea83588eaf16bc43e868e8eab17ec207867f093e19aa3a9c1551f11048e0aa812281cf055c073427b82aa09ea3a7c2c113d51d3634a881e8e8b05547ae473f82ce3c921f8c69907e10da634a83688e7b1a7c7d1473185163e32397c69f1ef118c634b86308d071a4c34146858d261a12316c6970c5919c634a867082e3058c0b8417582c605d20b9c16302e502860ac80a0813b056404e40e582ae0392074c15701d119ce34a86728cef1a5433b466f8d2a19ba33ac6950ce916be34c85ae8e5b1d6c3a647278eb61cb2380c75b0e011c863d587788e0b1eac38240078e9e001a38fc74f0e791bde3a786f68dc71d3c37146f58f3e1bd2370c79f0dc11c6e3e587308e2b1f9c3ba46ff8fce1d1237cc7fd0f0d1bce3e087d28ddf1f0437946b58fde1ef2359c7ed0fa11a9e3f687ba8a831edc2a045238f5a148a347c7a70a451a363d285228d171e8c29146818f42148a186c757061919f63aa830c800f1ad400346438d4e001a0a1c153028505160a98144813f056404f463982ce3bc211ac167046906260b28188830b05940c2418782ca061a246c69b09190fb634e83ec8c2f056430b46378d323f120a7c15b029d052e0ad814a8b6f1a842db46358d3e18e2314c69b0d1d188634f86368beb1a7c31a45b18d361a322c4c69b0d1513ae34e867c85af0b5c27541b183620c343a987e70e3d14de18685231f1e1d62273c12902311056186875b0eb10f7e051806684e70594786414188b2190a09fc04309cd043e09f814100e617047b5810e828304fc0878073028209b62e18f6a82830c8418a826f0a56050429b847b0a5614ec1ef827282831bfc0a08b6e832b07ec0eb41418a7614ac1ec813f021e01cc0a08ab50e362e7c2c9819504da113420a83590a921da42a887ef160e1ec2136c53b0a560f6418a8321028209b4139cab50e3617d45cd4195862a0c8413686cb032908562de8548832b1a7415189d10c7e27320a0c53b0a560f64087856d0a6e11ec5cd8b9f062a0c841368b290c520a8c340806d0d22)))) (q (q (q (ReplayFast.packedGroup 6 0x944b04867804a24fa1fec02507f90b0e01282c28a7f009429f4329804a0ca21a9c45906a521862db822910af079c0e94821804a074c0ce81a103ce0a2c19447458532075a2b9c573125d1c1e07988d28db300f47a346cf9e421f52365c011067226fc0b946bb805e019a356c2eb0d09173e2e7833a8d43228c06988668d3f225c06a88608d3b235c48f80f113f51a6e05984bd02291a4644988fb01ea23da322c411098118f61d087968bdf0acc0ea45cf82c63eea2e5c1650d7516ce12e8eb88b431f6419c4573941603c4472453b8086266a298c0b11ead14ae0b185cb0e0e05ca209c4af08190d4602383b4867f1ab41d6432580220cda190c42d06710c6e77c83158e723ae205ac0b500c90c160fd81d2854704a405780ce812f04c40fd8096850b117436c428180863cfa10fc9111206035c43541e18c7e246a091c5ef06a1043e00e836e8213170c2a441078bda1a0a039c44d081d00de00b8f5e805b097c456402b80220cea012c02b021e25a429d80730a560f74103802d02120c9419081cd011200941b98036818706a40c34073804a0dcc015807312d20db202ec1b902f500b6012837300e61a8434f8644804b00b40128107021d00b6350869d0a7614c4012854b0b4e285c2d24025971e00ac03986a10d3e1a7434d853b0a6215b4016810f0212017410f80c305021c941428123079a16942a286190c36113475b802516362e345b18a9d002210b41de8337031f3ca42054123850a171c140802d043e030c08781090ada063c0128b4f0712048a0c7c109021e00ac039853b0a560c9419081cd040e063c1c481e0850b0a04392802d043e030c087810900e614ec2988285079a15542a485b917460e2420942858ada00ac03986a10d3e1a7434d85a512a615145d1861b1d6e0092140c02d043e030c18d8315056a00b4039869b0d3e1a8434e802b039e169c2a2861b06420c54135819713ad087e087805d0a6214ac25f86cf0981048e350869f06420c6c1288b1b048626a44a18571134d031e7918234805b00b40638123018507861ee836c824700ac08789690a62101429589d7098100b60168b9e818f00b45cf869f06420c6c0918b8903c22e14313810f0212031c5868251167a090c1c489a883c300ac34e869b0b760c140e786648247048c5cc85c30d361a74332829900e61b0c42b8549076e15545888b5b1686004419b8765031b1c7c31c41238aa63ef2063c53b0a6214ac42b80c3079a130405ec2b30e4902b60d1898e804b2084012402d8056043c01689690015009605e85a1004900b608485cf0c7600ac03986a10d3a14ec2988321062a002447580c7039e16ac18285a7067e07841e6812300c6028c01780ad005a09bc151819f0d95048e004831b062a3e7415a402d80921a8434f869d0d22018c017802d031a18fc1408973136a260c53188ed126a087c15f827d01e60bac09142818d3a15cc14288b310ea252426882c505010a16350869d0ae20a144d8888911d20afc24884d10d7915ce350869d127a15c44bf418d8d4206342d9857312f615c449d45b38d421a7452c857112d915ce16385b31162251443984dd05030a042b945b38ae20a14470888509ba15ce24886bc831b1a8434f869d14ae29744b5892d11c625f444389af043e0bac162827f0e89031e31d88eb00120424087856d00561c947db863d022e031c4108eb70b662e6c2f8857303192086350869f0d3a20842d0863f141e284c2b8895690431a7446f818d0ae225b43208954831b1a7c34e8a5d0c822822063c0c7031a208231ec321062a02b4103863c831b1a6c08b8027031a2bfa410c69f0d36297c2d08a148b9f104c5ad859313c2171c01586a10d3e1a7434d8321063604244f486271042289c51485410c821f644fa81cf0b5609441db89a90b9e0cd24f4c1090d421a7458b8163002215043ec8337076e0ef42d581f31535104e2aa802b0d421a7420985a7039e27da209c5550c7600ac03986a10d3a14c429585490b4e073c50084bf08260d224f0ca0d0b2627e40b187b310961e0476a89e113d22d7c2aa8eed076e0f241d98041152d27a600889e9066d278601586a10d3a127c4fb84ad0966073c5c28aff0b56169c05983b70a8a155420f89e116bd27de2d0869d0d3627da506c5530c7600ac039869d0d3614c429583050a92073c2de84bf140216844fb4a018d3a1a6c4f98a230c8228824fcc109162527de4fc863f13ed27960b180110e7d27862118334933b1f441ac499b8266020a3d5c40b04861eaa4ccc1a3018925a6192831500360074106485780561a8434e869b0b5616940e785450cc9030e01586a10d3a1a6c33180c30a8a3c6232cc14d0cb121560218f4690a725a419c405f802e0dba015c02b021e01cc350869d0a7614c429581090a9215542a987a3079a16ac0ec8a9316b62c445cc800f077a017c0b8870d0fb20cdc19d8373085a2dfc00b80b106da3b341ee47e3815e3b323d1c1f303a51cfe7dd83388d87155c2a4405f821e068c500805e8c1f1bb434545c982ce15021f8c4ad081d09d612e8858818b00440b8405f818a2e3a015c10f00e600ac12989e10fc500ae08786a10d3e14c429587a30bda01742df85b916fe2e7c25f8b43173212b40b3899900be00ac17482750c821cfc7898a5709ee0fd4506868684eb0ba42f686a10d3a) (ReplayFast.packedGroup 6 0x220a54bc2c909ba0fd41108491050e14dc09a80e69527056c489815d05d60b8c013860713752a3e2778a8b891e3f1a544c53902b60a0c13f88f5120217743974a6f8a720c7c0ad8811100a1a0c2f685f50b8e176453746058a5a0c4c302862894fb056c0ae82d905be24244acc607004d13f614184fc8ce7056c078816110820aec29c831f07ce18844ac8a65125e15b42e38673100221f431b46078a5a0c4c303862894f314b41898a778c5229a42d84a6f8ce624ba50ac15d02be2852536c5db0bb2034227ec21d09f929a62df866891b7177446d4a6782c2056c41d8221122924b60ad815d122e03cc468470782b60574383486382b605740af886301e621aa471c8e301e224b2532c0f109ba24ba438c15b02ba057c43880f110d1298e0ad815d0c9a19042b9491982b6057431f87078e0e2462530ca530ee20d5252fc00906da0dc41b9844d05a929760ab815308b603724d5c15502a626aa407c377101d296e0068011077d296624084f50a45295e14985dd0c692956021800694a705940034a5186de0fe41b84a4f8266036a092c5b9024929362df866a8fbb261c25887dc949716ec33c866894931ad43844a4787f616da02fc38900bd29163c283b48413108c06742038412080c1944a4382ea179411a4a41853207524d7c557135d0cde19b839b06a928fe2af87fc8e0b03b4019448d8b7619e4334866505f212320a2c2dd05521c140a2458b8ac20e1c2a7858a800b14cc2968005080a130425f815d02b60acc7ca4a3d86e60b9a354c6a90f1528ee3c587931d7e28e638f8a32946f05840ad8814946b28d401e804314f528d653a803f153d28ce75e8237146307ec3a24a2f853208d2436c45d0c39035e0ad815f10da035c4904a2b84a20342514c2991f51289e14c8f9494430dcc0d1858c943f05840ad8f4c922317047b546eb815e2bc219fc16102be00ca00dcf4b02e10016002804500820cfc53a4005800a14b40b0815b02ba14f400d83d9012a0244375800900ca056c0ae8041008e29ec51081128037001418f816102b6057418c83230626006c047881903f6010402383ad1506267c53d80b314ee044c14c8a1e875b05844ab40058026011c51380050a5a14cc57880bd097d00160b0815d008e056c40c8091079e0edc24f8a29075a1dfc75f891115ce1a6c0024a2982b605742c98b9d0d362bda488c16102b6023c0fd815d1d7a002c05980631222097455d4a2780822a42512c25d1d79288e31985e294430a640b0815d03f6073c0318a771506287e7d48a84867f05740b08f54800b2ccc0028593067d287618f8323002a0732441c0e912be220a50cc963046d285621180d08f770a3c144819e83d307a43dd464589be140432249878962103a416c38d002e0db23f2c83f01a620b2316c3d50dd111f6143849101d21f9404f447988fa149c23c43ed850e18b21adc4b1081907de24c849306dd07d60fa81f706510b562058f2906710b0e16a83ec817702ec03540b786b60b0c1a384e5016d100e20189870b6d284e2b38f709423116c2054a0f8252044a506c1b9002a15442b18985140305f402e819f05ea0a2401249f984920ca24fbcc8d07aa39020f1c1d503ae07a40f189f5840a0ca24f7cbf3133707ac4cd49e9839207b40bd49e38b7e1b0a4f0c55f1ee1266e0e981d5110e266a4d3c377066d263e2168816926b24d40f6898f126a204c2ab89a7136205ea161c2c30a1202dc249853e87fb14041fe49a983da155c2d6499b83d611044cd89a902fd26fe256840c935f07540e9817b02fe268c16589ae93530b2c4d449b5910e0ca24d8c1d503a626be17789a9844a0ca24d3c935134705fc147817a8d9f103436787ec933707ac220828f02fd263e49a81e9131e1eea475c01d11d5100e20185b692ff06e44bf498f8aae24d24c1c4e50a7d25fe0bd82d302f925f600e83708a1f143c314497b802a06fc0cd496d895a25b24b9c37706710b360eb82cd03a512560e189f087fb12541fe496d876a3d94207496b879a16a24b4c28d13c618d4300812492c307c4156c2ad03a9255e0f9806692a715a400e89528517074c176828b0455254e0ce828b03ae0bb449dc93b03ad2526286814e928b07ec041494385e2053a49fc1ef03a924f60fd81d09277074c115c22b059a0ca249ac16702c6371a47dcf77033520760f181d2902b006440a481b82c2057c00a881a902723ec409816102ba057c0b3816501962c74004881b837200ca40cc16102b62052409c16702ca204c47d855d163a20644f781b902f920660b38165002a2c72409c31f02c2057418c83230626058c40988191eaa2a0240cc16102ba059c7a98a849027204c0f688fa902f24d419d4815840e023a409c0490a7a14cc1e6816102ba204c40e881500a22062409c1611026015c0278816902705840ae881b00a6204a49acf290819246e22d8f36922301040f98a8491f7059c0b18b04910305840ad815f110220b4038886e91ef05840af8015006523b61fd82290b6d23ae2b4836c91d3169c1ff85b691cb02c42aa844306960d2420e841f072614041fe48df81c20d6437187708d63059412e86b091a70a344ac86350c02182c7b5472f852a1cba459cf8b03bd127624e863491130f241a3488783a60bbc0ea488589c2139420f48758d921b7404187b501c1009601289a290e7)) (q (ReplayFast.packedGroup 6 0x54436986610dda0c3433882870b8e17d445f42a594f2199c0ad815d022e048403488a502662b820bcc57302f2048631d852d0626056c0ae81170ae601a409088cc82f3057403488cd057a1a54093815b114a0b740af8869022e14e418f81510cea1fe440188051f0a105413c828704fe230c45f88bd0c0e009c27f86830f5217b424588db0be9049e0ae8069119a056c45282dd02be21a40b08837022e0544191851f0a320fbc1fa83e90d3a238446c859b0b2e15cc45c81270cea201420a8283050e22c445f8581148d049e08b852d02b60574189863b0243190408fc5b1004d01a608b815b023e21c4078812700d2048417e82a514fa22fc24881790ae629941b48a030ffd05e608b811f01e2049c034812102b6057416f802705b224240b08841057605e447082c10d22167c2968313060316c431486131ee10b061fa804f03be1cac33080a082f314b429e8323062616542db85b113c218a2034c16102b6045c08f80f11082057434c869511c224bc2cb8599123e01a40288a6a824f05840ad8117023e03c4420852d02ba0c4c10c82210d2223842cc8a7702c2056c08b811f01e2210411088e102ba0864348859b123e16645328573057607841b4880303ba049a090c15b022e047c07882bb10e205440ae83190a66048428a8517090a122c248848f1252249c45f891d0c0a2a24013841514de18ec53185d909d504860ad8117023e03c4438815d024209e4143827f121222fc4808607004e04e42b98a6514c60da440187f91f0a05e427b89290c1a2ad433988e082f305840ad8117023e03c442081510f520fd434188e10bda2ad209cc539063214cc1f385db149a13aa090c16102b6045c08f80f110820aec43881510cfa1d44186887d151e048427e8117023e03c40ad88f5123a14f419185af11c2160c2db412182c2056c08b811f01e2210415d815d07de0fd434e88e10b361a4402788b2823f057c43f8301117e124434b82c1023e0584426815b1226045c0a88179140e08841fa8121027204d423e417982b6244c08b852d02ba14f4191831302f20bac01385b70b6218a426ec55f061316fc7b5417982be21fc18088bf09220b040bc811f02c221340a8853d06460c242b685b686131a5c3a6863114161fac2cc8415043225e2180c2c102f2047c0b0884d02be045c29c831f02a22a4c1808a710c6a15b45618a070e7a2822180c11715260b040bc811f02c221340af887f02b6244c0a8815d149629b401386931576281c1108121082a145c245880513fe19dc2ec8a0a858305e408f8161109a057c43f815b1226045c0a8815d061209e4143827f0f7222fc4d28607004e13fc16085db0bba15cc4ff84dd091619dc13d8803009e01443d489790d3a0fd42cd8a068583057c43f8287117e09e43dc853911a505e60af887f0a72171c0bc8279050e1ee446988be82f3058442682c112f2086408f815f10fe045c0a883010a3a145c2488179117e0774549830c8603058442682c112f2013c10c815f10fe0c0428c852086030584426815f10fe0b044bc804f023e1af2160c5c7023e0584426815f10fe056c48981170a720c7c18085730d2a13741608307043a08844aa8a070e7a166c45f89fb09220fbc02880610ea61bec09b84db92be03a2160c3010ae60584426815b122614b429e84db140e166c4fd83ef00a21bf436b809d00da01c416046fd82c22134180857309b6281c2cd89fb023e1bf409344db89ba1a5408f8161109a057c43f815b1226045c29c831f02a2057444183f5117e18d4549856d0c6e1f343e7887d0cc2105455b827912aa1ee4397860713e6009c24784ff0d1d0c0608f8161109a16642d18a0713f6014426d83010dfa0182180c161109a0fd4110887d0b5d0b061ee89fc823f045c1808303058a047c16082c912f226945058599140e058442683f502be21fc29c80a10a42198424584910f9a27fc45f845f0ada295a307c67707de183a561c22107ea3d62558c15d02c220dc46681170432088445b859911c129b629683130b6119be2cb89188b13045c55f8a4b0b8e056c0ae815f0b12009c536815b02ba226417584f302c220cc29c831f02be1c1c48c84cf0cde1fe44008f8510fa1a0c2f686210ada18dc55888ce957f292c2e381170a720c7c0b0815b02ba057c07a80fb105e1624013864d09e20b7c55e88ab057a19c43fc88011f0a21f434185ed0c4215b431b8ab1114d2af60af815d14d924ae0ad815d022e292c2c48027114a0b7443885c702a20a7c53182a70bb622f413f87511f020912470c15b02ba2384078892a957726ec55a4ab78506028408f8414956b14e418f862102c2057c558c581141315fc01d49bb8a7a0c8c31985b68b1314b418985890c06049245fc117117e28222b9c11702b605742b9490385be1a0a471cf01031122fe0ad815d11c51ee608b815b02ba26ec48180f3117d16762ce87b8955f159c2a4450f8cd2199c2df850e8e5b1cb44024aa7879e3b7a08bc15b02ba045c57b4a9d8b8211bc2104a9b844216ba3abc22107ea1d5a498c54d0c66161a0f0c1e10c8e190449841e183c2244a54bca030d191ab60ae815b02be217c24284911146181445446178bae3f1a09ec4ff0d59048609e83f5044214dc18681210cc213bc30b813301d104f6110813c91070884248828705922a5c09ec13d026e) (ReplayFast.packedGroup 6 0x18ec31f811e843b03cc0ae81611066054443184f30426027c1f788c90b2e1c1c2cd88b9043a041c33a813509b61ffa109c15d099e133438385971191027e10e80318062148c360809e820f05840ae883302a214641f788c90b36165c45c8707082a201433a40e781ca045c0348863050e12440b0815b02ba20ec44c84d1020e039c1f783f5121a24540f0c59b0d220b1402786bc820f056c08388f302c220ec0728069022e14b418981e107de0fd448689150c5216c42cb8a6883c3218c0ad81611076057444c84d1050e124434b852d02a20c6429983130c2e20143e7852309560da438384eb0cb605e448a80e91ed6157c31441798ae218da083c15b02c220ec08b815d0a7a0c8c0838a6704321a442cd890d07de039c0bc85b6820f01a40ad815d113213440b0883b01ca045c431828709221a5c0a88107004e13c409c890b03c2084c07383ef07ea0fa44868915121e166c2cb88ed0d221c1c47e82c50cea0ba44e840e7822e01a40ad815d004e084c278889909a2039443184910d2e14e4296831f02a20c64299831302be1ea440183690e0e13ac526866b0b86039c1378477043d084e18c85330c7613ac48c41e182b6058441d81510ada160c0f0413987e62a5a083c06902b6057444c84d102c220ec072811710c60a1c248869702a2041c09c856d02f20786239891482f314b4189857d0c520c242d8413982b6058441d853d064604e42db891482730544090c3f5152d041e08b84a900d103a629e83230b6d039603481170a720c7c0b0815b02a205740af80e501e6134407a883b10d6245c08381210e5e18d439e890b0ada03a448a848f0d3218dc3e68a8f0f5209e427889590f7104860838069022e0394079815b01ea245c29e83230242299c2c085b68243171c072811700d203d4079815b122e2af438382c909a219dc400887d0ff23e140ae8a4b14da009c48c84f1020e058441d8539063e048417e86830bda18842b6858101d2117c48a41218b8e039408b806901ea03cc0ad8917157a1c1c16484d10cee2014401815d149629b40138693020e054420a812105ca1ee2090c15b02be21ac29c831f151e242c2c286210c1625a2083c069022e0394079815b01ea245c0af886b02c220ec268831f02a2057418988f30506087408385c7149629b455e80270e0e1a4c1648677100a105417287b911ee09aa083c11700d2039407a815f02b603cc0b0883b043a245c29c831f02ba17d431a855f01d2041c050804f00a21a4448685a31ed61c1c2fe86010bfe16fc0f0821f15c1041e0ad816110760c7c29c863501d215b40af886b043a0a0c36a866112be1f3422f89150afe2a2c48540e987ea0fcc48a857f1215039603481170a720c7c0b0815d0242162431a80e9020e218c41980e502720fd41f988cf0afe231a09cc16102ba20cc457821d0272027a072c16102ba20cc457828302b6226418f85390c6a15b40998179119e18dc3e684ef01c905e60b0815f141104e60b0815d106622bc10e8283063e14e431a856d0daa19844af87cd08be233c2bf8a8b118d041e18f853900d2162431a856d020e17b408b816102b605740af80fb027222440bc8a09114d05e60ad815f02ba045c03480fb10be058441786370f861f347c281790d5a009c326890282f313bc07ec2831f8d03a608b806902420c7c29c85890c6a15b4074872f01fa204c0b0815b02a2057443188331132233c46380f909e61a6411083f50c6e123c3e686610e421ea40508383099a132c0078f3081fb0c7c29c80690b1218d42b68117102605840ad815102ba057c07e80fb105e217c453889b0d3208841fa8637091e1f3443e86610e4202841c1800f000e1d9409c868f099a256a09cc069022e056c0ae84f109da009c30288a28243056c0ae892d01f622a2083c0690a720c7c2c485f481d301a429c831f02ba03a446885890e7903a603481170a720c7c0ad815d01f622a455f873c80d3045c29c831f02c2057403488cd106e041c10e82211162238407488bf0e7a16044dd862081d301a4083815d02c220dc10e88b1042622ec183815b114a057c43483130922048407480d30e62230a090c069020e2ac42b9815d02c220dc10c88b7022e233411088e10b36235c26c83030dca1bb40908674806304cc09d8030820f056c0ae8069020e01b44528161106e01c446c81278a5a14f41ee4107820e049c0ae8069119a045c0ad88a505ba057c4348161106e054418c8533027218ec14f84eb14da009c349892b117e0a1c33e86d7013d04e6083812702ba01a4466815b114a0b740b088370a720c7c0a8809f0cc204e415288bf0bea05e41f38a4b117a29cc15b830c854b05740b08069106e049c0ad88a502be21a418f831308fa034c13788c2827305740b08069106e049c04f86d11f0a1984466815b114a0b740af8869022e17b409c88bf08fa034c06a8137118623743418615004d04e6083815d00d223340ad88a505ba05440bc82c1061a0ae415b88b7117a167c09c85fd05490b060ae8069119a045c0ad86990d2629cc47080270cb61654152c6030a9105e60af815d00d221a413c827f118622f43038138820f049c0ae8069119a045c0ad88a505ba058441b81790a26048453c8027054a027c36882c11f0a041a160c12102ba01a44668573057a1a540ad88a505ba057c4348539063e))) (q (q (ReplayFast.packedGroup 6 0x70c01c422982c6177c008851e844b31bc2168c6a813b31b463f8cbf03e61e8c443854b041a323465c8229044a089c12181a9128e027442143e982ca0fa22bfc4590fcd146622d85188afb3af42b9c1fb0d7115c60d485168adf1174291c51f0f261d6a255c29903f612aa28fc047000d12162c98c510e4a07cc2f78299187a1214620451d9e36104a28cc16309fe1f9a28bc2630312262c0c145158486264a266c0110a96133465d450f93d60ce21bfc33906fe0d5a27fc01102c6102c23e87891daa00aa27ec1d9060913de26f853e89e300440b182a50c7a3c72276cef50e6618e2186c30d1d71136e00b838d06dd136636e80de87430e8420644d1848616ca266c1a906ee1334267c1fb0f45133628d81870e323d3c3ec83368993011c3b744c78352090c0b944ab8c723c1c39a825d1d7e030c62444a984ba0b92252ca530bbd128e0238f46893b31d462a8485848612bc063447d873e0e8c1754473990631f42c9845f86ee1cfa1f7c4ad0b263c721f6c1a906ee1b2a1f4c5df04ba0f9e35b885906d328c475e431b9dea1ce4521430d84a6187a183c44d04a6189430f4303876e00aa156c1ef05590c0615384b10c390bfe261802685fb02bc62942fb854e12c406342eb8f1e1032174c0450eed0b960b3831a85bf011c3d742dd891601c20acc1590ead0b660b38faa8593011431642c582c63bca160c3e514b10ae60b38a54854b00442e740b78aba02da13dc2c904f50276110809c852f081447d421f92a63bba10ec201103908662af89308427006436d41e18ab211241a441b583da26ba0bcc557088100c6179803082a315a44be41398ac220b2093c5571e55043e2b4810e8247206c5064121852e127208fc5551111045e2ae8346820f262422c87d081eb127c226842081e70d541cd833481cf067c0d081b7036a27d2072c5690a9103061bb8324813b0fd404e86a51535027e2648525098d01b6231835680d30b4432e84ea8063197c28285b0804f14b40ad815d0626045c04f802714ee056c0ae8117013e009c034803101f603d4060806d09da228c0728a6d0cb615242cf81d481cb14b418986110c51030631d8a6c80db056c0ae8117013e009c0728069006203d40af80fb10be12440b0882f0d2e14b40a8831301820bec16c889701ce01b4455867510061ea41f4889f0a1e16c2036c0e50d2e045c034803101ea03ec0ad815f02ba217c24880c105f6027c01382d9112e039c036872705fe0584417852d062603cc44e81070d22167c180410780a6077a079c5a303a9039e0ad815d099e1334455889d0a5a0c4c2d886290c261672060c15b02ba045c04f802701ca01a401880f502be03ec42f82870922058441786970a7214b40a8853d062603040738691057201b426784cd099622ac44e88a10b2e229c561856d0ade226c2d88629067a16742b2839680db20140ad815102ba148c33a806d1155039e0ae816102b620bc0a880e70a460fbc1fa889d0b36229a073c15b02ba03ca060c0e5022e01a401880f502b6057c0ae80fb10be0a1c0b0882f0d2e05440738691018203ce26784cd1156168c44e40c1822e05740ad8069006203ec0a880e50d2e03d40b0882f02be217c14380e70d22027c01384910a5a0c7c1918313018222ac036868f10fa16642cf88a7044211cc0bc85370ada224415b85b10c52225432d81770a92159c0e640e78572086420a40c181ca045c034803101ea056c0af815d01f6217c143849102c220bc34b8151057a19d420a8803044208643d488a70d220fbc2cd889c813f039408b8069006203d40ad815f02ba03ec42f828709220584417869702a2193427882df013e22ac26782bd0cea200c40287a9082a0fbc1fa8219113a229c2cd8690813f00c416f806909e21934072811701ea056c0af815d01f6217c1438161105e1a5c0a8809f099a22742cb85a3114e1a4411082b9082a2044342409f822e01a401880f501f601b416f84f10c9a03940ad815f02ba217c2488697063e054418986811f0a1a0c2f685f104de225a036c15d02c2056c41783ef07ea22742cb88a68063039434b8069022e05840ad815102ba218c248828700da292c01880f309a220ec536802709e204e4034815b02ba045c0368553149600c40798a6d004e13c40b0883b09a2171c072886309221a5c40981511216027c1f787a9096612bc1cc839f0fd22e2c48783ed0b7a048c2a4835d16f1027e0348117006203cc0ad815d00da292c536802709e2058441d84d101ca218c14384910d2e24340f0815b02c220ec0a88121122901c67e38437100e1b92018c15b02ba045c0368a4b14da009c034889909e6058441985c701ca218c14384910d2e0544038809f119e00c41818219116a166c2cc88c90c1e1c1a018c15d02a2218c0b0883302b62264279809f119e0bac01883ef020e19bc464409f84420fd40184071822e01b45258069094a128c0758b8a80db045c03480e701e605740b08833013e233c0728863018201b40388127119503060b0815d10660fd411080c0813f01a408b80e701e613cc072886309221a5c0a88213013e148c2eb8863050e12447e3409f80d2045c07380f302ba027c457816110660fcc463858301d1027e08b806901e6084c0b0815d106613cc0728863050e124434b852d02b60544189809f07de23242cb8707043a) (ReplayFast.packedGroup 6 0x1cc21ddcd931a4e011c28f84c912661d94230845107760ee421a83388d5302c405787a902ce155c2a58de50d52363a3d4c5530a963a7a354c0470dad176e0b387a906ee1b9c2ed842d0d3a1d7c3b087d91d8e3c6c2a0840d074a0d522edc0af0bb61aa22ecc0070bb11b9e1bb845b0c0e1b9c1d5880e8f53059c3d4842d015e1ebc17587b98a9633523d7c42d02ce116c50887691e4211f42a047a9815e1cf402384af05b2116c352c54b0d491b9e37380ba886b10d45c18b811f0d104e21684128f1f116c0b3825d0ede1b4c3c986e11e8e103c07c80e08eef02c46c746db8aae1b6a3b7c6b7147119ce09986728eaf154c2a58e528ea302bc669474d81622f2239fc511029516ae00681630b561b5e7a3865a8b57003401f803d0b561b5a2ffc5530bfd1cf62a585531b351cc605880af18b618fc6ac472f81623922395c55519f51c9e0d4801b01851c862168d048e0f10b450846fd807e001a37dc0bb1e662842376c3770dcb116c21687d101751b6e2aa8be68daf355431f8c588dab0974369c7190e7628ca368cd3f0c7e314a365cc6f0c7e36e235ecbab0c7e2f8a356ceb90532094c0ea819f03b2068c0b746a98aa63362352c5531a5d1a7621689728d2f00fc7a3469589a23c043084691815e351a341c0af1ad119f608286f50e7519de231826111bd19ce23180e08ce3038c06d466f8e323af2333c12b04050f9e0b283e70bbd196e121865a8b47090c2d145ab848616aa330cfbb134d197e02187968cb71c3439d8a428c8318942bc463f80120a2a31ec5530a9639da31bc1a90e1a1c6431ac17109fa030a318c54300121622308c1a90c2118063c487931dea1802316cf0910a1185e05180328c2b07ec51446138012275c664461184ba0622307c00913ae35320c7c18f0055183613381a08c1702bc6b5460788b63cd405d428b9032150c103818b04260a2c02d46058e1e180638f8a428bff155473745fd840e1e8a18dc2431df20c6c42543f98aaa374a05ac0ab016a002405583f9006917d638f87f68a47116c29143cb876e0f2a2ccc42d05d712bc02382ea8aeb116c2578f3688130ddc4f580c087db116c1ac43cb86e60d12193c45b0d52284217ec78f0eb50436257851f0f26102205dc45b06ad02761948f970a7211d2018c031021a02ec04e4225879614fa05dc01d0175054622681508177150c3dd87250596094204ec09d0162120c086409d8062152c11c809d044a0c9c0088575035205cc38587390b32165c11a409d8062043417e801102c6120c05d83ed013a0eac35143ed847202743998789081a1c9414c823519110276008809c8177120c00881630472212c1528ef5076e05d40ec80ba85fb00c40868c6b09060fb425782fc87db08e420687930e3e1c9414c83ec8aeb32bc2168cba89c704a40654327990210b463d403980120e3401c410d821a0d9419344cd82ba0584031449d823a040a242c73b0c710c9e24282250b66152c1938caf06ee00440b185db18b611ce00a89d6864f10b465f431d9dea0a641938174831b00442ba410d806211cc0c68423021a07cc3d18887055a094418e820c821b1514058841d083e14040f9872505961274262810d04a20a44065449d910a138c03543ed846a31920c6cca7006208e4636854b099a06341f6849c831b004463e83770e4a0ce414c8765031a31d22d5c25d0b4511ce018823908e608942d981630022152c266842d18f632bc0d4837702e61c243868ef51d8e1f6419b884a899b133464045a39d721e9439a81d909573afc4a781d288e700c411c854b08e631a463c8ca3194a058c00881a9118a05cc3868ef51e42212c1cf840c88e7152c11c8c6d08e631ec1f68cae88e7152c11c847307da32ec24ecc8b0e4a12ac3d144738022058c640847303e61c942f782990939065e787840a813b08e477a8ed502ea00ac0ec83b7017500c604e8197006200747af8a15006208942cc8cbf002200742a585450a8610b41218caf0b2e18e439a873b0e661f6c3ec8ef50d6605d40b981d90346067c0ce8253024204b42d1810f02a20dcc1c588ed1f4a0c944b48619076e32d44d085aa8b4711340c18cb508d611c429f412d878a02ac0334121879604b403540318a96108c2a285a3019a04842fa808d0062107a2fac4230546152c11285b3197e00440b1842d18b632bc2eec3770bb7011c28f85d98f2e1dc43b283368b9f1dc41ab45a388460a8c0588225126a166465f8011085a090c62d8597008e168a0f7c47107b904ae09581ef00c516ce654842d19451666644842d191d125e176832888cf15142a1846703ee10720cbc59906ca0272018c4970a0211ec2a285430e4a1e8c0058031032e186a2d7c32904ce16ba2d8c015033d16be0df819e8b47258c11a414f85ee053a2cfc15f02ba032218ac173062a1c2a2cec67f0c35166604e8485196232fc00e8c6d0022150c2a58c8d048616643b2859b8e1e1c7c2c14599803a00442a1802b06720edc1b9810f06da11342cc8789081516662a18ef50d6605cc0ba85d503460764336819d11da16aa28cc2430b0512166588c6d090a32a428c8c4c890b329c2a585190022058c624837706721f6424285408b2f0a6439245759dea3b543598173067215d42e94595895e0eca2c4c70d0e76160e2c181728b0b05d42f286388b07068c4e28eb88b03)) (q (ReplayFast.packedGroup 6 0x1042a9855700e60e7c21683a10e76152c15d80470c2a13443cc801100e2150c60586311ad61c940f987a314be042c04480628c2b10b4008861508d62004703461580e2196c7004451873e10b400881630c290e7e2a982bb073e011c4b884510b2a1af60578d6e873f004415d85531c52058c7a386370daa1d5a039c6bd001e0e7c2168073008a0aec2ab8753095e04cc2098f7f1e420a643f486d50e4a2f923f4c2990e4a2f8a3a9c0730da3155c365c0af1a951af61cf842d008a24d430ac8071e610e7e03982bb0aa6155c6dc839f001e2fbc6e484f18e4a18543d1439f8aae154c03982bb1b7205940228f470daa3722039c04502c60044003879300e610b42068f31073e13c2318ce3f09a2384a039c0af008a058c0088f470e32001c3c982bb0a96154c35e84af00e601140b180110d5e1bbc2a9854b05763d1c38c80af0d7a12bc0998105053201c4318854300121d4a35ecd9b1abe18443fc46319c2e3a2c3088e428577155c0c080af057618c402380450da118c615d80af0c621b2c21685530aae1fa420987891daa1fac00781810aa6155c35e47eb83020cec1de86bd8d7a18fc01847e98302155c36846cb8c620aec0c085530aae1b2a318c7e9085a18c415d89350f9a003c3f584af02663dfc14c85570e4a2fb23f5c0af0576155c6a547e98aa6155c15d8df28c630aec2ab80711bb90aee05785530aae0aec0238045008218fc3f442bb8c620aec008816300e2001c7a382eb08d61c3439d88050f9d18c605785530c621fac15d801102c61f323f5c2bb0022058c057807105d61faa15dc0af0aa610b415d8631808e011431f8c60857710b42a982bb0c7e32fa15dc81308521094216801102c602bc2a985430012001c35587930de218c45a28d6f095e04cc15d46318022058c7a385570846154c3fb8813085a02bc31886ab0de2190c2a18009043e07ec6d084af026604141178874902710b42a988128cfb19f411b481380e23a421d0c0010fb23c841d0833a900f001c23e85de900b150c00485188ee7058c3cb475386e20f3c0ca813e85771d6c0828101089a115c15d836f06e61dcc1de83b90ea516be10085ae90071f9c3ec88529003090c3024705801206fc38247ff81c6034206ec239023a101c06880e301b91fe62a98d6e8fef057c18c815d063e28aa3f5c5531b111fa60188ba88b5f08142d747d18e32062205ac3f701691f3e0578d668f9b001c235479980622eb23b9c04312651d2e08280d9046d1cbe37781048e5707ec43a47118fb2196a376c0af1a891b9e0e986d785321dca360c45d04c21d2c0c1446b8a86002434e438b88d60e2c1b7469d8f261d942f2c96f0671177622e87e681f303e420745ab9bb615346ef45958352097430887110e2e3bd439c80c50bca08da038c55700e113fe023859480e316ac27f807119c116ae2d584ff00e21b022d5c4ff00e2154c2aa854b1b9236fc3768dc489ff01c427f863d09fe01c4395801100e2154c2a58d051a021a743b08f1b0826144227fc4ff0b5601c405885551c6116ae27f801102c601c42d5854b0bba1cba1bdc55506f513fe27f80710aaa38d227fc4ff02c6004437344ff88b6058c03887570aaa1b5c008842d09fe0fb236bc54b1c651b060588dc28d7f02bc6a046ad808e0f5452a8a448a2302bc666414b81460024772808f03ae1444178814a8d0706a44ae463d816233fa2ffc3d50d7e1d621f6c45b0f2e15047a78f2107da0e9e1d3840e8b5702c434140f38562075a038c07101e6155c1fc40718aaa03cc0388d0e8997059c36b44a78162342a245c0b119e512260578cca886f02bc667437b8aa635f2038c07101e612242aa837b086e1a540588e0a8913155431f807101e602bc21b86ad0b5606443d480470162325c60a83d5026625143d14437816217fa1bdc5550a9602c4735407188b603cc038837b0616122402387c3095e1e4c16c871f001a18e414c81d50aaa10da244c555015e355221bc1f317e90dee038845b0d5a3d3c79087c30eb218fc1bcc0af18bd01c60798071061638342ac8e288617116c12e83e90ede1dc43c983ed02b30e94207407181e6116c03887c30f163b1c3ac81588143155431e407181e61144050825300e2056631f815880e3116c1ea8759064e3cdc3b684cb0dbe1ce406f8eb9091608ec03840a18c7e116c07981670a8600240d0819f034602847a7875902b102860fd8159008a02820acccbf0ab2326a050c7bf08b60f543ac86e9064e3cdc3b5876d001a132c2538f610dbe020452e80a10aee15e434c848902b102861bd8379086e1e6440386c10d160c2c05047c388b61d6a3d7c0b1015e35623d4c0af016235da356c2430a860024386873b0d5a18e23bbc3d5027d1d462ab85530a9637ba39ec0b11a451cb605787768d5310b43f345db8aa6152c71345d981621d42230c0af19a90eee0588ce681e70eec008855701e602c46f340f38a96154c2ab8461077600440b385d9085a176c6748377095e104c78e878b0f123b1c76a80f28bb728443c58ec70bb6183e1bb80ba8bb7152c2ab8dec8bb333b46f784c9895e0ddc30344618776004423085570a9613241bb86130dca02bc0588d46899302bc6a444618aae154c3074451815e1cf221ac72d05510eee0b385db0d520ddc05880af0aae154c1dd85d9008e01143a88d470d2a) (ReplayFast.packedGroup 6 0x15947b8809f01ce011c24440e78532009c073448982ce01cc7a3873b11ae08d2073c009043a07a4073431b815a021c2b2807300120c6c008869100ba20ea18dc0ad00e615940b38125015e2bc46c988e106361a42056c0730aca02b42a485b90b7e1224077809f0c82004407780730b261a1c6fb46418c821bfe21686bb82ce0baa320c5931d65090625788ff09fd02b6244808704821904056468791c20c4c47081e910f902b600880730aca15242dc85bf0bda1aec34380ad100a37ea35dc5650a9216e4004805d1be51a1e4388b2b11c11906257816711b1184e38f869c88a3059c22842418aca011c12045838de21ce43a540e781ce092445c4241895e0902244c4890b06004400780730aca15242df80af0bca164c4168d508bcb164c5f045838912004400780af0aca01cc2a485b90b0616fc0b385e5001215043f38f1d0fb211341b78373066a0edc30984ad1081184e0fc86bb02f117965ee88db17c1160e039842d15fa23846a6448980e615942a485bf0912144e2c988aa8913159403985490b7202bc0b380091b4210b43dd42e3808a318213dc2430b0509964678a5e84ab12b4120c1670012001c16c87850f6d08f611c86410bcd077621685e4810f01cc13d800f0022021c1dd882d0e99021e46e827b0002003c00880730aca15242df85b9010e07742c9825483bb01cc2b285490b7e33bc57088e0810f15942f680730912184c2168737054e12c417d835b1efe090411e878d0f261bc43f8871f020608dc17182650e8e1bfc0ee880b00c2021c28986870ca9184e0048cf700ba33b2244c0090c2601742444255854e12c4008800f0002059c3d98ef910b2236478e86f10e72095421481030e9e08d239bc00919de017467c427b84f623342b2807300123dc469581251a4e090c47982a7011318e439d87330e6e3bd43f8817503b2164c25980470112195c1db866d0b5923ce2ec827b91e601cc2b285490b7216fc13d479b8f361192479c0730aca15242dc85bf119a218c3e684ad085a090c300840c91db11345538370919b01cc4668ce7159e2382466c56500e6233446e85490b7209ea470c1e903da05ec4d189b084f7059c47082a70b2612c42ef87b311b21bdc3c087f115b213fc32b804704f523862cc8d3a91bb23342b280730a9216e40b388630f9a164c46dc4ad11b310b478e42ff862614cc18c82b505fd235e11c81ed02fd234e32b827b877a09ec08148d18b2634da467c4ad079e248a466c073119715947b848c9943605c2393c1d903f61c9a31ac1a90c69231e27e81709187097c75147eb84c21faa45fc25d04c2388230bc0090c2d22f670e85951d3922ee12182e4917309a4194472181621c8230ac0b10c29221605880af1b2919360588d2881f303e442844f3808604cc44286ae828b117412f81631e16177c2a08ef905ca1e5c37186b71e420d9c11f8851104a103c2fd84f300ea19340a248b7815e369a45ac0af1b5522ce0578d9c916302bc6d048af89620a9c397c04302661cbc35745838e3e1c3c0048582915702bc6d248a9815e356a453c0af1b312296597899b1801203622e8851104a098c4c385fb026a04cc09b81890d0a0844406871b03fd22867e388118bae204234bc00f0d2d227e51d840a900f2d24403489b815e336a44cc0af1b45225e0578d6c912b02bc6b848918852109429b4889815e3582442c6df01c1220e0578d5290ff11740cb89ac90fb0ad4013405d90360172438cdbb0b7236e2435c5b910d318cc2f34863815e337242fc0af19ad214e0f589c6909b02bc6b94843815e353a420c0af1aa11866319861890071adc1b447bb90061502056c073015901764bf8a05037201740cf817d04460bd43dd8328837726140dd8a0090771ebc056c1671e2a02b241bc56902660672419c2f30c5120b64cd81eb0999207600488139032081c10f40ad84ba0b9405681888cbf059432f48079336303a402c2a704e91fe649a851e8fd7336c12e8d608f9719b43b9c2390bd11c860578d96857709743e3407380e201cc15d855b19fa02bc66885450a861b0c2a98ce51a3a196e00885ab8cb63c84209455b8162345a235c5ab0ab6154474542bb80e60aec28882bb00e618f42a9872108d600440b182ea88d701cc15d855719c111861d08540857701cc3b985d90f9600442a5855308c21f34216824308d61c3c15d8173035212223e6c0af19b11f2e3b980730aae184a3b9c167008e1f2c3e680110ee601cc3a947cd80e615142a186c319d51f2e03985531a651e660af85330632057418f8539089628aa3b9c42d0f991d4e0588d248e630a6411b46d79e8e1b52039c0b100e51b4612e87ca8c7f2fac318c7a30dae1c92228c25d143108c61298a1880e7155c11880731bcd0f160088772844b0f141124231816201cc1188e4a85771c3c38f880484630aec1218011046202c40398011057618c42288e1d0c7e32c2318c0110576090c11882bb00e61cc40088045099518560578d9088a3010c265423184ba1e9c0ec81d503a60a640fd8230857702c415d43b18aa6152c65d419d8012067c0ce82530e550e7e2a9854b1d150aee03985531d4102263ec878307620c92039c08900e60aec2ab839f08263c846db86d51b8d0e7e03986d0821702bc69f40898aae154c6f98073873e10b422883a100220aec30a863708a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x221c090812d00d20ad429f85a7062e11c426d840284cb09940398f710072130c49a80090a3e0d42261c5931cb5099601c826488c307c415581d484cb01cc49a81251ee2213435e842d0b2611841324369926a01cc44a82850bba12b4216884d1ede1af21a8c4af0f261e144c0835084ab07640a2c6e703a900e60a28255007215a42b088bd028a00e42b0809f1bcd00e612a816706d2130c00887b50071021e39287a3053207ec781403989860da4043814504aa22142ca874b0e5a068c09c84db0072142447344c384aa0da412e81450986003c18d863e898701cc0a284c306d21edc12a44c38dd62384348436984aa0da426186410a2605140438e21002201cc0b380470b261abc71187391ede235470f45138986004412a8369028a059c28982610c291906261836900e6021c0a282550c8222fc172885904860a9c70f8f6f1c451906261801106d201cc0a2825502ce2074289826105ca177c42c824305720a9c6598f6f196d185640e800916fa32c4023821f02661cac3214513828a021c75144c380e605142618b2311c236ca261c25500e6021c0a28369098609840b38009103a19046358b0b008604cc10f81fb10ea1cd432189ad001e0a643928bea898737a45c388e086d3051430a427b8472068c77f4255828a1d4a0cec36913a905160ce808702ce130c00881450ac2095413d845d0daa0fa4790851284f709ec42f474b80221d2c4ea829903aa075c0ec81fb018a3d2c0c2427b802234b413d81a91a661d2c4ea8299054e165c69b474b8e6a1ccc75f8ef5118e061212ac087033a130c0a2856104aa16547544255810e34d207cc45d01f105162618011033a1d2c12a845d028a0de436a80f98dc23c8407c41458e960674261825508ba00440a286d51e42059c289cf470756103a12ac76902ce01cc004851304aa34cc7b78d368ed301cc12a87cd1ede218c12f81670b263c2c40185de8e97130c008819d010e1da43a587b782ce1ed602386d68f330a9c228474b833a021c261876900e609543a587798b260fa23b4c16700e6002444d82551a723dbc69e85138b2602b2261c19d0986021c67586d50dc23c846fa845d10a2103c36580fb13aa1cd475f87db1019115e3698f210eb506760ce84c3010e144c22b85471b6e38ac130845d12ea0c04716874f0e8e38a23a7c45d085a065c46a474788ba098433c8597053226b430e8735093e1f6c47886628b2f12340eb4457833a144c04384c30b2e38ac130845d0012115c3a38975060238b23a3c0730a9216ec714459780e6042c6dd826108ba0c042a48dbd0b7636e4216840b0f261c7c4d687e9001e0ef43b44513833a33d213dc011085a090c3f686050fad09560088009085a090c302869c833b15a43a381670b2e004413d8255103a0674130845d060213cc661816704c21174279881d00e615a42a485bb197d0de622e826102ce1abc16c86df0e72038407d89ac833b15a413d8011010e059c0ce82a709621cbc40e8cc0833b2074008856900e60de402181330d5e3d1c321819d0dde1c340d1817103b2075414c84af02090de66628f6f198d09562b4859700221d3c40e83790c76144c12a474f915615a42cb827b00e615242dd88b08e9722dc7b788b48b2f130c04386cb0b2e0a9c3a5826108ba0c023a5c4b10ad2002458a881d043e31c40fd804302660a043da87dc8b2f021c26186cb0ad2059c004874b1bfa2c64130845d103a087c63981fb008604cc2798875001e1cd45f8859713591d2e04384c30d9615a4039832b0a9216ec40e8799043e07ec3a582610ad200246f98c6d008604cc20988750f151d2e10f82050402207403985690a9216ec6fc8c7112c2010c19481bf106e1e2c209474790be1d1c2b481670012234405647478ad21d1c13d80730a9216ec6994747898633aa390c26108ba1eb2309c26108ba1d6c099877888af0044216861311a90956022825484f70044004842d04f61a721bec1670d621144798893305b206ac0d682a105360df422b88908d0f19e42f4464180e6002402e858f91c207b418983230b1d07a60f489f889ab2b744704287850e2282261c4c3063701cc2a4832b11c207b4057831a8987158404f431b8a6614f429684cd03aa0f3418d80e98cba16b204fc07311c203a404f448983da271a056c5411e4202b2168c3330f2d027e039832b11c207b404f41ef8012276a073c31306321352056c75b095e011c476409f8a6614f4266896a81132c944704087815a039c03985650a9216fc26180ef013e1a1c0448011008e021a044c5931bd5021e03980ad01ce15942a485bf098603bc043809f0d0e07bc244808883df02b407380730aca15242df84c301de027c2dc832b00121a1c40e8799043e16bc0f881d505a216b42d383ff10c204e40f784da8987164c390431b91c21a1c29984c281cf02b42b280730636039c0088f7101de027c3438de68c7304cc082448985320a9c6f58e2303aa097409281d90f4e3a9a044c0730aca3dc4043800908a236cc71181251c3e090c04440e780e615947b8831b015a122402380e689130a9c75240e78aca0494056831b01ce01cc7b881671e8e1cec6f386391d4e2e0c25980091e8e1aac4b287f50de2234a073c0730aca3dc4077809f010e039c24486410e6f011c22846418532009c470448996462382073c0ef00e6) (ReplayFast.packedGroup 6 0x1f8439d845b01ce1b5408583770c1e1b943b68f1b05f9042e30082611d7208e408588a703de1b2a18dc0e700e604dc0be808914261f2c36a897485fb22643ca88b0850f3f1c26c417d82fa0926044889682fb04dc0be821d88b608741d483ab123508760b386e9074a0b620bec16707da04da0a5c54107421e5a09bc0890c9d04d670c8e1708ba098443f85bb0cf2102c14c878b0cca1f6c47840038006000478e83331db90226044817d026e24d409a4137866212bc30341358a4605f2044c073011208740be8a110f163b1c30781351ca200242b186bc826b05f419383d514221e2c763860f08e2003c03980e70112284c10e80ef026a28443c58ec700da0dd4073863b09a904d609a81ef04922e5461a814b197904d66f882fd18e1022610e817d01120c6c27d800f02fa28443c587db0dba039c03986fb06ea18ec28881351b5a2c744f7413588b6098c42885fb0bf2037c09b8135050d14464038dca89f728443c58ec70c1e039c03989e1064e0f3c2c78dc4863724d418d817c811308740be8a110f26059c320878b1d8e183c79080e70c7601cc04486fb06ea135436a866689ab0c9c508878b0fb61b7422d887f04c20a842fd85f901be13ec143c2870d090226073807313c21b540448db48637116c086421d82fa116c0088163021905f6090817d1c8107a62f485e10472189475c81e39f8217e20bec4d501ce048403981e9001e004410e8a1303c605f421685ab0a2505f6130845d10fe102c14c878b0f26075c02d86dd0e3e08140708eb9026608e45548c6902fa2ec210ecdb11642266c5fb41e989aa059c20285110ad6039c090807303d210b418d81e308ba0984279821d0b5716ec3a3421d9bbe2dc42d9821d0b56016a0f4c1670636078c22e826110fe13cc14c81d700b608041028aa903d231a20f1cb751bc2092410e81e30b570ac40f4456b81ce04840398f710ace0c6a288c6490bba14442b6812100e6039c2d58f6f0ad616ec3a3842300e6039c0908b750b76165c4b08679056217a412583290daf080442b46498bba14442b6812100e6039c2d58f6f0ad6059c749845d04c221fc279862f8532016c65345ab8b56177626a80e7024201cc7b885671c29144626a80e7024201cc288862f0b5716ac02386488b57135409085ab0bb918be039812101ce14447b785bb0e8e18ba324c42d02420de474b462f9c32158c74645dd82ce385c74b845d04c221fc279829900b632a2288c9e11ee2159c70944d58a220044007812100e6135412e85110022003c09080730c622a1c4708be88a27377c5b8899b1849144609080471c8205960b286d689ab2cdc2ee41b993ce3f1a073c0e7037222aa1b4c37703eb06a431740e78a2600440dc807301cd065e22c819713a906de0f783690a2213520bec17d02fe06dc0fa420b84d2082c0d0415782a6055c06d458f91c2287c2c746018c022222085c10b131a22a2300c8b303de210a289c0730372144c073c0e70d95144e0dc88970372217c3b486fd08b606e449a851307da226413086488a271bf40dc80730a261804458464b86e602ea324c6490f161e4c3ed871f0bf6192c11b476983721de44ba40e7815e039a37ec1b90c9f04840578d868c931174207864f0c923f0c11b46e788b2102a31fc24f1319144622c825f113d06e631f80730dce06e400780110f6906e637386fd11a218fc0778935001215042ef88550e1e3144103805b0a220b3415a8297037233ba288c0090a211b9e373801101de18fc03980e71bed1b9e37386fd0e5a116c31f84c301de24d440785411caa21542b1838b192516861bb85a10c6d1bf6373863f00e61bf43dd800f0f6a1f2c3b786d51b7a2ccc3b4476f969a1dbc6e647cb9e9e3c8405d833114211eee37e86e70e9618fc077807301ce33ba3daccef15c2266c5e8476f933630423b4c99b18051bf6373863f00221bac3a58d0700221d2c31f8cf900221d2c31f89350dfa1dc43c987850eca0bac02384af066e1d6c196834f075d1bf635b86fc8e9724d4291472d88b61cae02384af05b11bf6387876f0c0a18d412f82431a6234f422a8d3a8dd724d416846018e0e090c30046e78c7e048474a46bf81de24d438f8a55195a391c1c5805b0ace0a644d68e9a8d7b01746e346919a6a115431b8d2c8ccf22946dd4641801e1bf231fc9350b260b420a5c0a30cce052a0ddc563037518562dc86330bc11776603899b1b8115be39c814d0ade08d20f7c56303dd16560d1819a8adf1f2c32b451f9a3e1cbc65545138b722aba1c5c207059a0e2a288c05b040e0b340e982b503b2266414b4471926a0baa201c26110d90e2e02d818b05da0ad2073c8e103da039a1b4cac111c2337a18dcb2111c236c218bc1c902f10b4625780471e3a0b4476e42fd8ac60d02132c2eb1b1504862028120831f3afc77a863481f303e47a3412d8b263692090c12d031e04842b080390aca027c49a80471cb2371c22e801105f9063e01c8d02825b00e444b412180720484008831b1b8d04860968935024200e40048d03031e15bc72e87f90b260d420c7c039025a24d42cc80731ede395a096c12100721444039812d085a1af47b7884d0b260da2096c03906361afc09088950a22117449a818f08fa0da4288412184ca004400780731ee200e40048549024a0c6c35f8b0517ca03bc1c581f30e4a)) (q (ReplayFast.packedGroup 6 0x49c0fc81c7038a09344da4249821613240018247002237b2123c72d021507a62ab817f82fe09ec0bd410b83de042c00781e90356308a0f4c10b002237720dbc18b0426016c0e882ed0f7906ae0f584cd0369059e12e81448217042c118816681cb16ec2a980e482cf011c0db816706f238aa0b3c26505360a841538299095e011c001816704ba03e418d82eb0d56190c11c8423085a1bc436e81ab0266040406d811d0ffd06ae0b386431d7e0c6c0f486110d6209c40d681ab048e07fc38d874283d33abc2cb8eac836f059c2b281b705d610b40928e28836f099414c804703ae07ec138410b8216011c1bc8e928217092415c87930216104c2b381251d21065633c86628217059c12480430c861b7415c879302660994175841305361094085819504ba0c6c06d86b1050606e20cac1b71b61042e124810b0b7e059c001804305d6108c15c87930826190c75f819503d2384c1cf86790ee60c6a0f4c6111c29042e001804303d2099414c8167095e26ac0858e1b16f60df439283bd18510926124862f04c9092612482650532011c0eb81d503f609c40f68db084e3059c15d42498492099414c804702ce07540ec86831c290996257804702ce1cac35585830d5d092600187b71c25042e709810b1d1d082e2a98f6e83a3159c00c82071032183410541bb835223220dbc4891c2d03760b380430d5e1ce436f842302660372001c0030367022410d41238f161f0a07fc019051503c607f878e8007000c078856d01fe00446db855113d103fe008845b04ba1f2c38c873b1d7a062411b8eb904220a6c13e81b30e461c742778f81048e1c1c372878b06ea0a1a07dc1d905320742066c23901c60332078c72d000702240788f67000503de2a881ba800703dc008800f01e2000c07f80fb08ba098418081b70a9a158c7b740fb88ba09842b680fb0266038436e878b081610b4235851281ff048c6f040dd8e5e03fc06e823483d3059c45740f7811203c47b380f68387007440941c18ac6070c2d840f7866203da0bec0190ac6070207dc0fb085a1d3c43f829900b6048c63440fb8ac60d0465440f781e2158c00180f71d2e15342578f6f01de059c74d838b054e147a07bc00301de059c216826481e3000c07880f7001e00440f7817d08ba098418080fb049207a414c859683d326b439a873b0dba3afc3ed8f21101905f661388531bc103de0be80f6826b1b743c5840e82170a9c39b40f7800603c407b845d04c20c0407c80fb84c211742a685c71c3616ec09a8679084607a207cc26102ce03e438c873b060e3af207bc0f10a9a000c70c80ef06b6108c023831b08a208e4153810b1d3503c60f782d1085a000c13880f70022003c202847901de0cac18b845d04c221fc20589d305321e2c36e80e101f603c44ec88c109be112c24c89c103aa0cbc16b89c8862f378418b8c2681ef0b44216800301de0d6c22e887f08161e2c36e8e1501ee21421adc16704c903de07b837885a3022424182d086631174395417d8ac205f2186c825060f28c44d642d1800615b474b82d108d6377c183800f06610c1e1bc803f0a250b46130845d02ce022400884f31d9a32a2001c4dd000506560b38599008e385c12e8451053206540b380470f8d08c600e80890015000e00181ef8112120a0bec72b089a136a001c30d02fa07bc0db84af0b26000a0f7c17d095e011c2af856d0dfe11ac11885b90d76108c43481ef049e378a0f7c59303dd05f6257830702fa1534124859305a2108c0f742498a9a18fc6f1417d801e15b40be846b06b505f621684130f261c7c12482371d720a9c11c817d024e30a2124c25d1c3609246d8435b801e377c198cc2503921102183c04702ce0cc42cc830683df153415381ee861b157c02384af00220d6c32d82310c6616e42a681670742108c43482390e563d1c226873b06190e862a682d1081a1afc3c9423182ce3a6415381c3002a08c40cf435b8022011c32d8307066315342dc84af008e1aec211886904720c6c70d82a70b2607ba18dc1670da10c1e74c87991c2d0bf600e8011085a090c2cd869c85f710b412185d308160c1c75c420b8426081c105893a85ab004475c87a50e7607643ec83030b590b4631985b9054e12c42af835b05f61e343c982390fe21c7c04f82370cda094c2ce865484930a9c0b3835b05f61e4c11c871f024e08dc12e864117ed07be2dc88690c2a08e433682350bea195a0dbc1231bc505f670d8de309a23a6204fc5b91445022604f808910bd04de33c85ac8243116409b40e78cf2039a04fc09f0112340a073c1f30b59030614c805a813f0924090817d018217b404f81690112039c03982d51a6610b40db40c1824205f422c81670eb60b443c587891d8e3b540f780891a5a33ac1bb80c107360d4a0f7c12102fa1164124875b0f163b1c3ac808901ce01cc2b682d51a66196c0f742d59ede158c67a424982fa097c090845908ad05f60be8249013d05f616a808901ce01cc0be42d585aa0224675816701120044251869085ab0224675865b1a65092603980e713c2022469a410786ee041a115c42d0fa507be4b0800919be30fc6748819040e016c2b182b11041070640c820700b6084c0e982b1038208aa0becd35142633d209bc01105a9048609080891a35042e2dd86868113092409b817d00e60224008831b0f96) (ReplayFast.packedGroup 6 0x24065842314210c9600281ed063e057c0b0876306460cfc1928a3703990d760b0815d00aa013441a4325800a18fc5858ad508b614e4296815f08ea057429e8aa102662b8c05780cb07b60cf41ea8a2c849305840ad815d107e012c45141ed82c2057c01d8a1d006907a6058803880a705840af800900690016299853d000a014c1e6417f815e120a069c25d02fd014e00283a1099900165ac80050022003c1d68a7f150a07b456a881b150609740f4405188b6107a027c3fd146204fa002c16102ba0924027860f009e001418f815b02ba0c64191831300a21a6c1d683a480a3056c0ae8050809f00140ad815d009e02bc028c69b0b5d013e12483bd0082013c0ec86090aa60e2c2ce8ae2809f2b540028091153e001c3b283bd00a2013c06a80d305922bbc0298ae3064a0dcc1ae4053938e2ba432486ac80a3014c028404f82ba057c432816102be21dc027882a84931af401f800504920ef430485830e7605740af86210196108c1bf46218d5a08e405881d5145e199a304c37f08460e5c1b987f702be0574068816102ee00ea029c16102b60574029889d009e20f2029c16102b6057402b8053105d09262dd803f0a720c7c1de813703b2154c1c586790b4a09240588445021210742f0857b0c121882124c09115aa03bc29685330982009c14c86d1049212bc1fe8aa48da3167458541378aa604da35ec16102ba0194548460f80ca29ea24cc4b307f9121622e864e80a305840ad815d11f2224c02888388767003c28042c382660402002c15b02ba1b445138b590da20c7c0ad815d06320c8c18982c3000a010408a83ad01660e96044899e85871b445ac815d02be0ecc2428011074a29fc057859f01960b0c35e4485876612141d6860f150912160b0815d00ca2b5418f83190a660c8c1898a8504ba09845418a990ace04942758a950d7a11042428a8087671b445ac800f077a05740af83b308821cec11a82391f210ece24c8b4d0b260ecc0ad815d093e12b408a80b316751b960b0815d00aa013441846d98b2625b2307c60f046d1b4629683190a660c4c262c2b5098a009a333c66716691afe3e08988874b05840ae83a48d7b05840ae853d0a663d4c1e689a88d771c3c244463f816218fa357c00d0a811ab629c815d0a66057c35680d0874b01941d284cc8d5b112c058859e8d5714e42998f748d5316fc2b286a38aaa152234bc1ed02f50d760b0815f0eb902460b0815f0026287c34b809106ba00d234bc697002605840ad8815063e0c8c35185c3067e1b0c0e646a382c2057c5a080910ec63b3401c8b588123004c048469780261a5c048469d82c2057c1ca80348d2f0584009815f071a00d2348c4410c6d1a1602084408cdf110433740918a5a05840ad853d07b20242341ca87001a2c22333c0891675198e75f84c886cf1db41b381828cc33c6c23c465b884600aa32acec708a1194600881728c9f185420746498472190e22087c88c83170c2b18f6a8c7f05740af8443019516ae2d581728c733dc417f462f870e3df230ac0070f25183e220873a85ff14b417f45cf800e173a306c45b08c62e1a1dac3b509331e0424c46018a5a14f41ed815b0bea22044e580d3124117fe1b384788beb0f545b545df86aa1776003877081af056c06b89048b670f541aa45af8a5a056c0ae8533022a044c15984be8b571104386459d802205840af839709460dcc77a899900750c5e49a83168b3324d436c457f926a15fa2cbc9350d51052e49a814a8b1f24d43204583926a1a5a252c935094902b649a80ac87df24d41f74581926a2362142c935050913ce49a84f28aeb24d4356456b926a1a0a1f6c93507d9154649a86608a8324d47674523926a1dda28fc93510a9144e49a8a54821b24d40864511926a203a23ec93508f9140649a8796859324d416444fb926a3c72277c9351dbd136e49a87e689b324d476e44d5926a208a264c9350c85128e49a86a2893324d43554497926a1aba244c9350bbd11e649a8ef888d724d4425445f926a1eca22bc9350a81114649a87b0888324d47a34007926a001a09fc935027d107e49a86e8881324d478f43fd926a1cba1d2c32b074314f42998a16873f09442cf424f849e167a1cbc93512650e2e195853902c2057429e815f049e2d2c2cf898d006a0224058839700722cea1bfc9351e610df6359899486b7142423b434f86ee0dfa122c277045e09121a0c34f070105ee2ab817a8663150c2d2432f895e040218bc6d90fa101762b4805c82c7058c008837708120d547638a6107461ec2144c289092d0c1e33c8a4b0cca141426f84c086031f6c75f8ec708b2097c3f7898885db15842a442eb808618e216ec4af096639ca09ac1351aa212b46a3413589663e0a049c45d026a0382047c08f0e7e024a0cdc01903350b5e008816308bd0b4626f84930a0214fa143c28706910aee02083bd07650a8625685930ca10a2e144828d0bc50a1e1a583fd083d0a0e1a483470926260a093c223024d05160f6814484f7159c2d74031809200c2132c0450bfd093626b82dc81cf154c073405d802a0172123c0150b0107e600888c4813f153404f41c78a9a18520e2c56109b505e63188bec824f046c17b820c8217159409240cd81be033475c40038366000a078c3d50ae9000e08584c9048e003c124810b000603c45928bfb02f2))) (q (q (ReplayFast.packedGroup 6 0x19920f3c39f07fe16ec2a986790bc20a4c0f3422d845a16da0f3c2d303ce014c158866503ae0be401242c1882a0b021ffc5530cf2169c2dd85e107fe15ec7b543ff826e154c33c85a707fe218220cc65506b109a625c805484cf09a4133805283bb1f6479081dc882f004466f800f03562f021c3c0410a010cee00980a3011d0bde02083bd09a908260948062823b15841c3854f0b0e126c317408b85661ae4005811b01160bda02cc6c51daa016419d811d04110bde17b894884f70fac269827a87eb090c23586b30ba10f6e294853508e90f3602084d8875b3b641d743a5808213221d0c6790416199430185e0873f16ec2a98686832b16ec0ca438f86ee173a026c54500990e2e2a78004819304a4064436f8b7a0dba1bcc5c306df156400242ff80e615141bb82ff0f3d0d6e1b7835b06d90c662a7831886c7170c002436186921514046432f82aa054c197415d8b2605721aec01700be057c1b643478b260f540ae426588b216441ac899d0b9a105a127c49f04c9044e12782f7022507b61bb81ec86670ccc27d433f9e9e1e0c174409384c2024a19ec56508de108420e81f786e2294428184df03ee015206bc2cb01ad0cd628183f700a905862a781c512ce08cc09c849309ca14240b08054819b1b7c39c80cc8653157c30c43258c2a102a014c39512ce00a410d432387920d7a18fc3770b650c6640f8827070e057a189c59309661362087c5ef0e4e1ae205bc8eb021e0fdc05b4119822a250c08c42ff889a26dc19c42d183521942144cea10486379a026c04d08410a1e22189de81a30054068426f87e609ba141c00f00820dfa13fc5bd088a023213dc487065a3e6213cc04509dd09be247827f0a4109ae2e0846d0841093e16582ef00a5092625684d8848f00442d042458caa2622112c26308c6037a110c65908f1087e71482431c0d080e15b824483db19541aa41cd88a23b1c252839d06a907266c984ad1b5100160588443000906fe75e81bd9e1203820dac45900e21cd439d8ec71e421afa0bbc1bd037e014a0b0c3f7071e0d1a0afc509068e0fdc06e415d895a13ba0adc3770669043602283d50db10016002841c81ef3d0c0c34005800a0a1a06ec0050505036600282d081af001414440d5800a0892069c00501ed0346002827a819700140da40bb800a080a05bc005016d02e600288e4812f001410f4025800a0092048c00510e501be002886680ab001429f4053800a0ca2026c0050a860dc42818a51083a119c27b403b90a2025c41240298172091a002c03b0009009e1ea8fae800b14b418c853306261314002804d000a18fc0378027084602ec029802915aa01545ba8b6515de1174086405580a62b5430680290992125c7638f1b08161d640488aac804f2b5402985390a5a02ec23d805501a2009c14c8029012228d4069860d0992032c763875881a72b5405d805300522dd459b8b6515de2aa406e887e81a3170c20c40cb80a600a456a8aa515722a7c1bc8aac80ab0154002409d8ac21ff2037c0911469014e02985550009014e18f831300de09ac0148ad50a7214b404e82ff01223dc42b2847500a62a8c54f8aa9155a1e3c552409d8c7e0012037c0050ace18fc31c40538bea14b429e83dd15aa057c06b860101b2014a02ac52d0a6618fc260405381aa21ea014c005005201361e483ac8077001431f80d0805300a4002831f063200ec34e8967001211241cf403b800a05840af8395039200ea014c029009a2a440028ad50a7214b418f816102b60574189815f0c7e014c137847700dd014e002863f0aba2b5429c852d063e05840ad815d0626057c02986390ace1594135809c80a70154029409d88ea01be037809d01aa1a7c025882880a7057c0ae80af0196093c002863f15aa14e429681610ec611d403786e5013a014c06a86ab10f102760b0815d1182012c424406f95aa05840ad815d02be0364350804b0fc90136014804d00de001431f815f000a05843b185390a5a11d4124805382be00140b087630076014c40d80d30b3d01be002816102be18fc3b18313063e0c64191899f15aa14e42968475150e116c037404d800a00a42ae8ad5063e0c641918313013a013431f899f08b611745438a990aca18e4068c0af0b5d0136002804d067a02ec31f881b02ba057c06580d100120cfc069c177000a157456a81cd08b62c8c0698b3a839b00142ae8ad51642034c59b40bb800a05840af876280ab0c7c189881b04d501360b0815b02ba0154417804d113901560b0815b00aa012c41e409d805202ec04e8248817700a4037809d800a157429c852d063e0c6419183130c7e027423b836306c2275c31c406f95aa0c7c0ad831310362a141358a8304ba241a014c00515aa14e4296831f02c2056c18c83230626057c192800d151a18fc3b181ed133e11d4341837308b602ec3b3876d0d4e1b7c014883f01c221bc13c806f034606a40198015150501be2bb857907ea088424885208053057c0028161064a00343b1868306260c7c18c83230c7e267c5468ad503da0dcc05d87710d6e116c0ad85390a5a11d4014833f039a205456a8a750266275c53d402982c200a400a8013150629d40d480c300de2112192c00515aa14e4296831f02c2057418c83230626057c540863f0ec62c2c23a868308b607b41b980bb0eda3c6c124835d064a) (ReplayFast.packedGroup 6 0x1644008819f00220ec412f85a2876335a41d88108862b097c12181a90629067e6cd81a919b2098c13988c90e2e076439c819f1add164669f8d471a92170c2a485531992353413186271a8218c45e980170082003c02684c9089a1e82281cda31af623bc2818d4b1aba152c6d0842d1ada0df612f82430a2a0b54399866d06f9161e2178c6081d307cc07487248a07140c6c845858892079a08bc42303cd02de05b811686e315541b8449584721254508424588b209122c1c3c90fbd08f6244846b13ca1c3c3538423047a19420a8c3cf02a114fe1ca81e08a7b08643c5453b8c4a086224ac423092914e612f81448a67265c52486508a5b170451f43998886259a10ccec71d7e0d5c5108188842b153410a40d78abe09b42a585bf0cf218cc10c8307013e16342da80d705960a3c30d868900a508ae1bb85110fa608ac2c984231a9a079c6a843939aa2164c02581ed07aa3b34629415b88ae1f6423c8f1b085a10340ad839903d90e461c983908a57056422b449d8b2612b41e6443d9e8606221fbc3d518c50d66211847080b308e402c403b88ba002476386dd1d7e0d641e7803a809b012c026436188860d821e3c43d078d0e161c28017109e0d142a183f7108d033e24e80ce87230e4402a452180960d22282c56111dd140e2b0826c8783170c25a894c85cf0f041c882e6848b136c3f9824489fb1704002448f8712078223ac4590eb10dee2478e5682cb011c0228ba8814f005c0b2408f80a602ec00980a7011d0d9e336899486ab098c23183670f3d0ce63fc84888643164c24442559e420562090c42d0241081602585451e9e1f641908356837730342a58555186606ec181820500220dec5fa8695178908162a185450d862fb20ddc555037630620eec37705f506ee0ee81bb0aa608141818bfe840b09745e641bb8a9630cc0ee855306062ffc102825503750c8622689b709890bee1ea80450bbd0776102854b1866012c121832106aa06a40ee87fb0e6a1ccc3ed818d084610b410d854517ee2fe400b808d02ca11340c18c0083bb152c619820506aa06a40d18321048615142a182530b6207740c68423085a0ce40468bf883bb0c842a58c33040a0d540d485430346094c2d88bf7002e1514399878908ea0984600816517f207743ea82fa88eb152c619820506aa06a42a181a30b622f021aac355084611d21aac2050642090c18a854500960d54202841d06060ce21aac32106aa11d6102824302e61c2c379870d0fb200ac2e985d50a560e8c2204355885a0d52217c04508810d561d88c1e86730ce412e826117ee2fe42378c0086732f245e08bc704be11bc23a4321840a090c2a58c3306ee0ce419084c508460c0c217825306aa090c025854503522fe420e844d0f3e1d9c3b68ef50e721612217c243009615143fd83150e6a06a4763842f17f10d560b987091d8e1ad42bc86250c4e0d5402585450a86187c20e8c30885f10741aac44d0f3d0ce638882058a9630cc2a185450d86154c36d8bef040a0ddc1818be3085e0ce43af87d91d8e115c1d4835486730ddc025854506420ce45f5842305fe10743b6844d177e0974066442f8096151400385cf0eca0c8419c89b917d508162a185450d860ec45f441a18a8616220b2c04b02c9067e52089ac82ef067c0d0820502ed0ec6025848286f7154c2aa8c1a86eb00440f1414187aa0502127c44d049d0596237804c82ab10bc1ba833882a7054c0aa81008143012c3a880a100220dec1d8804504361a942ed81650ead13de267853a89ab164c75544cd880e0eba1e1c04b00150dee0258ecc8607012c10d41bf87860d1203cc5530bd216b4211830280ef05dc4f8407580ea06fc07088df0dbe01e424b407580ea1dc41ac807b00ee19ba03ac6b714a601d475e43718ad20d72100c25f0da5067612f819c83c7164c280413f895e12cc727404b8aaa012a095c62708ba09840f188d480e7090c12f82e4809702c426684f700e604ac0258e0c8257155c0398dd300e61414687407180e2333a04bc25f09a901c634a837a809713dc29084fd0a7201c40258073012e07ec281852d048602bc6bd8043026604fc04182011831012e1e7804b03f6025c038404b8a6614e42a1800900e20dc4226807100e6012c0578d7a8097025c29084fd008a01cc09984af09ee103c16c878b0f1a1b24378807d0202012c0958c188a7301cc687407180e601c4731453380e639b2100c6cd0e4a1ce4517412b83f60804102807d013204ac38280528a4314cc29084f68a6701cc296c5571ba5148626680731a1e01cc28280ff1c19141634a85038aa639ea27ec073193504fe021800d0d5e13f409f44f780e638d2272c25f0352135647187fa899b152c2664241876e0902266c0731ce90a062578280886b12b424943118c8e10d433a41138622044a183c30703cd10563f58414811712f40454313808e0c4a124c59304910d761c4835c865f011c19740c9815e0322194c5b9065113160088338892b1534435433589c20cd21edc56309290c66004831881b30f6c06c449b9ad609746ad4227844e221c10644938cc2103a247cd331b4239ec0018ea088ef097c1308cf4869f10b41a74475979e097460744678cf2178a1a0c48106811056665825f19b50ffe22085c885f31e6c34042ef85f20bbc332439f8a1620ca169c6690a0a)) (q (ReplayFast.packedGroup 6 0x164c22b845f1e421fc41f783f1084611340e383290cda19fc15040c7848610b406341cb872616040e543938b0236221bec01106db08ac6d443478c2a26fa17fc045068d03a6039804d01d2350c6c0859305fe35e40d48d650b960c0612e8cce85ff24446bb40e980e6013418080e91a8e365c6c7859305fe0b1c6c142ff9b1e042c6c98d6908d6090c77a82d081d301cc02685c1024a152402581f706da03a42c982fe81d336a46b98d8d01d2367a17fc011014e114423c846b1d8e1ce476a82ff01421ee42688d6a86db35141c98d48860324446c8425788f21ce42688cd283ef11bc2e08a9d083a005c0fb407380e635ea0c7c451031e11aa102c377002208141cd850e840b0b5c05341658456366a039c07304ae0812018c045008200c40b242578022052c211842d03ce36820e5c3ed19b100ce0e58032840b350c6a08205001e2f4c318825d199108160a58159884610b40f38d4c80e7013403880731a8e363c0928d931ad21a5466940739af601340388d4b00e604240928d991b42361c6b680e986ee0812053c6bb0a0501ce02680a7021101366ae804d01d201cc6d58d4f0b2635c40ac82571b3905666d58593073236542568967084613ea039c0e9009a352c0398159080a171435141598a7e0db40ac84ad0b2607841b9830103520c8423584790d6e1a9c78d81890af217cc1f8430183c20dcc6c2860719a905666b98d8d1b3e097c22c8301035210f43c5815908a10db62ac835c864b164c21a415f86e6078208ec51112cd01ce6a580e9009a01cc08e815f0b2635cc6d48d9f062b1a5466e415f88a23afc18a827309121c7c6b587fb1b35047602680e91a9601cc1be836f009901ce29f83991b2e364c6b4859300e502fe2c580bf023a252a034c3c9078e07cc39280690b5903a60268d4b064a057c6ce812f1b4e06a42aa86a3072a35c412180e917be00342d5415f809a352c192815f025e1a8c1b680e90b3a06a41d280971ace116428b8ccc874b35bc6c48bdd060200341d2459d9ad6366c5ec825f082b090c00680410c850db602f804c81d31554074415f864a352c02684150b3a1a8a02fc01700be0e241b683c302bd16762e18d8f1b2613946b44415825e0132192cd4b009a0c942a788ef1ed6369c6b88243072a0c8c5ef800d082a190a1cac04117be03a61e480e8864b01346a5839511de05844b38323084635b412f832504861eb4390845919a10c966c48bdd08b200340208324872b0fd41ca88ef023e364c5eb8d69001a0104121831b19a50fd62a783628767170c351404d809a35ea0d8c8d5199d013602681b10766353c1fa85911b1507361bb81cc8b2336ac2c9801107da336a299c2990add0fd60088dab0b26022422b842f1db6318a1d9c04d03620ecc1fa451188460fba1facda50b2611e478d830d07e21174668430d8b260c321d9c1ef03610c3622c8434842f164c2c041b1809a06c46a782171b290b1e1bb8011039b07342a842179b56164c6b082171b3a0a766b8825788a23afc3088cda842f36ac6b085931ed616f42448da71ae21c7c2688cda836301341868d631ab20c8438f8d3f1aa606c42de8d5f11aa332a0d8c5490aa610543fd8d5e83330ef4013414d8486164c2358ef50332194410b8479029a095c12d81b1058e0a741fa85f10ca50d564a787a2861b01341aa830c86fb363c6cb81a906421adc4de8cd2861b0df4008830d0b26367c6b981a904be337435883b18c6201042f2430d88a23afc18a84890e3e067c66a830d1ad50df66a885931a82097c3188bd306d301041d94355809a36440968d4b09121c7c38784511d7e115c008854b0a9216f418a8ebd03f61e8c6b6834f04861a145ee434f9d7603ec0cc431584be098c6664247877a0f344e682a4845710b40a5404d809a08ac6c58d4f1ac235fc00882471b3a0d3c18a8d94869f35c42e18377041615246d38205840a090c38682d0848f353c0088247062b052c211842d04ab079c6d3414b829611f41bf83ab102d091e1368d94845701346ae831504aa08ac1238d791aea35940d48197012e35f2123c01106aa1164123837d069e097c10e836919a90d3e6b5834f1add0df622c84890a221c7c1d8424783ce065c21182471ad50d562028d851ace06a404b8d890b76079c183829906a908ae6a18d491a8a11641154255862a352c1be8d7508b2359412f81971afa145412182650e760954172437d8a960044299837d08b235b412f8591043a336421687aa8b23165c6d0437d9b12359c216837c8a6710142dd81e7060e0a641aa81971ad90d562118d6710fe33420cbc4050b76079c18384230532065a18ac0710b2201c41aa820b062a360c6c78d931ad206a41bb82430a650c560088109062a16740d48377040a1c643df89c3132e35ba2cecd9b1ad6097c12186310c8601045ec43159b0a362418a8d668a0736146c48d6704860b421aacd491a8a082c6a68355199101c61368d90809b140c02680710b3a356c69f8d530b3e082c6af459f8256332a2cec1ef0b2335e46a181a91aca025c1058d7c876335ac28a8d9a809b140c02680719a9e35846ce8d7119b61a541058da6809b140c0268d791a8635546bb8d6500e20422026c5030099067e0d485ca809b1644105819f1ab635646af85c30a92332c6a9841511aa1cd43ed801703061134026419f8416) (ReplayFast.packedGroup 6 0x17c09681091b2102fe2af8da30ac2361c2a18d911ada116412f80bf1af6065c2c18da1082a2f6a084c459017e35ec2a18244817f004404482c901d1013600e85631aba352c00e804d0a8e150c002855f1b4604b42a384511d7e02c46bd8d6d048e097c1aa8bda80bf15846c3404d803a01342af8da2809b00742a38543000a352c6bd80110062352c6b68da1048602c476681cb18bd00c622281e6803b013401881b700be0074096855508ae3d3c3c18c5f05d2361a02fc05f0061007600e81350061007600e8d4b0062013405f8d6d005204bc6d08d991b22368c0db824318be361c1ea84751e7209943b3876d0942096c3598739132208d415e8310817f0ecc018401d806204d40268031025e070c00e8d4b017e35b42aa81091b46335c6c8812b1b3102fe0978da0803b007405f888b104e0fec0ccc50907b9056e1e483de82b3116c21a408d8b7e110c046853108da11a425a806f072206fa0a8c373089a0d82090c4590c9d041e4928456806300c46bd4071848616aa018c0311a96004402681b700e2011462f4073800e1dc42518ed506ee0cdc2804071825a1402018c04d020e352c018830903a2004462f81dd1b3100c60268031020e01c46a581b71b0e0044202810b033201cc17e8da90392164c0a840739ae601cc6b740719a9601c46c34107806206c40ac8d7b0022013408381211b56164c25681b718c60fdc02283b482430c346d24107809a00440838d710242087466d4121802204846ce8501008a05f4631412185ae056c2118254820f004422c81d50592078c0db8c5d06ee041c09081de83c705f462b821d1879077e21181e718c1075622c857f0b2e0fb421181e719b105660d88031009a350c6a78159061a35420acc15908b2041c2058d490f1605f4763847518a506c66c381b11af505461da81510c9d06c601882310099066602282e305fa315a038c031009a01c417e8d6c80e301340728da08063013403880311aee351c00881b11b1e06646c1837705f6074462d4199806201340388d771a8e35a400881991a8d06c61848d9703a2316c02283748333007408581c31b26316c121842f0b1100c602681b1009a01c40cc8d4b03aa1704092854903a200c20eac0b103ee361a0d8c7a9043506664888070806300c40cc81a186ee00441e285df07360e5a0ccc011002a0682038cd911b4635ec02680710332352c01b812d1b3200540db801108ae3d3c0f184790e7206c42de81d51b0e0c7c61e41b18022115c7a781e30a92077c2a980ff0361078e6b383770aa216cc1de8c570bfa2f520d0c55301fe06820efc4890e1e11e439c80110a31075646a8586838f094c42c419980e201340cc8d4f1afe367400885c30a92071c6c5837705f603fc63141c780963d9a0ccc04d033235ea0d8cd8903ba31820ccc20b0b86152407f8d4b19ae35b46d08c5f002206620d0cd9b1ad631740b2c243085e06820a6c24302c901c66c880711a9605346bf8d811ed616f46be8d6506421c7c0d8414d83aa01c46a5804d029a36ac2c98f6b0b7a35c46d382430022013422b84890e1e19440d18213085e318a0a6cf6b0b7a05340e34199848609840228642829b164c2b681811b0e115c19087830e1e1c7c6b68af515f23684121814d1d760d3c14c82070e4a317c0cc8bda838f35cc09684790e72071a0eacd91009a352c0ea8d7f002208546d38d710486070c63180450382094c32141d59af6352c008804d03863dac2de8da11ada317c12181cb808a35b40b28cd6838f36a446a8cdc835f1e84228416f885e115a0b2c2610c85029e2aa84fc80e710b41a3404d9aba029c0b2804d00e6352c0d78073035211442358ebf1dea071c3088cd9058a05bc14c81d9127a146a0e3c46b1dea114475f81a9030e07ec3d18bd5001a18d20d7c5931ae60c546d440739a92366c6cf8d6b0486164c172849b19a90136039813500990596039804d0ab206ba09ac5bf0d4503a67668c5e814f03a4039804d014e352c22a81650b2611e439c813507de108c6d082c509a20a6439284ad0b263e6c1db83cd1779059609a8da9025a090c16282990e4a2f840ea804103b21aba09ac11d1ae503a6039804d014e03a42968d971ad2164c22a82571b2503a62a784fd1a8d029e2a78f7080e701cc07481c7026a029c6a18d791aca35f434a8cce814f072c00881df02ca078c2c9846b0912029c76a8a5303da0e744d341e3835235cc6d48d8d085a090c10281f883bf004410b836c826b01cc0e381351a8636046bc8d650b26114475f8611199d04d602685b901d201cc0e3813503c6164c256846b08f23bd478d82a103520b4406283f1089a0afc0d4859308ae1e0c15d84511d7e16e42e380c30b96083c12981df0c461ca433f874104060882150c593095a115c3c182bb08f200442e3814b1ad62f6421180a10a661c9210bc5930022022422884571d7e085c21782a10c223b6c62b42a19db630f210bc42f1db631720f1cd731b3e06a466e801104ba1ac41d885ca826b10146a881350aa635042c984fb08f2115c21187830ade0aec14c872517a5072e2028d51026a085c6a641c780e603a402681cb1a8636042c98d65038e35f4121830105c9071e0e38d80839701cc074804d1a960a841be81e3095a164c00881ca83c712b42c980110112078c02285811db63182150cda5038f)))) (q (q (q (ReplayFast.packedGroup 6 0x307a171c0111cd90b8672582c78092060416382e1095e0b7c1714067801607cc1e4811f0046019a171c00d01af2f2c0f983c901ad0b8600883d5095e246c68742df87aa246a16cc4af001a259c211840d05ae0c8c61342d78f261c7c3c58ebf138605b44c942d1801a00440438c12858f0124241800d184639042788d1a8583120c73142bf879208ca0fcc017071a158416f413b8aca04ea0eac3b7111d04ee00b80ac809304ec0248cb081af07e4033404983aa012409d8187008e0bec1b98e4b01de035c2658ea0857b0cfc22b41d58276011c24b873901de3a8c725825f0ff63a842dd8e4b04be27543fd8299060e3a82038ccb9191a01c465f413b8276011c238842303ce32342658cbe82770124021851f0a261c343c2813b07aa0bec25781d506e60ebc1db847d08460cb4120c1e7068a38d410bce75098e39ea09dc0490086144c3c2877105920f5423a82fb095e07542298373075e0edc23e83eb08460cb42698241042e03bc06b813b099638d2120c54f0685085e2a583431cf9075625785748093012406284831945054e3488cae818b01240628153030f06c474e41538302152c14180471c7a0ae426587651d0a039c0f383b70792108c0158e5e818f08cc120884e8093012406280c7008e1a440238c8b099611c408b8cba818f06042a5827705da12bc06383231929031e64387250532031c65480e703ce0edc21188168277125c377832f095e38dc5ae82d908e211fc7cc4049818a075406280490086125c78d86ef08821cec257832f0e4a06c414c8103020a0ff409d818708e21d6c26b847f042e132c4ea8e7717220be41dc8152842f085c2098e52809301240c0854b05070bb413bc54b03e61c943d188870cba08342da85a683ab0f241ac8fcc8093010c24b86ef08821cec02484af0e4a0a641fe8103020a04ec72082d9046a2754238847f047e135c232879d0e020182062c1d5018a3a0c354804702c2110438c82831d3a09dc75142838c6e39220eac0c503aa15541508c2283ab03140ea82bd0d5216141418cbf197232342728cc0857b07546534241884609020eac0c503aa1554150c4710846213a141c471084618ba13bc1a9138508be2b2835c83ab011c2cc873b026e061c7488e4109a2090c2d581a91a3104de238842312cd03ee2dd8306818b031473680c51832031464d80c5008e166438c873b026e12bc0c381d5045e03ec26882431a1a06a42d540fb892e1bbc7198cfb01860bac2b581fb01f508be73b8e370c2234420eac4971e3606263ad844d038901c60d48070826f166439d8e2f08e2108c0f38e6509a23422062c0c503aa30b40238189076e04dc238822d884610b40f38bb8826f04dc24b8f1b082630da02cc059094507561de818903aa3224023844106fe1cec21181e71966134462341d5877a06242cc81d50e76108c0f38ea11c9613446924189808e054c257898f06fe108c0f38cbe82a712bc4c780ef03aa108c0f3837a826f03bc10081e70aa6062433c8447026e16940a984c083b7145417c41898402082c0ca8a4b0cf204dc2b2833105e618a40a9c529045903160238441092e001c38686ef0f0a0a840a980c5183e328c5b383bd06fe0e5c1d78423090e0f941eb81e71d0a10c434687150312090c71e418985a20e02062c047092e3c6c0628413184a061e1ac81e6818b011c24b86ef02a6001c3c28f1b08821c6438683bd05060e5c1d7842508520f9429584f5057a16ac0628187057e076c117818915560b8413b82c0845f054c18b82e104ee01ec29b8105045e2ce215ec4f507ca06a41a085eb16da1a3a150c04708821cec2578c1f077a0dfc71e81171d0a134468b429d84ba13ca139c00f071d09964f08c3084b716fc51f4257828609561c187150e050916172816d0b9508c65e2822784ba116c456422184be0f9a05dc96100a602ec42b42179c6606c464242158e3e06240b68eb8819f108c20380ce8427097c321420f8dce1fcc4c4420588c606fa02cc0590a81080e13888251c99080647785470a8600440f38679084607541db8137066207642bd885d0a8107e611381d283ef1a5462241e389da05d20efc55f1d2503ce01c8482811f023c05d80f283bb110410041d580860dfa0e5ce611c5e399434a8d08839332cc34a8c46837f098c27941b180861a420cbc1971b4504be6d185651b0d03a600e80e9009a04d46a581b11ada02246bd8d5d0ace368c42f812b025d06c60448d6d1af6217c34a812e826b02446c8412f8b0a368208ec4511d7e184442f40e981d2086c6ae41099aba15a46c340e9809a352c6b680e9008a047413986310e3204245ed411d84ba335a084c00d088102fe2a38f1b0ea9024600e80910ace357408e801d012204b42b2804d0a8e150c6a584511d7e042416380be8213359c3088cd08123007408e804d026a0424097812d01620242097c4050ad204ba048c0910436355a09ac11d009a352c096829d0352114475f89c31ad9047600e8d4b009a047409a8108832f159c6ae4135816204d46c3809100e7004403983a9074627b209ac5691ab904be00b87af001504760268d4b006235b46d0869519ad04262a38543017d01360268d98817f00146bd409186ee115c7a785b301d1017e1c28090809b00742b18d5d003a157c0268d4b017e017c0848dab1b2a164408e8d7e8213) (ReplayFast.packedGroup 6 0x22c5d6408d800a03a403f808d017a003435c848303f6301c5e183d5012e302c0d480f7089a116c4d98c08812f153c4b3836308460c9c725408b85661ae4273808b141d02360068011017a3012045c4bb029d01fe00280e9191a0c1c03f81811c9612f415986b9024e17ba03fc04507aa014468140758cf216ec15986b905a61994027862880e3292c1cf8194809f16ec33c82ee8073022c4d9403588b601d2002c005016200e4002804f00e200d46588cb9189602343084035812e01c4023800907aa031474e875304ba04cc30887191e9e064437085b300fe293c1b9809901c600d2062c00d0022060425782df01ae343a04bc047012e1a4465c4097830e0bec1b983d5008e11043868a530f0a02242578471075e108c1db824080e301c4646408d8e323c843e140719c9612bc16f8d02809f00e40468011009e01c46518caf1912325c24781c880e3013c046800d0022001401c804b095e323403880c5012e184438c8f21081a108c4278c9a812f001401c8011001a323402580710352025a062cc950b0a07da038cca519320afc5da404f811a003400880050072013c06280711d3a1a5407080fd9cda123c75040e180220bcc73140718e9a156c0558070818b004402384af018a06a404b825d0266184434a87190e2e1b8437a8f210e72293c080840d1d7208ec1264097895e346c0558d3505ae025c20681171a6503162578d2d0266024c037ce8901563aa2027ce4b000a01bc0d48d030266013c7208e590157012c465408d800a00e402380c502a6011c02580890d2232941508c9880df00e4728404f8c5a26f201cc0050162001401c804f011a0044006806f192e0c8c5d9406f991a019c037825d0f861e2c3c98ebf042902360278cb10e96011c257812100df012c4f08c4e809f0f54027806f0ea60be4043c04b13c23a8a038c0870c9901be02783d5009618f4099831513c23932027c3d5095e0b7c79c80498096278469a4039800a00e4024804f001a01bc18c8c85175e13c4621406f994632541718c86809f00e40278319192e321425781c5089a103c282879310023272027cca3026e3252024c0050072012c024804f063201bc7368319009612bc0068181038a113420782ed13c20b5c13b8c1c80df00340c082831809013e024800d009e398c174804b13c20b62027ce2f0646301a024c047000e1e4c0248319009e0714226829d0e56342a027c1891c61012621780491cc604dc39d8719009627840ce8e86809338bc09b8e3c807302240248ca300723222024c089009200e4044804b0ac23dc47268011038a11340df863c809300440238e3d099608047424005809e01242e18005002201bc01880b91932310c64e8695190901be0028011009e01242e1838b19350016002804f009201bc023803100e101be2e1838b008e326c26486dd000e1d9422087e10e32312c018863b197e0554136855f198226f41318463044a069c2fd80e11f8e204409e405f88c615c2002c0ab0022013c024800500be0b82002c06f001a00442e18ca5192a2ec42218005011a10742ac8cab089a32a42b88c4480df00442e180fd00de0b8207ec38b192902ae024804f0906321c0238c4508821cec26880311951028633189bc813b3a243088d1a80df170c04e404f808601242e1804f078201bc00880ab01420f5407e84430a62107424f84b7089a0eb41c8830e81fb0f54687813304ba237c226827f1cea1a5473d40a18092013c03780ab0022170c05080b90b8603f4099848304ba072c730827f0c2211340de40fd9a12344c00b833c8143170c05c80a0815700442e1838b015603f400884dd1cf903f61ea82f91a1d036e35b871f033902ae00884830b860e2c73140a189060b42037c04f00860124220870d00de028416482fb089a0dcc13f8361042e170c164844d0842127c02183d502c60c5c0fe8d2c81430124027806f0906010c2648ebf0142184474440a183623462037c043092e1b7c15c87850b8615b41c580ab03760f5416482fb089a120420e84210876127c03783af07c202841de83830ef6175c687813304ba036c07e86b08143010c2b681fd1a6a278426580a083fb0bec1ea804309921b2424b86df0266097429180db063601fc0fe826e837702ac24181df04d902ae2e1838b0ada010c24b873904be1fec05082ed01560b24102844d04fe34ca055c0431cc60804748404f808601242e18307069a0f540278011001a02ac0dd844d0eb21dac7b08321088614c4046849f12820edc1d6432189ee33ea0ddc5c3083a110c71a40ab980a06ec002404f80920c1c05583d50b860b240d8844d1a02108424f804e81570f541e080430b86294c16483210f0a113420e84210876127c25b8055075e02ac1db895686430f542e18a5305921e142268421093e0ebc1db835f1c6a0ef46064317877a0eb41d7844d0efa107476a865a82c70f540b1431588c6098c46f431185ce10e403743099c8a38fc2268e430ae233f202fc44300bd0c1e2418e40858f278465a406788b20b5c3ad4049858e0124006830100ce2eda180c011193507de0fb8ca885c7058412d82d884f71364277845109f60f8c1e98ec709a609ec1ab844f1f310b862418c94858f0b841638049001a0b8c18085851a4a3a8434a8e9c86030c8c61642f9826619da179c5851d090ba60b0835f0792)) (q (ReplayFast.packedGroup 6 0x4c033806f015e03a400280ab19d612bc002825d0106040422e8403035a1d6c14d878b0f261b743ed871f01be060c2fc801b1325020e0028df480df019c009800519d602bc074800501063772033c0051bcd006e24881b88027371c002c087003601bc0338013000a3b34058800d1d9a30ac39e825d011e3a7c26887351d7e0d52047c0110b0a39aa043c0050fc6001476680b100b3006c0378067000a3b34006801100b2129c043874c80b3003400886951cda30b402582ad011e03b430b828f052a3a842dd810e807302bc01c401b80b202c400d40598026019c02c8e9c80df02fc033c0f7022601bc033801a8107097451d87c280df006c04180f70226097400d80890026001425780f900de1a5430880590daa1c5c0068f210e72103411b84230532038c0558e7d010e30e2037c4af00de03e622e80f905ae103a089c01b0112004c0028e5100b2003471a80871819043e22485e6820311744de87130eb503de00d8013000a34b402c800d0112343c0438bca81c7012c7498e910b7e0e82070c04b0115035e257808b89f6202426c408783e6056a02cc691021e011c074404988b2124a01ac3b71479004e002801b006a003402480af0162004c61640498116006c02c804900cf1b5479087c30105012602c808b006a006c04180670091016604580350036001404182e301de016201ac01b010600d400d808b008e13242208ebf0e7606740588086806b006c04580350106011c3c784af0242012201ac01b010604dc045801b010602240238034818b1e440ff408b811602fe00d80b11c95022e00d80051a0602fc041804b13c2022a05fc01b012e026e18c8e40812f022471a408b9cb200ee01d8122810702bc0744081843a0fb203fc00d00222f1202cc00d0022004c60c40338486078a00dcecd0009004e00982ad0146023c0768032800b001407480af0035013e22d82c8807b00440068c14806b012c4f0844109961c6439d819d1cce14147404025835209742e5401b800a03a40458025003600345db4025804a0014074807f003600d4027803d011600341ea828718561ae40fd8bc904ba1a54446815f185d013e03f801b000a03a401e808b07aa1ae40fd8227001a2f2a01ec01b000a03a4045800d0016005c6114025804a006c0068011000a02040744025800a03a4045807f004a006c0068011000a013c0744035803601fc00280e9006a016401e800d0002022c2a78039012e099201ec0bd0a9e00341ea803d0d7227840fd8227179d00f64ee8f4f0079016600d800501d201640068011010302f401c8c1480b301fc01a801b001a004400280e9017a013e35c83d503f608c201ac035004a006c006800501d2058404583f5183d00d6012801b001a0014074803502c2022c2a789e1184d00d603f801b001a001407482d712ce058421189cf01162f1a012c01b001a004400280e902fe02f4609401b800a03a401a801b021e32e200dc01b006a009403f800501d2013c2a7805900720b1a02cc63b00b2010401c80bd1765013e002804f0a9e2784660404f8a9e18ec02c804f08b2097c785845108f206bc14c80bf0a75013e1d583a91e71006e0278035000a03a400d8081021e00d401286a9197902060878ca4803701fc0278035000a03a42f6825f05661ae42f781fb03b21e9c00d848d1975006e0d4801b0309013e0128035000a03a402781610072328a027c07f004a00d42a7800501d2013c0408561010609742f78f711ede07643d38cc4810715842a78f71189d020612d8caa809f18ec02c80410ae6097c75e8f070e321c5c14c8f210e7214544c98239009e026c5d8405984be110410987190e7608fc4e18ebd13aa069416d82a903fe1c6c3a4403580b200140748083006a0b2422689b3021e3a7201ac059004a0cac03f800501d200d402283d505f610bc16484810e32114c26486c90d72043c0fd8080812f15cc1ea825f0a9e3af444681930e320dcc09887830566046c24f8775075d020e00280e900fe009402c80830a9e025c022842f05921c6422689b313c21ae40fd82031a51020e2b6832b006a01141ea82fb085e0b242648719089e114c364857301033af4041808104b2050c1f98254812f10bc01ec7190079016602c804500fe0014074810f09061ae40fd82711a310166012807f000a03a42178719007a0584022854f0996278474b81df1edd00f612f857c804b00f464d807f000a03a401280bd0d7200e40fd8bb3008209c46234025800a03a40a5842300b204a415184e305221ae42f781130049016603f800501d2025c0a586b90bde03140fd84a514a609c43b88765066e0cb40ec8059174d0316020822c812f02f42418096813714145dc4097976201041de85ef03b2016201ec03d000a02f4074404f854625dc273403d80fe0014074803d021e00e40278c171856120c0468c20809f1ae40fd804f085e1c645128bc4809f01142f781d90d7207ec01c804f04e22f24046c3d5008a052c00382fb05921e1419684cc809f011421784cb0a821c6439d8239033a120c612808d184d00f603f800501d21ae42f7810f03b2088c01e84cb03f6166438c84c90d92060404b8483009e0f5416482fb1d7a09c404080830902096404d84f904ad013e732804f0419025e01e83bd00b1023633c809e806b097401a407f800a03a403f800d011a) (ReplayFast.packedGroup 6 0x1766e3801b005a00e46a580471d9a31b415c877100ba374c05680bf0c8237d40ee8db6815b0c7c6f6405d9d9a31b400d802d0072352c6e382b90ee2170c3ac844d126e0c4420e402d803602c40568dc7043636dc02e802d1ba501767668c6d07aa006c10d8db71b8e03dc02e82211be902b600d80b11d9a31b410d8db707aa011407b8dc7003602b40ee8df480bb1704221841d089a106201dc151083d006e01d8dc7019a36dc00d802d801e2fb40f9816719d5006e0168de70076006c0a5402d9bce00ec6fb802d00020172016c02d1bea379c6e38df7095a03346db803b01ee16046f98553039a37b42af863319d6116c12e853d07e100b66e3803b019a36dc12f802d001e05e2016c0c31bce11643958d4b0d72036c0ee81fb0f260e9c01640cd807606cc6f340c39bce0c346fb4077855a03440eb82b100ed030636b8052816f086439a878b092a3ae201dc0b70096379c6e38ceb08b600ec63683d5021a37dc0608df51426278406640c185f21b2a01dcceb1bce02dc02580c11b6e00ec6fa80c301ee05646fb403b80761b2a060cde719d6116c05b804b1ba6030450980f7086a37da060cceb1b8e37d413081b5018208da066cded002636da061c013018502de6f38dc719d6116c7668c6d07aa04346fb83f9019a37d45098db704ba02dc3ac40cd87aa116c1308475016f02dc19340c784c219ca061c9e11bd9006e211842d003502de3b684230199021e043847b0a1a0452056c5c1076a03d420f40ab88863f32050c793041d01ee43085a88007005c001817f1ad9016602280411759005e065807b00b2058400180170142275c0748d4b025a366408e8ecc81430d340bf80e91a9600740968c5f025e0114090850080f7032c1a6800302fe01c6084801c80bb12b40824059806e03cc0bf8d7b0007017402c80030aaa045c06384c3000a019e0658dc680bb016400184af0712011c077801700ba1554117835d0692031c119854708460edc206878d0f261e0438f83af079e0dac32282e701ba142c06584af00ce040407b80f911a1019e002866b12a237d202ec371095e05841c4804701de005c2aa822f0692031c119842300de0edc2068e251c561e343c083af079e0dac322807119ea1b047144059806e392c01b805900060e2405b855d045e037a02cc003006e0dc4033800306e20cac01b80591bce3a9415382c501f9016601b805c800701640f780370006392a02cce350007032c01b80f300f6000c0e1805903f2053c70680051ba501660e184af01de005c01b8059015a159405084af008e005c1a684fb08be115c27784d909a61bc479083cf07c60cbc207844d08fe13d41b58373018602ac6ea828519c5030e23c873916aa374473c85151f3102ae23f84511d7e11ac35384790e7206a430885770d32076c7cc40a19c1e0a146784059829e38346e980591ce901ee05580fa80cf039402ec0671c39000e00181ef00f638d2001c07b000600dc718805d0aca278c72785930912163c0d58c0880bb00dc2ab805d1c06011c72681ab0d2e30240d1800f014233fa03dc0ab002e000c03d80c3021e048c2b289e3024a164c0a2825d1a290496001807b018604ec08741238aca278c2578c771c22164c15383510dee0bac678410f9c1a14e473e40e58b263a9206fce1d01be0512061c0ab0185037e4618e1c818701ec00180371c1600dc64b85391ce215944f181251ce501ee06f8003806e000c03d80c3027e03940878dc7002e396c2c981f90b260044023812318ea322c27d80ad035209242c085430a8e0cb411e8c8e8247197c703410f806e370c7018e4f191200442c9865e81cb000c061810f0ad2005c0728e5a821f00dc72541058b260ccc12440c380f602ae01b80f280f700dc00182dd015638d403d8dd718ce36bc0878ce280f704e403d814f027501ee03d8c77193e048c650407b8272011c0a781f91cfe0a9c0a6810502ba122473a807b0d6e030c706414d8de2117a09cc0371ce6325c7188e0b024b342c087c04704ba043a055c00301f615a405540e58b2602b2055c017029e02b2001c0e5027202ac6e3800319d5039607280051c0e02ac09c80e50006001467a40e58272039405580110aca0494238842d0416395a092c56505fa15940778037024a0dea055c0e5069a02ac1604139806e379c0728005027200dc72580fb006e00442b280170416284c65881651d4104e601b8e1c81cb00dc07281c50272005c2b0838d06b614d40cc40e581ca00dc0238153029a392c72b8dc70826004430a414d82a600dc077814d095e000c1bd8d3519d634b421682430d9d053602380ef006e379c1bd8d251d4600440a641539ba638d407d8e7b1a1e39f40958e7481f700dc73640e5806e03940028dd3000a371c0028ceb0006379a072c0fb01ca381a07dc0ef006e03ec07281e70532387467a8e2b084621fa0a7c5931cfd050e0068386827b0fe41b141378c0a1222091c5930245049e20b8cf082470a9c785412184be091208dc6311875045e1b88e06821f04cc153810e8227003460e410f896619f2062c21105b60adc13e80c48203164c75a40f78b2637da076c9391881038e2c98cc281bf0c0c02e40698a8a01a206cc0af09c502fe2af8910811f02bc507408788220362002c1690009020e121846b063a0b12037c5931c59006e0f38df28027))) (q (q (ReplayFast.packedGroup 6 0x47c1e4812900460192014c2ab127d00762aa83c90e4a07cc1a5806b0b5a13a416784ea8037003c01b8ddc802b164c0ac40078036003c003801d1919001e00e8007060200547af801d003600544eb8cb1005200d200ec01d000e004471a80db003a0374003403b857a151402580d0803b0d94003801b003a00ec0088e6d07aa00040ae80111cfd00ee00e80070036005401d80e507860af201dc0db001a00041ea815d18750076003803b00ba01c4003803b00ba0044736801b000e00441ea87a30e4a02f40fd8299003a0a042578f391a2501c62b3807680bb00340088c18807700a400a803b0016012c021c2e700f500ee00a89d70036001c00685551426007461c8c2d0aaa028437180c71795001e1b28473000e006c01d8c570182322201dc007003600ec06b801c807700ec003801b003a32c402185bb00e207041ed854d05ea19e4145805c80e3010c0f3842319720ddc262851d0ec1010e00a80430ac607042a58253197e090c216859b0175010e65f8cb9085a090c0c68789082500ee01d8c9b000f0d94003801b0086118436b8071008a17740494043800e006c01d801d00860d344fb8e3500f20f6c0fd85231a0501e62ef83771ca101c62b38070800f0d94041801b000e158c04881a1011a3a72003c045002a1104003870d0e7616243b285190472022c03c80070ee20f540468ea302223492045c08d1d4101e62dc86d700e207c403c40838076006c059801b0076020c02284410aa60054045858904721b5c03881f10cf616b404f88e880e3099c0384083810602ce2b3808b0123010c06f408b800e1dc473684751cf9020e00a804508821c3439d85191cf501c600a8176807701c46468473010601c400d8091069a27dc021803b0bbd020e00d807107aa00742aa82bd0986284c725885b1cb101c603880b3011601c4048808306f2035e07183388107035c0418cbe81af15541b180e28117006c03882c902a20bea038c0711962006c038802908e600d62aa801d095e011c0458ab31972164c0718a1319821164207878b0f1a3b1c3ed8781006a0f4c1e880d70486189c367842b084e17da01ac353006a0eba038c01b08e601c41ea801d02de03942aa8a131d460be46924071808a01c406fc4730039036e01482e70aaa01ee1e4807a81af161465f407b83e601ea050c771014103461ea8045020e03d427740cd84fe093c07540938126392a060c74b1881024e23a8e58803b0604074801d0122065c6c88c5f02823692038c3d50a261e1423884af08460ebc1e582fa803701c40498003003501c60018e410006329c1b28070816702cc10d40798cf601e2038c0c100063a0c00a8593008a12b403880111cc603840054071802a06044eb8071054e126468d40c18126000c74a40bb8fae0d9c16a40ad8022003460940938126000c72040938436012c056809318d2284c6f080b10dda33943098dd8812731b40258a13006e034400489d71a9633ac2578133012637d2056c21b015a02c400b80f31d0502b610d804b06c6005c056804b142600a47418e931d1204ac68d40ad8b0a3a4202ec9610181016e01c80e8807f00dc68d403d8022003460240338022044a016c019016210ca00dc02d1bb900660e1801902fa081c0e886b900ba033421987a30036035c01e80ad1c9a35a47248e3d1c62302401f863d08c609ca00dc2070f46017406681d303b2016c14c801b1c963a84019800d185902b610381d303b2016c14c80331d41017600c8207036e151c0e981d900b60ac414c81d101fe1e8c05d80ad00ba10cc04480df1c72375460e800d0066036c74040df80ba081c3d181d303b2016c14c81d1003603bc6ee8e4501be3a5a077c00f1872003472c80331d61017602e80ef086603ce0448e6281df0064103805d0f46074c0ec805b053216146ee8e911c82037e019800d18450176103801900b60ac405d82990d721164219808901d2017471a897b04a612bc30e40d7840e016c15880bb015a06dc2a380ff01b5017600c82070d7210cc00787a301ae017406ec00d1819035e00c820700b60ac405d829912f6094c06b40db8496119a06bc1b5046d030e2ff85fa816b012c27f84af03a900be22d845709b63d3c06f401b8b0a00660e1801b1c96006c07280cd005e10cc06b8ea5054e02d475282a701ca006424480110e3e39c44d684a68033081c00c805b03a60a640ec80c2805f006c0178e4a816b159c0e3818a805f02d406b82a701de006c07280cd040e006402d82cd058a0ad414b82f1102a00bc0f08ea081af006c06d8d90816b3a9400dc1c30035028e02380d68037006c2198089014602d40a784ad1a120a140e88e66816b10cc044814f02b2343a051c01b0866022473f401b8866012c00d80a31c8e130c25687cf008e022a051c01b08663a5425680dd054e346c20181d11d25006e0798433003612c42c9804701c1006e07980ef0036081c2198d370e96003461d80a31dca0cec40a80b502920f62079c4331156164c0ac885e8037006c6ee40df8846192c29040dd830202bc03840db815e10ca068c0171b85033600d8dd8818711ac42c8ef504a616540b840ad852a0a340cd405d9c82340c3a58d6c801f006c0588dc7003600b401c8d4b008e01740568dd3001e3b345f68c6d04360f546db8ceb04ba04cc2678192815b006c195813d0059) (ReplayFast.packedGroup 6 0x26016806a800f032c0378075001e0024003825d1d7a07ec3a2802b0011003e75f808c8013003c04b800f000e00bc04d80090026003c0448e05003a38ca004c00f0112004c00484050032034c719804b0146182a009c01f0026003c20280cb003200d200fc013001e1014014801e806b003c02580a31105004e003800f006a116c20280cb0026022401d83251c7500ee003800f005e00d6007808900060074717400f8162003a015c0dd000d003e725800f010a001a007c02b0052032c007402b802e392a014c0cb0031009e15c80a48043012402d8440800f032c00380270042000c6844021800e340c0448020800f009c0038029008e10da014c007008e00ea003c029000e022400883ba800f009c01480af000e049c6818ac9158e338c2538ccf000a12bc68a82a7018a039a014c007004e00a406d8cf08053022400380db0915009e00e806f0085008e12f80c6804307a42ad401f9c0602246ff40158196001c00e8025002a032c003801d1c0d002e01a80bd01f2032406c8021025202bc766800b0052007c157802301ee112c12580528047149426f8118804304a40578fa701f610fc21d802101060194011814701a9008e09480af1f4e03ec21f843b0042020c0328063011e045419a81cf012900860f980ff00ba11cc07d8445087610fc22184231f4e00dc09480af04121e1c07a80fd0042026401183b70192015425c826b09ce045404382cb0262108412885470a8a0a4c3d1858d03f600ac04f80b901ae06a43c08e61004e3262015cc7f008a01f436386c91daa1dfc01580271c1103fe09481eb004205ea07ec20908021e1a07dc0d901f307cc07a40f78a5e149c25f8118803f04a4273808f0a0e12fc26f84e101b2007c03240f5815e082400f800a80db01b41b440f380da063a038c06d00e1016e036805a81df01b41c3407780da01da076c06d0441028e03680a2819b01b406640eb80da041a068c06d01a1030e03680c2805f01b401740e980da067a073c06d04f5039603683fe81c701b4123402780da009a070c06d0575037e03682f681bb01b413a40db80da129206bc06d0549031e03682e4818b01b416240c180da13ea05dc06d08f102e6036845e816b01b432b40b380da1022055c06d1e1502a603688ba814f090c008806d026d02960368488801f00c4007405380a602a40f28208801f003c6d840a180da172a04fc06d0a3502760368228812701b419c409180da1baa046c06d08a1022e036846a809301b422b4039810a00e40208ba6807301b40448483005a000423c873908a21b7401c8c51188a12b4115804900b632fc6278455189100e612e8eb9046e08e401c408580da0fa2040c06d07d901ce036850080df032c003406d8196001c039806f00da130a03ac0311b6d01ce065805d000a00c2038c4511d7e216417280c51d7901b601680170b263a54036810104be01d4039807080eb164c020811a80e7032c2c98df7002201b40ee810080db032c2c98df700da039405f84d5003a01cc73f406d8b2601b4038c01d1cfd01b606585931bee004410e8d3680d7007465040698196373c0028e688087032c0188cde80730a6403c4031806200e40e880708073381c00ac003002a385401c8e0d00d638740348555001a010c5fe406b806216fc01c80b91c1900e600880391c3a01a60408cf48073004401880bf007238946ae8377008e0e5c26583b7077a38a40738bfc802b00c470a8e2d19ea01a470680a7002a3872034c06f0062004403480bf07da3872034c0111c4a0f1402dc1ed073a1542018c169000e381c00b8169000e01a40378e151c5633d423b84630062387410e8011001a38340358bfc806305a401885c300b6087c05c80471c1a00443214069802e05a40038e2b02d2001c0348e1508ae3d3c244871f19ea2354036815f1c5101a60b4800708ae01a470e8e0d016200442178ecd18fd01a60b480071c2a38342bf830d0dd610b4716806900ea38a2041c085014a09a408a407b800638ba010cfa70042018a03cc08f019204c4338407787aa09e202fc04500822eea02cc3d51cc501461de849c807702242ec401d803a00b600280258196017200ec0cb00ba00740588ecd003a110c05583b7017200b401b805100f20dbc058805f004a016422884d91d7e127c041841b00760c22012c03700f6050c012405f803a0dbc01b859300ee00741b781010b261354468805f1d65020e64880ed191501ee2288ebf0076088465e8611189d01e6053801c80a30e6400ec0cb003900966038c21184a1a545e3401d80ba007402880e50892259c7258d25004a3a72028c62b076e07841b98449091e259c03c84ad0b26114422b83131d7e3c841f8807b013a181c028885f1d9901ee681845b1c8101e672d8d371d2a3aac22d825d03e9007600e80e51c96349414484a8803b0174001801d0b2611e422f8f1b0f0201ec76680b500f2217a03dc07900a10076001801d1d9a02bc0348eb31cb634dc74a84d11e1e1f0a00ec0031a6e007474a8cc3015e0b7c257806880f31ce478d83f108b63a442688e4080a3312c17f8d1a803b3b346618d37008a120c74a83d500a2003400e8c3a80ef391c7478e990d2a3482021c323008501a60748da4805b16f40344007805a001a038c169000d006600c800680d715542c1405d801e000c6ee403593ae)) (q (ReplayFast.packedGroup 5 0x38c402084ad090a33ea013c01f01da008e00f801d000635fc00f801d001600cc00180ef1839005e0018e6c8027000c0788d14802335ec001c017000e392c00f8003001a019c0088005001e004a00bc0cb002e0172010c30b003d005e00b801f010a001c692401b8006003200bc01f00920044065842f002e003404880e5004201343f180388027004c0408c4080270bfc0278d06801b007c00e8013001a002c6c3400d801a02740124013801a01b46038013000e007c0428d168027004c00d80b90f02012400884ad085e03840078bb08027007c00d80050025006e00f80cb003600b46f1401b819601445f4401380da30a2006c0cb1b9e00346ba800b015a03bc609400d800e011c72f801f00d212b45a98b510196373c05c804906260fbc0ae86f11e42134c1f1875b08fe13d47cc868b1eb61be4009829f012600340078061192a0b0c01a4013814a1c3c05c87f10de2040c05a8a5b077e015c0598174800f00bc01880cd0046005400d8031005e0f5400380130196101468880df004e00a45e6401b800e004c00d80111a2100be0078c8d001e007c009802f01da313a017c00f000e32fc1b78013003600dc0178c42806f003c0038cbf08aa004c6244007800e008e0098d02800f00c401b80230b82001c00f801d0026003c62140238036090c0118037003e00740098d128047008c00f4037814e006a01ac01d1a1100c601f8013803e02ec39c808d1d7e004c01a801b006e00c40748ebd03f602fc0eb87311c7d00c600f803101163bd40098035003600dc12e803b02e206a4021403b803e00ec00d81d902d60c1404f403b803e00c40458ef5002600d400d803702e606a401d825d008702fc71f403b8062022c77a801b02ea076400f84ab0119004e01d80350b8200c400d80cb080a029400387f9026a010c009800b0fc62eb2021c405003e032c01880a50ff204d401a85c1000e00ec00e87e3190900ee042801e806b00d401d8045001e323201dc03b006a011400f825d0086118c04680a101861b74349815700e1010e00f825d080a032c01a8047026a023406380dd0dba08e414c80790fc6017a01dc405019600d40238135008200dc01d80430016309a021c01f04ba10140658047026a01040228037011a031c05586dd04720a6403c87e3176100ee01a8045006e003c643403580e600c600d8011003e032c01b8405001e005402480310f06321401a80ad00d2002c09a80590f8900d6075800708c6170471c403184ba031c0b680a08037032c00d402f802200ae079801e8053002c09a401f8062009200cc2390031001e00380d08033001c0674013800e038a007c0071d99) (ReplayFast.packedGroup 3 0x32c02e800b0126007c00e801b003e0014003800b000600040078013001100060008007001a002c25882a7014a012406086f70e3e3c8411a8019081d00360138007803e007400380168017001c00f80150006002c71880851a15002e00a80110016009c00f8015004a000c12e80a91cf5002e013801f004600a4006800b0abe18cc2a6802104ba116c05b4021802a00460018d0e801700a40068015002200940018015004e00840058d0d00fe00aa014c10b0045009e001801500f6005400f8025000a000c71d84ad00ee003c642402381960174001801f003a008c0138d65000e007c00e800b007a000c60280051c76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29638 : (runProg 6 (evenMask 217) (s29638,get4 s29638 0) p29638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h55 h57 h68 h69 h74 h75 h85 h89 h97 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s29638 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1175 85),Z5738,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2071 112),Z6969,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3029,(R Z7579 u89 89),Z3029,Z3029⟩⟩,⟨⟨(R Z323 u3 3),Z5030,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1426 32),Z6048,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2247 48),Z7104,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3224,Z7766,Z3224,Z3224⟩⟩,⟨⟨(R Z640 u9 9),Z5242,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1632 32),Z6344,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2428 112),(R (R Z7347 u75 75) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3458⟩,⟨⟨Z936,Z5505,Z936,Z936⟩,⟨(R Z1843 u4 4),Z6641,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2672,Z7452,Z2672,Z2672⟩,Z3665⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4577,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1221 32),Z5781,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2135 u97 97),Z7003,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3050,Z7616,Z3050,Z3050⟩⟩,⟨⟨(R Z379 u4 4),Z5066,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1478,Z6114,Z1478,Z1478⟩,⟨(R u37 Z2300 37),Z7136,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7827 u55 55) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z680,Z5286,Z680,Z680⟩,⟨(R u96 Z1654 96),Z6414,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2469 48),(R Z7369 u75 75),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3512⟩,⟨⟨(R Z988 u81 81),Z5586,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u37 Z1880 37),Z6704,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u118 Z2779 118),(R (R Z7483 u55 55) u119 119),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4779,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1314,Z5834,Z1314,Z1314⟩,⟨Z2170,(R (R Z7057 u75 75) u89 89),Z2170,Z2170⟩,⟨Z3109,(R (R (R Z7701 u55 55) u89 89) u119 119),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z497 74),Z5132,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1531 32),(R Z6242 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2343 u101 101),(R (R Z7168 u55 55) u119 119),(R Z2343 u101 101),(R Z2343 u101 101)⟩,Z3339⟩,⟨⟨Z742,Z5334,Z742,Z742⟩,⟨Z1752,(R (R (R Z6518 u55 55) u89 89) u119 119),Z1752,Z1752⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z7400 u89 89),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3566⟩,⟨⟨Z1024,Z5666,Z1024,Z1024⟩,⟨(R u118 Z1962 118),(R Z6919 u75 75),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u113 Z2933 113),(R Z7513 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3823⟩⟩,⟨⟨⟨Z293,Z4909,Z293,Z293⟩,⟨Z1376,Z5868,Z1376,Z1376⟩,⟨Z2207,Z7079,Z2207,Z2207⟩,⟨Z3150,Z7735,Z3150,Z3150⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5183,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),(R Z6290 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R (R Z7309 u75 75) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3428⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5391,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1799,Z6564,Z1799,Z1799⟩,⟨(R u113 Z2604 113),Z7421,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3637⟩,⟨⟨(R (R Z1120 u21 21) u54 54),Z5697,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨Z2030,Z6945,Z2030,Z2030⟩,⟨Z2993,Z7537,Z2993,Z2993⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1188 85),Z5744,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6985 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3033,Z7588,Z3033,Z3033⟩⟩,⟨⟨Z336,Z5052,Z336,Z336⟩,⟨(R u96 Z1440 96),Z6074,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),(R Z7121 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3250,(R (R Z7783 u55 55) u119 119),Z3250,Z3250⟩⟩,⟨⟨Z648,Z5253,Z648,Z648⟩,⟨(R u32 Z1638 32),Z6366,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),(R Z7353 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3489⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5524,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u68 Z1848 68),Z6648,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2676,Z7458,Z2676,Z2676⟩,Z3697⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4739,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u96 Z1236 96),Z5787,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2141,Z7008,Z2141,Z2141⟩,⟨Z3055,(R (R Z7627 u55 55) u119 119),Z3055,Z3055⟩⟩,⟨⟨(R u68 Z391 68),Z5070,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R Z1490 u21 21),Z6134,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u37 Z2310 37),Z7142,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3320,(R (R Z7838 u55 55) u119 119),Z3320,Z3320⟩⟩,⟨⟨(R u74 Z702 74),Z5298,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1658 96),(R (R Z6436 u55 55) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),(R Z7381 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3530⟩,⟨⟨Z993,Z5614,Z993,Z993⟩,⟨(R u37 Z1887 37),Z6886,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7487,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3762⟩⟩,⟨⟨⟨Z247,Z4843,Z247,Z247⟩,⟨(R u74 Z1347 74),Z5852,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2182 74),(R Z7062 u75 75),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3119,(R Z7712 u89 89),Z3119,Z3119⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5139,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1535 32),(R Z6255 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2347 u101 101),(R Z7293 u75 75),(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3384⟩,⟨⟨Z770,Z5350,Z770,Z770⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6526 u89 89),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z7405,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3594⟩,⟨⟨(R u68 Z1031 68),Z5674,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u118 Z1969 118),(R Z6925 u75 75),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2958,(R Z7519 u89 89),Z2958,Z2958⟩,Z3829⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4916,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1404,Z5872,Z1404,Z1404⟩,⟨Z2218,Z7086,Z2218,Z2218⟩,⟨(R Z3156 u117 117),Z7740,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z590 u4 4),Z5188,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1581 32),(R Z6306 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),(R Z7314 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3436⟩,⟨⟨Z883,Z5405,Z883,Z883⟩,⟨Z1811,Z6576,Z1811,Z1811⟩,⟨(R u113 Z2617 113),(R Z7437 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩,⟨⟨(R u85 Z1126 85),Z5702,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2039 48),Z6950,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2997,Z7550,Z2997,Z2997⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1206 32),Z5749,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2110,(R Z6991 u89 89),Z2110,Z2110⟩,⟨Z3042,Z7596,Z3042,Z3042⟩⟩,⟨⟨(R Z348 u69 69),Z5057,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1451 96),(R (R Z6086 u55 55) u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),(R Z7126 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3264,(R (R Z7791 u55 55) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z660,Z5262,Z660,Z660⟩,⟨(R u96 Z1645 96),(R (R Z6388 u55 55) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),(R Z7359 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3498⟩,⟨⟨Z969,Z5563,Z969,Z969⟩,⟨(R u68 Z1857 68),Z6663,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2680,(R (R Z7470 u55 55) u119 119),Z2680,Z2680⟩,Z3704⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4756,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1275 u9 9),Z5813,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2153,Z7020,Z2153,Z2153⟩,⟨Z3078,(R Z7690 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5083,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1507 85),Z6148,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2314,(R (R Z7154 u55 55) u119 119),Z2314,Z2314⟩,⟨Z3325,(R (R Z7849 u55 55) u119 119),Z3325,Z3325⟩⟩,⟨⟨Z724,Z5306,Z724,Z724⟩,⟨Z1727,Z6444,Z1727,Z1727⟩,⟨(R u112 Z2479 112),(R Z7387 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3540⟩,⟨⟨(R Z1014 u4 4),Z5648,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z6892,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R Z2865 u55 55),Z7492,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3767⟩⟩,⟨⟨⟨Z262,Z4882,Z262,Z262⟩,⟨(R Z1355 u89 89),Z5859,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2198,(R Z7067 u75 75),Z2198,Z2198⟩,⟨(R Z3126 u57 57),(R (R (R Z7719 u55 55) u89 89) u119 119),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5145,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1549 96),(R Z6268 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),(R Z7298 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3392⟩,⟨⟨Z777,Z5360,Z777,Z777⟩,⟨(R (R Z1786 u33 33) u51 51),Z6533,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2552 113),Z7410,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3615⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5685,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 Z1978 37),(R Z6931 u75 75),(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7525,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3842⟩⟩,⟨⟨⟨Z309,Z4932,Z309,Z309⟩,⟨(R (R Z1410 u75 75) u89 89),Z5943,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2232,Z7093,Z2232,Z2232⟩,⟨(R Z3180 u54 54),Z7752,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z621,Z5192,Z621,Z621⟩,⟨(R u96 Z1601 96),Z6322,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),(R Z7322 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3445⟩,⟨⟨(R Z906 u50 50),Z5414,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R Z1817 u97 97),Z6590,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2646,(R Z7442 u89 89),Z2646,Z2646⟩,Z3651⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5707,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u48 Z2047 48),Z6958,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3006,Z7555,Z3006,Z3006⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4129,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1215 32),Z5760,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2130 u97 97),(R (R Z6997 u55 55) u119 119),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3046,Z7603,Z3046,Z3046⟩⟩,⟨⟨Z353,Z5062,Z353,Z353⟩,⟨Z1466,Z6094,Z1466,Z1466⟩,⟨(R u112 Z2279 112),Z7131,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7795,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z669 u69 69),Z5266,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1650 96),Z6398,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),(R Z7364 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3505⟩,⟨⟨Z980,Z5578,Z980,Z980⟩,⟨(R u37 Z1873 37),(R (R Z6692 u55 55) u119 119),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u118 Z2775 118),(R (R Z7475 u55 55) u119 119),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4769,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1307,Z5824,Z1307,Z1307⟩,⟨Z2164,(R (R Z7032 u55 55) u119 119),Z2164,Z2164⟩,⟨Z3104,(R Z7695 u89 89),Z3104,Z3104⟩⟩,⟨⟨(R u74 Z489 74),Z5100,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1521 32),Z6162,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2334,(R (R Z7159 u55 55) u119 119),Z2334,Z2334⟩,Z3331⟩,⟨⟨Z738,Z5312,Z738,Z738⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6499 u89 89),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2483 112),(R Z7395 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3559⟩,⟨⟨(R u68 Z1018 68),Z5652,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1925 37),Z6898,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R u113 Z2921 113),Z7498,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3774⟩⟩,⟨⟨⟨Z272,Z4900,Z272,Z272⟩,⟨Z1371,Z5864,Z1371,Z1371⟩,⟨Z2203,Z7072,Z2203,Z2203⟩,⟨(R Z3131 u57 57),(R (R (R Z7728 u55 55) u89 89) u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z531,Z5167,Z531,Z531⟩,⟨(R u32 Z1573 32),(R Z6283 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),(R Z7304 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5372,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6554 u55 55) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2556 113),Z7416,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩,⟨⟨Z1095,Z5693,Z1095,Z1095⟩,⟨(R (R Z2024 u101 101) u119 119),Z6940,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z2984,Z7532,Z2984,Z2984⟩,Z3850⟩⟩,⟨⟨⟨Z316,Z4993,Z316,Z316⟩,⟨(R u32 Z1419 32),(R Z6040 u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2239 u75 75),Z7098,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u118 Z3189 118),Z7757,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z633,Z5213,Z633,Z633⟩,⟨(R u96 Z1607 96),(R (R Z6335 u55 55) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),(R Z7331 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3452⟩,⟨⟨Z927,Z5459,Z927,Z927⟩,⟨Z1824,Z6598,Z1824,Z1824⟩,⟨(R (R Z2652 u50 50) u51 51),Z7447,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3658⟩,⟨⟨(R u118 Z1140 118),Z5716,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2061 112),Z6964,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7564,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1177 85),Z5741,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2073 112),Z6970,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3030,(R Z7581 u89 89),Z3030,Z3030⟩⟩,⟨⟨(R Z326 u3 3),Z5046,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1430 32),Z6050,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2248 48),Z7106,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3234,(R (R Z7778 u55 55) u119 119),Z3234,Z3234⟩⟩,⟨⟨(R Z643 u9 9),Z5247,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1633 32),Z6348,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3463⟩,⟨⟨Z941,Z5506,Z941,Z941⟩,⟨(R Z1844 u4 4),Z6643,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2673,Z7454,Z2673,Z2673⟩,Z3668⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4617,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1229 96),Z5782,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R (R Z7005 u55 55) u119 119),Z2136,Z2136⟩,⟨Z3051,Z7617,Z3051,Z3051⟩⟩,⟨⟨(R u68 Z380 68),Z5067,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1479,Z6118,Z1479,Z1479⟩,⟨Z2302,Z7138,Z2302,Z2302⟩,⟨Z3317,(R (R Z7828 u55 55) u119 119),Z3317,Z3317⟩⟩,⟨⟨(R Z692 u10 10),Z5289,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1655 96),Z6422,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),(R Z7377 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3514⟩,⟨⟨Z989,Z5597,Z989,Z989⟩,⟨(R u37 Z1881 37),Z6708,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u118 Z2780 118),(R (R Z7484 u55 55) u119 119),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4786,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1316,Z5836,Z1316,Z1316⟩,⟨(R u74 Z2171 74),(R Z7058 u75 75),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3113,(R Z7702 u89 89),Z3113,Z3113⟩⟩,⟨⟨(R u74 Z498 74),Z5133,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1532 32),(R Z6244 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2344,(R (R Z7169 u55 55) u119 119),Z2344,Z2344⟩,Z3341⟩,⟨⟨Z747,Z5342,Z747,Z747⟩,⟨(R Z1759 u97 97),(R (R (R Z6520 u55 55) u89 89) u119 119),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2506 113),Z7401,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3568⟩,⟨⟨(R u68 Z1025 68),Z5668,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1963,(R (R Z6921 u75 75) u89 89),Z1963,Z1963⟩,⟨(R u113 Z2936 113),(R Z7515 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4910,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1380,Z5869,Z1380,Z1380⟩,⟨Z2209,Z7080,Z2209,Z2209⟩,⟨(R Z3152 u117 117),(R (R Z7737 u55 55) u119 119),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z565,Z5184,Z565,Z565⟩,⟨(R u32 Z1578 32),Z6294,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),(R Z7310 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3430⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5393,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z6568,Z1800,Z1800⟩,⟨(R u113 Z2605 113),Z7422,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩,⟨⟨(R u85 Z1122 85),Z5699,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2032 48),Z6946,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2994,Z7538,Z2994,Z2994⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3883,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1191,Z5745,Z1191,Z1191⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6986 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3034,Z7590,Z3034,Z3034⟩⟩,⟨⟨Z343,Z5053,Z343,Z343⟩,⟨(R u96 Z1444 96),Z6076,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),(R Z7122 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3260,Z7784,Z3260,Z3260⟩⟩,⟨⟨Z650,Z5258,Z650,Z650⟩,⟨(R u32 Z1640 32),Z6374,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2433 112),(R Z7355 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3493⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5545,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u68 Z1853 68),Z6650,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,Z7459,Z2677,Z2677⟩,Z3699⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4742,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1238 96),Z5788,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2142,Z7016,Z2142,Z2142⟩,⟨Z3056,(R (R Z7628 u55 55) u119 119),Z3056,Z3056⟩⟩,⟨⟨(R u68 Z392 68),Z5071,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u85 Z1500 85),Z6135,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2311,Z7143,Z2311,Z2311⟩,⟨Z3321,(R (R Z7839 u55 55) u119 119),Z3321,Z3321⟩⟩,⟨⟨(R u74 Z714 74),Z5303,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1712,Z6438,Z1712,Z1712⟩,⟨(R u112 Z2475 112),(R Z7382 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3533⟩,⟨⟨Z996,Z5624,Z996,Z996⟩,⟨(R u37 Z1891 37),Z6887,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7488,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3763⟩⟩,⟨⟨⟨Z258,Z4848,Z258,Z258⟩,⟨(R u74 Z1349 74),Z5855,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2183,(R (R (R Z7064 u55 55) u75 75) u119 119),Z2183,Z2183⟩,⟨Z3120,(R (R (R Z7714 u55 55) u89 89) u119 119),Z3120,Z3120⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5140,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1546 96),(R Z6256 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),(R Z7294 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3385⟩,⟨⟨(R Z773 u75 75),Z5353,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6528 u89 89),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z7407 u55 55) u119 119),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3595⟩,⟨⟨(R u68 Z1035 68),Z5681,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u118 Z1970 118),(R (R (R Z6928 u55 55) u75 75) u119 119),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2959,(R Z7520 u89 89),Z2959,Z2959⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4926,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5879,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2223,Z7088,Z2223,Z2223⟩,⟨(R Z3157 u117 117),Z7748,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5189,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u32 Z1582 32),(R Z6308 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z7316 u55 55) u75 75) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3437⟩,⟨⟨Z894,Z5409,Z894,Z894⟩,⟨(R Z1813 u97 97),(R (R Z6586 u55 55) u119 119),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2626 u119 119),(R Z7438 u89 89),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3645⟩,⟨⟨(R u85 Z1127 85),Z5704,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2041 48),Z6952,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2998,Z7551,Z2998,Z2998⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3977,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1209 32),Z5750,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2115,Z6992,Z2115,Z2115⟩,⟨Z3043,Z7599,Z3043,Z3043⟩⟩,⟨⟨(R Z349 u69 69),Z5058,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1452 96),(R (R Z6088 u55 55) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),(R Z7127 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7792 u55 55) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z665 u69 69),Z5263,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1646 96),Z6392,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),(R Z7360 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3500⟩,⟨⟨Z971,Z5565,Z971,Z971⟩,⟨(R u68 Z1859 68),Z6664,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 (R u37 Z2698 37) 49),Z7471,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z4757,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5815,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2158 u10 10),(R (R Z7023 u55 55) u119 119),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3080,(R Z7691 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z450 65),Z5086,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1512 85),(R (R Z6153 u55 55) u119 119),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u37 Z2315 37),Z7155,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3326,(R (R Z7850 u55 55) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z735,Z5309,Z735,Z735⟩,⟨Z1730,Z6446,Z1730,Z1730⟩,⟨(R u112 Z2480 112),(R (R (R Z7392 u55 55) u75 75) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3553⟩,⟨⟨(R Z1015 u4 4),Z5649,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z6894,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R Z2866 u54 54),Z7494,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3769⟩⟩,⟨⟨⟨Z263,Z4895,Z263,Z263⟩,⟨Z1360,Z5861,Z1360,Z1360⟩,⟨Z2200,Z7068,Z2200,Z2200⟩,⟨(R Z3127 u57 57),(R Z7720 u89 89),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z518,Z5146,Z518,Z518⟩,⟨(R u96 Z1556 96),(R Z6272 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2359 48),(R Z7300 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5362,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6535,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7412 u89 89),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3616⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5687,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1988 37),Z6932,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7527 u55 55) u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3847⟩⟩,⟨⟨⟨Z310,Z4947,Z310,Z310⟩,⟨(R Z1411 u75 75),Z5951,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2236,Z7094,Z2236,Z2236⟩,⟨Z3181,Z7753,Z3181,Z3181⟩⟩,⟨⟨Z622,Z5197,Z622,Z622⟩,⟨(R u96 Z1602 96),Z6328,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),(R Z7325 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3446⟩,⟨⟨(R Z907 u50 50),Z5415,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1818,Z6592,Z1818,Z1818⟩,⟨Z2647,(R Z7443 u89 89),Z2647,Z2647⟩,Z3653⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z5712,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u48 Z2048 48),(R Z6960 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3009,(R (R Z7561 u55 55) u119 119),Z3009,Z3009⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4153,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1216 32),Z5775,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2131 u97 97),Z6998,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3047,Z7604,Z3047,Z3047⟩⟩,⟨⟨Z357,Z5063,Z357,Z357⟩,⟨Z1472,Z6096,Z1472,Z1472⟩,⟨(R u112 Z2280 112),(R (R Z7133 u55 55) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7796,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z670 u69 69),Z5267,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1651 96),Z6400,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),(R (R (R Z7366 u55 55) u75 75) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3506⟩,⟨⟨(R Z983 u81 81),Z5579,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u37 Z1874 37),(R (R Z6696 u55 55) u119 119),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u118 Z2776 118),Z7476,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4773,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1309,Z5825,Z1309,Z1309⟩,⟨(R u74 Z2166 74),(R (R Z7033 u55 55) u119 119),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3105,(R Z7696 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u74 Z491 74),Z5110,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1522 32),(R Z6234 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2337,Z7160,Z2337,Z2337⟩,Z3333⟩,⟨⟨Z739,Z5322,Z739,Z739⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6506 u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R Z7396 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3560⟩,⟨⟨Z1019,Z5658,Z1019,Z1019⟩,⟨(R u37 Z1929 37),Z6899,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R u113 Z2924 113),Z7499,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3793⟩⟩,⟨⟨⟨Z287,Z4902,Z287,Z287⟩,⟨Z1373,Z5865,Z1373,Z1373⟩,⟨Z2204,Z7075,Z2204,Z2204⟩,⟨Z3132,(R (R (R Z7729 u55 55) u89 89) u119 119),Z3132,Z3132⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5173,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1574 32),(R Z6284 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),(R Z7305 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5374,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,(R (R Z6556 u55 55) u119 119),Z1796,Z1796⟩,⟨(R u113 Z2557 113),Z7417,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩,⟨⟨Z1107,Z5694,Z1107,Z1107⟩,⟨(R Z2025 u101 101),(R (R Z6942 u55 55) u119 119),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2985,Z7533,Z2985,Z2985⟩,Z3852⟩⟩,⟨⟨⟨Z320,Z4994,Z320,Z320⟩,⟨(R u32 Z1420 32),Z6042,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2240 u75 75),Z7100,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u118 Z3202 118),(R (R Z7763 u55 55) u119 119),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z634,Z5217,Z634,Z634⟩,⟨(R u32 Z1627 32),(R (R Z6336 u55 55) u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2409 48),(R (R Z7343 u75 75) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3454⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5499,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1826,Z6599,Z1826,Z1826⟩,⟨Z2659,(R (R Z7449 u55 55) u119 119),Z2659,Z2659⟩,Z3660⟩,⟨⟨Z1148,Z5720,Z1148,Z1148⟩,⟨(R u112 Z2064 112),Z6965,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7565,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1185 85),Z5742,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2083,(R Z6982 u89 89),Z2083,Z2083⟩,⟨Z3031,(R Z7582 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z331,Z5047,Z331,Z331⟩,⟨(R u32 Z1431 32),(R Z6058 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2249 48),(R Z7118 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3235 u55 55),Z7779,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z644 u9 9),Z5250,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1634 32),(R Z6358 u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2430 112),(R (R Z7350 u75 75) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3465⟩,⟨⟨(R Z958 u51 51),Z5507,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1845,Z6644,Z1845,Z1845⟩,⟨Z2674,Z7455,Z2674,Z2674⟩,Z3670⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4625,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u96 Z1232 96),Z5785,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2138,Z7006,Z2138,Z2138⟩,⟨Z3052,(R (R Z7619 u55 55) u119 119),Z3052,Z3052⟩⟩,⟨⟨Z383,Z5068,Z383,Z383⟩,⟨Z1482,(R Z6126 u89 89),Z1482,Z1482⟩,⟨Z2305,Z7139,Z2305,Z2305⟩,⟨Z3318,(R (R Z7829 u55 55) u119 119),Z3318,Z3318⟩⟩,⟨⟨(R Z694 u10 10),Z5291,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1656 96),Z6426,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7379 u55 55) u75 75) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3515⟩,⟨⟨Z990,Z5603,Z990,Z990⟩,⟨(R u37 Z1885 37),Z6712,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z7485 u55 55) u119 119),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4793,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1330 u10 10),Z5837,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2172 74),(R Z7059 u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3114,(R Z7703 u89 89),Z3114,Z3114⟩⟩,⟨⟨(R u74 Z501 74),Z5137,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1533 32),(R (R Z6252 u75 75) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2345 u101 101),Z7170,(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3372⟩,⟨⟨Z748,Z5347,Z748,Z748⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6523 u89 89),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2508 113),Z7402,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩,⟨⟨(R u68 Z1027 68),Z5669,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u118 Z1966 118),(R Z6922 u75 75),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2942 u89 89),(R Z7516 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4912,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1385,Z5870,Z1385,Z1385⟩,⟨Z2214,(R Z7084 u89 89),Z2214,Z2214⟩,⟨(R Z3153 u117 117),Z7738,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z5185,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u32 Z1579 32),Z6296,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),(R Z7311 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5394,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1801,Z6574,Z1801,Z1801⟩,⟨(R u113 Z2615 113),(R Z7434 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3641⟩,⟨⟨(R u85 Z1124 85),Z5700,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2035 48),(R Z6948 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2995,Z7546,Z2995,Z2995⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1199 u119 119),Z5746,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6988 u55 55) u89 89) u119 119),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3035,(R (R Z7593 u55 55) u119 119),Z3035,Z3035⟩⟩,⟨⟨Z344,Z5055,Z344,Z344⟩,⟨(R u96 Z1446 96),Z6078,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3261 u119 119),Z7785,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z654,Z5259,Z654,Z654⟩,⟨(R u32 Z1642 32),Z6376,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),(R Z7356 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3495⟩,⟨⟨Z967,Z5560,Z967,Z967⟩,⟨(R u68 Z1854 68),Z6652,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2678,Z7460,Z2678,Z2678⟩,Z3701⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4745,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1242 96),Z5790,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2144,(R (R Z7018 u55 55) u119 119),Z2144,Z2144⟩,⟨Z3075,(R (R Z7629 u55 55) u119 119),Z3075,Z3075⟩⟩,⟨⟨Z403,Z5072,Z403,Z403⟩,⟨(R u85 Z1501 85),Z6142,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u37 Z2312 37),Z7144,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3322,Z7840,Z3322,Z3322⟩⟩,⟨⟨(R u74 Z715 74),Z5304,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1723,Z6440,Z1723,Z1723⟩,⟨(R u112 Z2476 112),(R (R (R Z7384 u55 55) u75 75) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3534⟩,⟨⟨Z998,Z5629,Z998,Z998⟩,⟨(R u37 (R Z1892 u33 33) 37),(R Z6890 u89 89),(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7490 u89 89),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3764⟩⟩,⟨⟨⟨Z260,Z4854,Z260,Z260⟩,⟨(R u74 Z1350 74),Z5856,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2189,(R Z7065 u75 75),Z2189,Z2189⟩,⟨Z3121,(R Z7716 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5143,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1547 96),(R Z6260 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),(R (R Z7296 u75 75) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3386⟩,⟨⟨Z774,Z5357,Z774,Z774⟩,⟨Z1765,(R Z6530 u89 89),Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z7408,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3596⟩,⟨⟨Z1037,Z5682,Z1037,Z1037⟩,⟨(R Z1972 u101 101),(R Z6929 u75 75),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2962,(R Z7521 u89 89),Z2962,Z2962⟩,Z3831⟩⟩,⟨⟨⟨Z300,Z4929,Z300,Z300⟩,⟨(R Z1408 u89 89),Z5930,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2227,(R (R Z7091 u55 55) u119 119),Z2227,Z2227⟩,⟨Z3158,(R (R Z7750 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z5190,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u96 Z1599 96),Z6312,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),(R Z7317 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3439⟩,⟨⟨Z897,Z5410,Z897,Z897⟩,⟨(R Z1814 u97 97),(R (R Z6587 u55 55) u119 119),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2628,(R (R (R Z7440 u55 55) u89 89) u119 119),Z2628,Z2628⟩,Z3647⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5705,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u48 Z2044 48),(R (R Z6955 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,(R (R Z7553 u55 55) u119 119),Z2999,Z2999⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3989,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1210 32),Z5751,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2121,Z6994,Z2121,Z2121⟩,⟨Z3044,(R (R Z7601 u55 55) u119 119),Z3044,Z3044⟩⟩,⟨⟨(R Z350 u69 69),Z5060,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1457 96),Z6090,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),Z7128,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7793 u55 55) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z666 u69 69),Z5264,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1647 96),Z6394,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R Z7361 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3501⟩,⟨⟨Z972,Z5573,Z972,Z972⟩,⟨(R u68 Z1860 68),Z6666,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u118 Z2771 118),Z7472,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z4762,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5816,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z2159 u10 10),Z7025,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3101,(R (R (R Z7693 u55 55) u89 89) u119 119),Z3101,Z3101⟩⟩,⟨⟨(R u74 Z486 74),Z5091,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1515 u89 89),(R (R Z6156 u55 55) u119 119),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2327,Z7156,Z2327,Z2327⟩,⟨Z3327,(R (R Z7851 u55 55) u119 119),Z3327,Z3327⟩⟩,⟨⟨Z736,Z5310,Z736,Z736⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6494 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2481 112),(R (R (R Z7393 u55 55) u75 75) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3555⟩,⟨⟨Z1016,Z5650,Z1016,Z1016⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6895,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R u118 Z2879 118),Z7495,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3771⟩⟩,⟨⟨⟨Z265,Z4896,Z265,Z265⟩,⟨Z1362,Z5862,Z1362,Z1362⟩,⟨Z2201,Z7069,Z2201,Z2201⟩,⟨(R Z3128 u57 57),(R Z7722 u89 89),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z519,Z5147,Z519,Z519⟩,⟨(R u96 Z1558 96),(R (R (R Z6278 u55 55) u75 75) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),(R Z7301 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5368,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6547,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7413,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3617⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5690,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1990 37),(R Z6935 u89 89),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7529,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3848⟩⟩,⟨⟨⟨Z314,Z4950,Z314,Z314⟩,⟨(R (R Z1412 u75 75) u89 89),Z6030,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2237 u75 75),(R Z7096 u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3182 u54 54),(R (R Z7755 u55 55) u119 119),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z628,Z5203,Z628,Z628⟩,⟨(R u96 Z1603 96),(R (R Z6333 u55 55) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7328 u55 55) u75 75) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3447⟩,⟨⟨(R Z908 u50 50),Z5416,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1820,Z6594,Z1820,Z1820⟩,⟨Z2648,Z7444,Z2648,Z2648⟩,Z3654⟩,⟨⟨Z1133,Z5714,Z1133,Z1133⟩,⟨(R u48 Z2050 48),Z6961,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3018,(R (R Z7562 u55 55) u119 119),Z3018,Z3018⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4333,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1218 32),Z5776,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2133 u97 97),Z6999,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3048,(R (R Z7614 u55 55) u119 119),Z3048,Z3048⟩⟩,⟨⟨Z377,Z5064,Z377,Z377⟩,⟨Z1473,Z6100,Z1473,Z1473⟩,⟨(R u112 Z2287 112),Z7134,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7819 u55 55) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z671,Z5272,Z671,Z671⟩,⟨(R u96 Z1652 96),(R Z6406 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),(R Z7367 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3509⟩,⟨⟨(R Z985 u81 81),Z5580,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u37 Z1875 37),(R (R Z6698 u55 55) u119 119),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u118 Z2777 118),Z7477,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4775,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,Z5826,Z1311,Z1311⟩,⟨Z2167,(R Z7053 u75 75),Z2167,Z2167⟩,⟨Z3107,(R Z7698 u89 89),Z3107,Z3107⟩⟩,⟨⟨(R u74 Z492 74),Z5122,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1523 32),(R Z6236 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,Z7161,Z2340,Z2340⟩,Z3335⟩,⟨⟨Z740,Z5325,Z740,Z740⟩,⟨Z1749,(R Z6508 u89 89),Z1749,Z1749⟩,⟨(R u112 Z2485 112),(R Z7397 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3561⟩,⟨⟨(R u68 Z1021 68),Z5661,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1931 37),(R Z6917 u75 75),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u113 Z2927 113),Z7500,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3794⟩⟩,⟨⟨⟨Z288,Z4903,Z288,Z288⟩,⟨Z1374,Z5866,Z1374,Z1374⟩,⟨Z2205,Z7076,Z2205,Z2205⟩,⟨Z3138,(R Z7732 u89 89),Z3138,Z3138⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5178,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1575 32),(R Z6286 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R Z7306 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3424⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5376,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1797,Z6559,Z1797,Z1797⟩,⟨(R u113 Z2558 113),(R (R Z7419 u55 55) u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩,⟨⟨(R Z1116 u21 21),Z5695,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2027 u101 101) u119 119),Z6943,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z2988,(R (R Z7535 u55 55) u119 119),Z2988,Z2988⟩,Z3854⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5001,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1424 32),Z6044,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2241 u75 75),Z7101,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3207,(R (R Z7764 u55 55) u119 119),Z3207,Z3207⟩⟩,⟨⟨Z638,Z5224,Z638,Z638⟩,⟨(R u32 Z1628 32),Z6338,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),(R (R Z7344 u75 75) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3455⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5500,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1830,(R (R Z6638 u55 55) u119 119),Z1830,Z1830⟩,⟨Z2661,Z7450,Z2661,Z2661⟩,Z3661⟩,⟨⟨Z1154,Z5727,Z1154,Z1154⟩,⟨(R u112 Z2067 112),(R (R Z6967 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3026,Z7566,Z3026,Z3026⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),Z3880,(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R u85 Z1186 85),Z5743,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2084,(R Z6983 u89 89),Z2084,Z2084⟩,⟨Z3032,(R (R (R Z7584 u55 55) u89 89) u119 119),Z3032,Z3032⟩⟩,⟨⟨Z333,Z5048,Z333,Z333⟩,⟨(R u32 Z1432 32),Z6066,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),(R Z7119 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3236 u55 55),Z7780,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z647,Z5252,Z647,Z647⟩,⟨(R u32 Z1636 32),(R Z6360 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2431 112),(R (R Z7352 u75 75) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3488⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5508,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1847,Z6646,Z1847,Z1847⟩,⟨Z2675,(R (R Z7457 u55 55) u119 119),Z2675,Z2675⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4717,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u96 Z1235 96),Z5786,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2139,Z7007,Z2139,Z2139⟩,⟨Z3054,Z7620,Z3054,Z3054⟩⟩,⟨⟨(R u68 Z385 68),Z5069,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1485,Z6132,Z1485,Z1485⟩,⟨(R u37 Z2306 37),(R (R Z7141 u55 55) u119 119),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3319,Z7831,Z3319,Z3319⟩⟩,⟨⟨(R Z697 u10 10),Z5293,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1657 96),Z6428,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),(R Z7380 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3528⟩,⟨⟨Z991,Z5613,Z991,Z991⟩,⟨(R u37 Z1886 37),(R Z6885 u75 75),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7486,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3761⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4820,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1333 u10 10),Z5849,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2181 74),(R Z7061 u75 75),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3115,(R Z7704 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z504 74),Z5138,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1534 32),(R Z6253 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2346 u101 101),Z7172,(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3382⟩,⟨⟨Z765,Z5348,Z765,Z765⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6524 u89 89),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2512 113),Z7404,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3578⟩,⟨⟨(R u68 Z1029 68),Z5671,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1968,(R Z6923 u75 75),Z1968,Z1968⟩,⟨Z2946,(R (R (R Z7518 u55 55) u89 89) u119 119),Z2946,Z2946⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4915,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1395,Z5871,Z1395,Z1395⟩,⟨Z2217,Z7085,Z2217,Z2217⟩,⟨(R Z3155 u117 117),Z7739,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z588 u10 10),Z5186,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1580 32),Z6298,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),(R Z7313 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5404,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1808,Z6575,Z1808,Z1808⟩,⟨(R u113 Z2616 113),(R Z7435 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5701,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u48 Z2038 48),Z6949,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2996,(R (R Z7548 u55 55) u119 119),Z2996,Z2996⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1203 32),Z5748,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6990 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3041,Z7595,Z3041,Z3041⟩⟩,⟨⟨(R Z347 u69 69),Z5056,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1450 96),Z6080,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),(R Z7125 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3262 u119 119),Z7786,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z656,Z5260,Z656,Z656⟩,⟨(R u96 Z1644 96),Z6380,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7358 u55 55) u75 75) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3496⟩,⟨⟨Z968,Z5562,Z968,Z968⟩,⟨Z1856,(R (R Z6660 u55 55) u119 119),Z1856,Z1856⟩,⟨Z2679,Z7468,Z2679,Z2679⟩,Z3703⟩⟩,⟨⟨⟨(R u68 Z186 68),Z4751,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1255,Z5801,Z1255,Z1255⟩,⟨Z2150,Z7019,Z2150,Z2150⟩,⟨Z3077,(R Z7688 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5077,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1506 85),Z6144,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u37 Z2313 37),Z7152,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3323,Z7842,Z3323,Z3323⟩⟩,⟨⟨Z721,Z5305,Z721,Z721⟩,⟨Z1725,Z6442,Z1725,Z1725⟩,⟨(R u112 Z2477 112),(R Z7385 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3536⟩,⟨⟨(R Z1010 u4 4),Z5644,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z6891,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7491,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3765⟩⟩,⟨⟨⟨Z261,Z4880,Z261,Z261⟩,⟨(R u74 Z1353 74),Z5857,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2191,(R Z7066 u75 75),Z2191,Z2191⟩,⟨Z3125,(R Z7717 u89 89),Z3125,Z3125⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5144,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1548 96),(R Z6266 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),(R Z7297 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3388⟩,⟨⟨(R Z775 u75 75),Z5359,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1770,(R Z6532 u89 89),Z1770,Z1770⟩,⟨(R u113 Z2551 113),Z7409,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨(R u85 Z1070 85),Z5684,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1977,(R Z6930 u75 75),Z1977,Z1977⟩,⟨Z2965,Z7522,Z2965,Z2965⟩,Z3832⟩⟩,⟨⟨⟨Z308,Z4931,Z308,Z308⟩,⟨(R (R Z1409 u75 75) u89 89),Z5942,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2229,Z7092,Z2229,Z2229⟩,⟨(R Z3179 u54 54),Z7751,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z618,Z5191,Z618,Z618⟩,⟨(R u96 Z1600 96),Z6314,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),(R Z7319 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3443⟩,⟨⟨(R Z905 u50 50),Z5411,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R Z1815 u97 97),(R (R Z6588 u55 55) u119 119),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2645,(R Z7441 u89 89),Z2645,Z2645⟩,Z3649⟩,⟨⟨(R u85 Z1129 85),Z5706,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2045 48),Z6956,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3005,Z7554,Z3005,Z3005⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4013,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1212 32),Z5752,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2122,Z6995,Z2122,Z2122⟩,⟨Z3045,Z7602,Z3045,Z3045⟩⟩,⟨⟨(R Z352 u69 69),Z5061,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1458 96),Z6092,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),Z7130,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7794,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z668 u69 69),Z5265,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1649 96),Z6396,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),(R Z7363 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3503⟩,⟨⟨Z979,Z5574,Z979,Z979⟩,⟨Z1865,Z6668,Z1865,Z1865⟩,⟨(R u118 Z2774 118),Z7473,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z4763,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5823,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2162 u10 10),(R (R Z7031 u55 55) u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3103,(R Z7694 u89 89),Z3103,Z3103⟩⟩,⟨⟨(R u74 Z488 74),Z5097,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1520 32),Z6160,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,Z7157,Z2333,Z2333⟩,Z3328⟩,⟨⟨Z737,Z5311,Z737,Z737⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6498 u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),(R (R (R Z7394 u55 55) u75 75) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3557⟩,⟨⟨Z1017,Z5651,Z1017,Z1017⟩,⟨Z1924,(R (R Z6897 u55 55) u119 119),Z1924,Z1924⟩,⟨(R Z2891 u119 119),(R (R Z7497 u55 55) u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3773⟩⟩,⟨⟨⟨Z267,Z4897,Z267,Z267⟩,⟨Z1364,Z5863,Z1364,Z1364⟩,⟨Z2202,(R Z7071 u89 89),Z2202,Z2202⟩,⟨(R Z3130 u57 57),(R (R (R Z7727 u55 55) u89 89) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z522,Z5160,Z522,Z522⟩,⟨(R u96 Z1559 96),(R (R (R Z6280 u55 55) u75 75) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z7303 u55 55) u75 75) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5371,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6548,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7414,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3618⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5692,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1992 37),Z6939,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2982,Z7530,Z2982,Z2982⟩,Z3849⟩⟩,⟨⟨⟨Z315,Z4957,Z315,Z315⟩,⟨(R u32 Z1414 32),(R Z6038 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2238 u75 75),Z7097,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3184 u54 54),Z7756,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z632,Z5211,Z632,Z632⟩,⟨(R u96 Z1606 96),(R (R Z6334 u55 55) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),(R Z7329 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3449⟩,⟨⟨Z920,Z5417,Z920,Z920⟩,⟨Z1821,Z6596,Z1821,Z1821⟩,⟨(R (R Z2651 u50 50) u51 51),Z7446,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3656⟩,⟨⟨Z1138,Z5715,Z1138,Z1138⟩,⟨(R u112 Z2058 112),Z6962,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7563 u55 55) u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),Z4509,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1219 32),Z5778,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2134 u97 97),Z7002,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3049,Z7615,Z3049,Z3049⟩⟩,⟨⟨(R Z378 u4 4),Z5065,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1476,Z6110,Z1476,Z1476⟩,⟨Z2295,Z7135,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7820,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z679,Z5280,Z679,Z679⟩,⟨(R u96 Z1653 96),(R Z6408 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2468 48),(R Z7368 u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3510⟩,⟨⟨(R Z986 u81 81),Z5583,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u37 Z1879 37),(R (R Z6700 u55 55) u119 119),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u118 Z2778 118),Z7478,(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4778,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1312,Z5827,Z1312,Z1312⟩,⟨(R u74 Z2169 74),(R Z7054 u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3108,(R Z7699 u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u74 Z495 74),Z5127,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1530 32),(R Z6240 u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2342 u101 101),(R (R Z7167 u55 55) u119 119),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3337⟩,⟨⟨Z741,Z5332,Z741,Z741⟩,⟨Z1750,(R Z6512 u89 89),Z1750,Z1750⟩,⟨(R u112 Z2487 112),Z7398,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3564⟩,⟨⟨(R u68 Z1023 68),Z5662,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1950 u54 54),(R Z6918 u75 75),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2930 113),(R Z7512 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3799⟩⟩,⟨⟨⟨Z289,Z4904,Z289,Z289⟩,⟨Z1375,Z5867,Z1375,Z1375⟩,⟨Z2206,(R (R Z7078 u55 55) u119 119),Z2206,Z2206⟩,⟨Z3147,Z7734,Z3147,Z3147⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5182,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),(R Z6288 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R Z7307 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3427⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5381,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1798,Z6560,Z1798,Z1798⟩,⟨(R u113 Z2603 113),Z7420,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5696,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z2028 u119 119),Z6944,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2991,Z7536,Z2991,Z2991⟩,Z3855⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5007,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1425 32),Z6046,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),(R (R Z7103 u55 55) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3211,(R (R Z7765 u55 55) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R Z639 u9 9),Z5229,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1629 32),Z6340,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),(R (R Z7346 u75 75) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3456⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5504,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1839,(R (R Z6640 u55 55) u119 119),Z1839,Z1839⟩,⟨Z2671,Z7451,Z2671,Z2671⟩,Z3663⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5733,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2070 112),Z6968,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3028,(R Z7578 u89 89),Z3028,Z3028⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29638 ok29638)
