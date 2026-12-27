import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s26202 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043681222930297585694) (lf 90117) (lf 90117)) (node (lf 135252279746738) (lf 88521021014038) (lf 135252279746738) (lf 135252279746738)) (node (lf 135254427492562) (lf 8707745992987516633114) (lf 135254427492562) (lf 135254427492562)) (lf 69277555056698)) (node (node (lf 47281013456919) (lf 9371864818334892130348) (lf 47281013456919) (lf 47281013456919)) (node (lf 9298010295745849426076) (lf 141303619682342) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832853197) (lf 1098976173398310950) (lf 14832853197) (lf 14832853197)) (lf 3490065)) (node (node (lf 1319065) (lf 9372026952319524274228) (lf 1319065) (lf 1319065)) (node (lf 128107132035269) (lf 6051225687487578062860) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 9076897073632771997770) (lf 136905372803273) (lf 136905372803273)) (lf 3539327)) (node (node (lf 3288719401) (lf 8855365009061525962828) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 111055640772630) (lf 7583965263) (lf 7583965263)) (lf 16309182643) (lf 6346391615862070296604))) (node (node (node (lf 106507) (lf 9298140884738121613342) (lf 106507) (lf 106507)) (node (lf 16711622839) (lf 84671052693530) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 9224434971037418749978) (lf 14564368585) (lf 14564368585)) (lf 68727732019293)) (node (node (lf 50031738740763) (lf 8855256906177794457646) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371806279240076607646) (lf 945863684692525124) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 1044950569250865190) (lf 8523603999) (lf 8523603999)) (lf 3457325)) (node (node (lf 3087335463) (lf 9371927874227233570870) (lf 3087335463) (lf 3087335463)) (node (lf 129207314800843) (lf 882782497342275596) (lf 129207314800843) (lf 129207314800843)) (lf 62129722466349) (lf 9297870661063897497616)) (node (node (lf 1466419) (lf 9372062995410194464846) (lf 1466419) (lf 1466419)) (node (lf 5772050515) (lf 1044942872669356054) (lf 5772050515) (lf 5772050515)) (lf 1135043461982863540) (lf 9371720694350722990108))) (node (node (node (lf 94568470151309) (lf 9297996775047603634216) (lf 94568470151309) (lf 94568470151309)) (node (lf 94905178124558541550665754) (lf 1062938033081122842) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072629275) (lf 8560090981101837107236) (lf 67626072629275) (lf 67626072629275)) (lf 2089087)) (node (node (lf 10478164998020239958042) (lf 9371864819434403758126) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 2105533) (lf 1157559258209747018) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 9002893911361545863218) (lf 1827033) (lf 1827033)) (lf 3391829)) (node (node (lf 3959808045) (lf 9371873833230728282170) (lf 3959808045) (lf 3959808045)) (node (lf 114912724082885) (lf 7748515293456293724172) (lf 114912724082885) (lf 114912724082885)) (lf 1135039063399416012) (lf 9371783738148436525072)) (node (node (lf 64324987412517) (lf 9298276025712291807322) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045637) (lf 1099008059235991574) (lf 64327672045637) (lf 64327672045637)) (lf 136905775440055) (lf 9371864809538799108124))) (node (node (node (lf 14026940557) (lf 6862972516317008347180) (lf 14026940557) (lf 14026940557)) (node (lf 8389107771) (lf 1157560355171254308) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675210) (lf 8560235096289913225252) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056889)) (node (node (lf 10551960966121102983190) (lf 9150666020136072118318) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 46184589205508) (lf 1157560360003092588) (lf 46184589205508) (lf 46184589205508)) (node (lf 1990891) (lf 7748542345840383574084) (lf 1990891) (lf 1990891)) (lf 3408249)) (node (node (lf 130304007577741) (lf 9298077857433082495048) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1044919782924828694) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129722695729) (lf 6862900447727854010392)) (node (node (lf 16443154597) (lf 88520081588236) (lf 16443154597) (lf 16443154597)) (node (lf 16443416773) (lf 945840589646381082) (lf 16443416773) (lf 16443416773)) (lf 113643749955258445950943288) (lf 6862963501421172195358)))) (node (node (node (node (lf 565253) (lf 7896134291938117009438) (lf 565253) (lf 565253)) (node (lf 3825655849) (lf 17247289366) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 7748542322750639390746) (lf 8120901719) (lf 8120901719)) (lf 140204713140459)) (node (node (lf 10330573028833030774806) (lf 8855419034664868462636) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228309023) (lf 1157532868319674418) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 945863679390810150) (lf 16980353229) (lf 16980353229)) (lf 3375389)) (node (node (lf 29140078338053) (lf 9298059833138968330294) (lf 29140078338053) (lf 29140078338053)) (node (lf 127557846040777) (lf 8559982881516640485388) (lf 127557846040777) (lf 127557846040777)) (node (lf 1117024664621465800) (lf 9224480037820018114642) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 6346382602065745772560)) (node (node (lf 7583703085) (lf 8855419052257054507084) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 134148203528214) (lf 7583965201) (lf 7583965201)) (lf 68727597867061) (lf 7822131141761518780444))) (node (node (node (lf 614411) (lf 9298275992726942973982) (lf 614411) (lf 614411)) (node (lf 12416524441) (lf 801725404724740122) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 801730896981180452) (lf 14564270233) (lf 14564270233)) (lf 114852675792889672658419804)) (node (node (lf 120407194837147) (lf 7527109347266800336942) (lf 120407194837147) (lf 120407194837147)) (node (lf 1056829) (lf 1157554859760517188) (lf 1056829) (lf 1056829)) (node (lf 14967070879) (lf 1126015363751493670) (lf 14967070879) (lf 14967070879)) (lf 3424567)) (node (node (lf 2751782949) (lf 9372080996614564446262) (lf 2751782949) (lf 2751782949)) (node (lf 128657491869899) (lf 1062926485121449996) (lf 128657491869899) (lf 128657491869899)) (lf 61579966644268) (lf 9297933711458680799248)) (node (node (lf 3892740147) (lf 9298122900026426048596) (lf 3892740147) (lf 3892740147)) (node (lf 133605361361107) (lf 1126007667169984534) (lf 133605361361107) (lf 133605361361107)) (lf 2023543) (lf 9297942725255005323292))) (node (node (node (lf 918828892453732493) (lf 9371846801737359360040) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 138001528610995) (lf 1107974029354909722) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003542139083) (lf 9224173767756588924964) (lf 138003542139083) (lf 138003542139083)) (lf 8523800671)) (node (node (lf 12684861595) (lf 9150512897748741242926) (lf 12684861595) (lf 12684861595)) (node (lf 1450145) (lf 1157552661676752978) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 8560199075189475590194) (lf 1810649) (lf 1810649)) (lf 3375457)) (node (node (lf 3087368202) (lf 8855401027962940342330) (lf 3087368202) (lf 3087368202)) (node (lf 130305886871749) (lf 9076707888363561631756) (lf 130305886871749) (lf 130305886871749)) (lf 1135039063399170220) (lf 9371873810140984098832)) (node (node (lf 11363716799950966136868) (lf 9372063014101892137072) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119311307530437) (lf 6567779565245240213530) (lf 119311307530437) (lf 119311307530437)) (lf 140204310192311) (lf 8043735265026314502172))) (node (node (node (lf 14295474329) (lf 9371729710346070769708) (lf 14295474329) (lf 14295474329)) (node (lf 8389107757) (lf 141299189956646) (lf 8389107757) (lf 8389107757)) (node (lf 9224362949183415074970) (lf 9003056033251550101540) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105593)) (node (node (lf 12819095707) (lf 9372062977818008420398) (lf 12819095707) (lf 12819095707)) (node (lf 13691846853) (lf 1157562559563251828) (lf 13691846853) (lf 13691846853)) (node (lf 1908841) (lf 8707809066472044118084) (lf 1908841) (lf 1908841)) (lf 3539321)) (node (node (lf 130304812884109) (lf 8855392028460266979400) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 90162503909398) (lf 1695823) (lf 1695823)) (lf 1153054011597390000) (lf 6862963498122637312024)) (node (node (lf 34638307680295) (lf 882794047046451212) (lf 34638307680295) (lf 34638307680295)) (node (lf 6376054867) (lf 1107970178647638042) (lf 6376054867) (lf 6376054867)) (lf 136905775554793) (lf 8043564129339985739806)))) (node (node (node (node (lf 1677860869) (lf 8043735266125826129950) (lf 1677860869) (lf 1677860869)) (node (lf 3825639449) (lf 111061479538710) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 8560235090792355086362) (lf 5973385241) (lf 5973385241)) (lf 9372081034555501134042)) (node (node (lf 17044376608779) (lf 9372062976718496792620) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325111) (lf 1157552659529269298) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 1107993268392067110) (lf 6376087631) (lf 6376087631)) (lf 3490077)) (node (node (lf 28590255415300) (lf 8855364996966898057270) (lf 28590255415300) (lf 28590255415300)) (node (lf 50032947060747) (lf 7453223273088327909388) (lf 50032947060747) (lf 50032947060747)) (lf 1117024664621220008) (lf 7822122127965194256400)) (node (node (lf 11879702701) (lf 9372062994310682837068) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 909824986230177814) (lf 14027432137) (lf 14027432137)) (lf 68177774944308) (lf 9297870667660967264284))) (node (node (node (lf 42333143965709) (lf 7379481348182792060968) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094124083) (lf 909815645750247450) (lf 4094124083) (lf 4094124083)) (node (lf 67626206978131) (lf 1044925280483065892) (lf 67626206978131) (lf 67626206978131)) (lf 114852675792886373586534460)) (node (node (lf 119857371906203) (lf 9150422825756193669166) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564861) (lf 1126007669787672644) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 1108015258624950310) (lf 17114587343) (lf 17114587343)) (lf 3408193)) (node (node (lf 7046766629) (lf 9150485882748046737466) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 7231925394598193938444) (lf 42336231399437) (lf 42336231399437)) (lf 132507057873069) (lf 9371756716550672252944)) (node (node (lf 133603213615283) (lf 9372026969911710318676) (lf 133603213615283) (lf 133603213615283)) (node (lf 133055538430163) (lf 1098989367538040854) (lf 133055538430163) (lf 133055538430163)) (lf 69826975031351) (lf 9371765730346996776988))) (node (node (node (lf 1433759) (lf 9371873823335123632168) (lf 1433759) (lf 1433759)) (node (lf 1126004373065261234) (lf 141298250334244) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610245066907) (lf 8707745998485074772004) (lf 122610245066907) (lf 122610245066907)) (lf 140204578693311)) (node (node (lf 12684861581) (lf 9298113871936450363438) (lf 12684861581) (lf 12684861581)) (node (lf 1613893) (lf 1157562557281550418) (lf 1613893) (lf 1613893)) (node (lf 1777873) (lf 9224281861844227407922) (lf 1777873) (lf 1777873)) (lf 3490145)) (node (node (lf 3020201997) (lf 9371927876426256826426) (lf 3020201997) (lf 3020201997)) (node (lf 130305886871693) (lf 9002956940865608237068) (lf 130305886871693) (lf 130305886871693)) (lf 8523472943) (lf 9298140877041540218896)) (node (node (lf 12148170917) (lf 88521021857818) (lf 12148170917) (lf 12148170917)) (node (lf 134704470319301) (lf 8560027925209495666714) (lf 134704470319301) (lf 134704470319301)) (lf 9372063017957968232630) (lf 8855419025868775440412))) (node (node (node (lf 14228357272) (lf 8043618180232095678508) (lf 14228357272) (lf 14228357272)) (node (lf 12685107357) (lf 111061479538726) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 9224434976534976888868) (lf 6241869853) (lf 6241869853)) (lf 3482023)) (node (node (lf 999903581619609754) (lf 9371783757939645825076) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5772001352) (lf 76968364261388) (lf 5772001352) (lf 5772001352)) (node (lf 66527500509225) (lf 9003074065242245660740) (lf 66527500509225) (lf 66527500509225)) (lf 3441021)) (node (node (lf 8707709976289488437388) (lf 8043744296414825070664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 647243) (lf 945846087204503574) (lf 647243) (lf 647243)) (lf 16846332147) (lf 8855274908481676066840)) (node (node (lf 65424633159703) (lf 1157540562351046668) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 7748434236359582302234) (lf 65426781003799) (lf 65426781003799)) (lf 9445854497302006923448) (lf 8043600158137004769310)))) (node (node (node (node (lf 4899282969) (lf 9298122870339612098590) (lf 4899282969) (lf 4899282969)) (node (lf 8120639513) (lf 141304022384662) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 9224317877447106904090) (lf 14564384981) (lf 14564384981)) (lf 9298289549712696230074)) (node (node (lf 50029725442059) (lf 9371756733043346669614) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819292319) (lf 1157562555134066738) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 1062960569982205990) (lf 8523604055) (lf 8523604055)) (lf 3440927)) (node (node (lf 12080971941) (lf 9298113876334496874550) (lf 12080971941) (lf 12080971941)) (node (lf 49483258355722) (lf 9002749775282748817420) (lf 49483258355722) (lf 49483258355722)) (lf 137454793089226) (lf 9297861653864642740240)) (node (node (lf 16174686381) (lf 9371927887421373104206) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 1098976173398310934) (lf 16174948497) (lf 16174948497)) (lf 139104933028021) (lf 6862963500321660567580))) (node (node (node (lf 95118293082253) (lf 9150368779262130241576) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959840795) (lf 945840592800858138) (lf 3959840795) (lf 3959840795)) (node (lf 67626341195851) (lf 1125990074983694372) (lf 67626341195851) (lf 67626341195851)) (lf 139105067180221)) (node (node (lf 1286173) (lf 8855337970971087274030) (lf 1286173) (lf 1286173)) (node (lf 2105535) (lf 1157552661139882058) (lf 2105535) (lf 2105535)) (node (lf 761945) (lf 1126035154961088550) (lf 761945) (lf 761945)) (lf 3522881)) (node (node (lf 127555161366692) (lf 9371864826031473524794) (lf 127555161366692) (lf 127555161366692)) (node (lf 100344827939109294114947140) (lf 9002812825677532119052) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104396091597) (lf 7822257235954015617040)) (node (node (lf 133053390684339) (lf 9372062999808240975958) (lf 133053390684339) (lf 133053390684339)) (node (lf 51132995625029) (lf 1098993765584617494) (lf 51132995625029) (lf 51132995625029)) (lf 140204444672231) (lf 9371783744745506291740))) (node (node (node (lf 5435957261) (lf 9371927866530652176424) (lf 5435957261) (lf 5435957261)) (node (lf 1126004372998078618) (lf 1157552658589745188) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003407855819) (lf 7748542328248197529636) (lf 138003407855819) (lf 138003407855819)) (lf 1153061708849987774)) (node (node (lf 34636696870935) (lf 9371909855430677545006) (lf 34636696870935) (lf 34636696870935)) (node (lf 46184589230149) (lf 1126027460996972648) (lf 46184589230149) (lf 46184589230149)) (node (lf 1712289) (lf 9076743938051301589042) (lf 1712289) (lf 1712289)) (lf 3441009)) (node (node (lf 59926403915789) (lf 9298276008120105762874) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 801725399422943254) (lf 130306960629957) (lf 130306960629957)) (lf 1974385) (lf 9372080975723843518480)) (node (node (lf 134702591025317) (lf 88520081457164) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368581) (lf 9224110711864247484442) (lf 14564368581) (lf 14564368581)) (lf 2039929) (lf 9372026939125384740892))) (node (node (node (lf 30238650343447) (lf 8043681230626878980140) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091061) (lf 115457378631718) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 909824986230177830) (lf 8389369933) (lf 8389369933)) (lf 3375377)) (node (node (lf 270361) (lf 9371873829932193398836) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 945832893064855564) (lf 1646665) (lf 1646665)) (node (lf 65977744687144) (lf 8707809069770579001418) (lf 65977744687144) (lf 65977744687144)) (lf 3359103)) (node (node (lf 385063) (lf 9298239987019668127816) (lf 385063) (lf 385063)) (node (lf 122059751022794) (lf 1107975676205760534) (lf 122059751022794) (lf 122059751022794)) (lf 16577880275) (lf 9371900836136794882072)) (node (node (lf 135802505322675) (lf 1107974028415385612) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804653068499) (lf 9224173762259030786074) (lf 135804653068499) (lf 135804653068499)) (lf 69827377979451) (lf 8855274911780210950174))))) (node (node (node (node (node (lf 81924) (lf 9298059819944828796958) (lf 81924) (lf 81924)) (node (lf 135252682408119) (lf 90162369667094) (lf 135252682408119) (lf 135252682408119)) (node (lf 135254830153943) (lf 9002893898167406329882) (lf 135254830153943) (lf 135254830153943)) (lf 68177976049722)) (node (node (lf 47282624118807) (lf 8855364991469339918380) (lf 47282624118807) (lf 47282624118807)) (node (lf 4228341815) (lf 141303753916454) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 1107983372787269670) (lf 16980353243) (lf 16980353243)) (lf 3408153)) (node (node (lf 1319057) (lf 9372062981116543303732) (lf 1319057) (lf 1319057)) (node (lf 128107668906181) (lf 693631310979350540) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 9224480033421971603530) (lf 136905372803241) (lf 136905372803241)) (lf 5756068777307456864272)) (node (node (lf 3288719377) (lf 9371873843126332932172) (lf 3288719377) (lf 3288719377)) (node (lf 7583965261) (lf 115454224154646) (lf 7583965261) (lf 7583965261)) (lf 9224480056519836713138) (lf 6715326497336932417564))) (node (node (node (lf 5033271307) (lf 9371927861033094037534) (lf 5033271307) (lf 5033271307)) (node (lf 12416622761) (lf 141297579245594) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 9076897047244492931098) (lf 16711885013) (lf 16711885013)) (lf 68727732019261)) (node (node (lf 50031738707979) (lf 9150404811357684154414) (lf 50031738707979) (lf 50031738707979)) (node (lf 516157) (lf 945863682545041476) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 1062964968028782630) (lf 14967070935) (lf 14967070935)) (lf 3391797)) (node (node (lf 3624206375) (lf 9372026953419035902006) (lf 3624206375) (lf 3624206375)) (node (lf 119860593524939) (lf 909804095509151756) (lf 119860593524939) (lf 119860593524939)) (lf 68726792233005) (lf 6862963493724590800912)) (node (node (lf 32439284441139) (lf 9372081009808703979598) (lf 32439284441139) (lf 32439284441139)) (node (lf 6040485971) (lf 1062957271447273494) (lf 6040485971) (lf 6040485971)) (lf 1117027414004367540) (lf 6862972507520915324956))) (node (node (node (lf 112160656195725) (lf 9371783751342576058408) (lf 112160656195725) (lf 112160656195725)) (node (lf 103916399648923) (lf 1157554856941944858) (lf 103916399648923) (lf 103916399648923)) (node (lf 104575551798932480008470554) (lf 8707664933691781955620) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 8523833463)) (node (node (lf 85837127663781805736280076) (lf 7896134300734210031662) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 1157560357721391178) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 9076680887656518287410) (lf 1827025) (lf 1827025)) (lf 3424597)) (node (node (lf 3959791627) (lf 7896161328929044070458) (lf 3959791627) (lf 3959791627)) (node (lf 130306155323595) (lf 9076680866765797359628) (lf 130306155323595) (lf 130306155323595)) (lf 1135039063399415980) (lf 8043681215233716191248)) (node (node (lf 64325524299813) (lf 9372063002007264231514) (lf 64325524299813) (lf 64325524299813)) (node (lf 12544200349672429731908) (lf 1126029657402867734) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 136905775308983) (lf 7896134290838605381660))) (node (node (node (lf 114910844559501) (lf 7600842279266732589100) (lf 114910844559501) (lf 114910844559501)) (node (lf 4094074909) (lf 1125990077601628196) (lf 4094074909) (lf 4094074909)) (node (lf 8191345281055680184474) (lf 8707809048879858073636) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056881)) (node (node (lf 86441664369572614550798358) (lf 9298239972726016966702) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117111747322053) (lf 1126029660020228204) (lf 117111747322053) (lf 117111747322053)) (node (lf 16242262246) (lf 9002920942854914785348) (lf 16242262246) (lf 16242262246)) (lf 3424633)) (node (node (lf 103915460010125) (lf 8855365006862502707272) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 1098962979258581014) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 111225898279994892218925104) (lf 8043492068447412797464)) (node (node (lf 9002857885867424759972) (lf 141296639721484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 1044919782924927002) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 113643749955258445950812216) (lf 8043555122140730982430)))) (node (node (node (node (lf 2483134469) (lf 8855364983772758523934) (lf 2483134469) (lf 2483134469)) (node (lf 3825655833) (lf 97867339808790) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 8560199061995336056858) (lf 5973401625) (lf 5973401625)) (lf 139105067163835)) (node (node (lf 14564139161) (lf 9298140892434703007788) (lf 14564139161) (lf 14564139161)) (node (lf 8523341879) (lf 1157536166854606898) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 1044942872669356070) (lf 14832738461) (lf 14832738461)) (lf 3391773)) (node (node (lf 28590255439909) (lf 9371846809433940754486) (lf 28590255439909) (lf 28590255439909)) (node (lf 1044953874766045380) (lf 738667307253137420) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1117024664621465768) (lf 9076897092324469669996) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 6641530507245635469328)) (node (node (lf 3288670225) (lf 9298140910026889052236) (lf 3288670225) (lf 3288670225)) (node (lf 14027448525) (lf 135247849373718) (lf 14027448525) (lf 14027448525)) (lf 66528305913909) (lf 7895918118056491204636))) (node (node (node (lf 1155085) (lf 9372062969021915398174) (lf 1155085) (lf 1155085)) (node (lf 16711622825) (lf 1157522971104264218) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 882795691481808932) (lf 16711884953) (lf 16711884953)) (lf 114852675792889672658419772)) (node (node (lf 120409073885339) (lf 7600896323561772761134) (lf 120409073885339) (lf 120409073885339)) (node (lf 466993) (lf 1098986072023400516) (lf 466993) (lf 466993)) (node (lf 14967038159) (lf 1062977062656868390) (lf 14967038159) (lf 14967038159)) (lf 3391803)) (node (node (lf 57727112241189) (lf 7527172404258653405242) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 1098955282677284876) (lf 1679437) (lf 1679437)) (lf 68177036410924) (lf 9371720687753653223440)) (node (node (lf 3892756531) (lf 9371909876321398472788) (lf 3892756531) (lf 3892756531)) (node (lf 133605361377491) (lf 945866977925742614) (lf 133605361377491) (lf 133605361377491)) (lf 69827109511255) (lf 8043591149838238384156))) (node (node (node (lf 1302673) (lf 9371864816135868874792) (lf 1302673) (lf 1302673)) (node (lf 138001528610971) (lf 1157560354500165658) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733373595) (lf 7453367401470543560740) (lf 121510733373595) (lf 121510733373595)) (lf 115457138711704186634616894)) (node (node (lf 14832345243) (lf 9298086850338686091310) (lf 14832345243) (lf 14832345243)) (node (lf 2105521) (lf 1157554860700041298) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 8707773027779420438578) (lf 1810641) (lf 1810641)) (lf 3408225)) (node (node (lf 3892674570) (lf 8855419042361449857082) (lf 3892674570) (lf 3892674570)) (node (lf 112713566560397) (lf 9224281840953506480140) (lf 112713566560397) (lf 112713566560397)) (lf 8523751503) (lf 7896161305839299887120)) (node (node (lf 101716973740197) (lf 9372081028500401651824) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368595) (lf 7231862351899992031258) (lf 14564368595) (lf 14564368595)) (lf 135805189939383) (lf 9371900838335818137628))) (node (node (node (lf 14295670937) (lf 9297978762848117375020) (lf 14295670937) (lf 14295670937)) (node (lf 8389107741) (lf 107762944606246) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956382669815962) (lf 9076843009546522525732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105585)) (node (node (lf 14966579355) (lf 9372080992216517935150) (lf 14966579355) (lf 14966579355)) (node (lf 14228717765) (lf 1126035157578367094) (lf 14228717765) (lf 14228717765)) (node (lf 66528037642313) (lf 9002956971651933814852) (lf 66528037642313) (lf 66528037642313)) (lf 3375485)) (node (node (lf 846773498580074636) (lf 9150539933640156676168) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465227) (lf 801730896981164054) (lf 5436465227) (lf 5436465227)) (lf 1153054011328954544) (lf 9371729699350954491928)) (node (node (lf 30239992635415) (lf 1157532865769537548) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641470487) (lf 1125984577425555482) (lf 52232641470487) (lf 52232641470487)) (lf 136905775554777) (lf 8043591150937750011934)))) (node (node (node (node (lf 2751668241) (lf 9298113863140357341214) (lf 2751668241) (lf 2751668241)) (node (lf 8120639541) (lf 141302814277654) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 8707809043382299934746) (lf 8120901705) (lf 8120901705)) (lf 9372081034555501134010)) (node (node (lf 32437673631771) (lf 9372080991117006307372) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 1157554858552557618) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 1126007667169984550) (lf 8523604059) (lf 8523604059)) (lf 3522845)) (node (node (lf 99517413531813) (lf 9150512902146787754038) (lf 99517413531813) (lf 99517413531813)) (node (lf 50033081278475) (lf 7748371178268217606156) (lf 50033081278475) (lf 50033081278475)) (lf 16846266603) (lf 7895909104260166680592)) (node (node (lf 11879702697) (lf 9372081008709192351820) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 945853783786012694) (lf 16174948557) (lf 16174948557)) (lf 68177573347380) (lf 9371657643955939688476))) (node (node (node (lf 42334217707533) (lf 7600842277067709333544) (lf 42334217707533) (lf 42334217707533)) (node (lf 8254890043) (lf 1157536165243994138) (lf 8254890043) (lf 8254890043)) (node (lf 67626206978123) (lf 1062939679260983332) (lf 67626206978123) (lf 67626206978123)) (lf 139105067245805)) (node (node (lf 981886983952629915) (lf 9297996778346138517550) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564857) (lf 1157562556342026308) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 1126029657402867750) (lf 17114587295) (lf 17114587295)) (lf 3440961)) (node (node (lf 128104984289445) (lf 9298059835337991585850) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551710733) (lf 7453286323483111211020) (lf 59928551710733) (lf 59928551710733)) (lf 139104127639757) (lf 9371765723749927010320)) (node (node (lf 102266796671155) (lf 9372062998708729348180) (lf 102266796671155) (lf 102266796671155)) (node (lf 133055538446547) (lf 1107996566926999574) (lf 133055538446547) (lf 133055538446547)) (lf 69277286588502) (lf 7527109337371195686940))) (node (node (node (lf 1695903) (lf 9371900844932887904296) (lf 1695903) (lf 1695903)) (node (lf 9224227824150620029082) (lf 882795697723179044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003676356811) (lf 9002893903664964468772) (lf 138003676356811) (lf 138003676356811)) (lf 1153061709118619870)) (node (node (lf 14832345229) (lf 9371900848231422787630) (lf 14832345229) (lf 14832345229)) (node (lf 46734412161093) (lf 1157554862176436328) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105561) (lf 8560235103986494619698) (lf 2105561) (lf 2105561)) (lf 3514795)) (node (node (lf 7315234853) (lf 9150666026733141884986) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323589) (lf 9224470992137856385036) (lf 130306155323589) (lf 130306155323589)) (lf 8456634446) (lf 9371927853336512643088)) (node (node (lf 134702322573477) (lf 141302814277665) (lf 134702322573477) (lf 134702322573477)) (node (lf 14295916741) (lf 8707601877799440515098) (lf 14295916741) (lf 14295916741)) (lf 9150697582724241866934) (lf 9150566931048665137180))) (node (node (node (lf 14228553880) (lf 9371783753541599313964) (lf 14228553880) (lf 14228553880)) (node (lf 16980091067) (lf 111059332055078) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 9076897052742051069988) (lf 6241820749) (lf 6241820749)) (lf 3514795)) (node (node (lf 1318945) (lf 7527172400960118521908) (lf 1318945) (lf 1318945)) (node (lf 639048) (lf 801717702841516044) (lf 639048) (lf 639048)) (node (lf 65978214719560) (lf 9076861041537218084932) (lf 65978214719560) (lf 65978214719560)) (lf 3473789)) (node (node (lf 1433647) (lf 8855401035659521736776) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 1044925280483049494) (lf 778319) (lf 778319)) (lf 16443662547) (lf 9371846792941266337816)) (node (node (lf 93696104730989123407855638) (lf 1044923633632083980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907479) (lf 8560090975604278968346) (lf 65427317907479) (lf 65427317907479)) (lf 9445854496202495295672) (lf 9297978755151535980574)))) (node (node (node (node (lf 39584029343748) (lf 9371909846634584522782) (lf 39584029343748) (lf 39584029343748)) (node (lf 12416639157) (lf 738678859909857306) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 8707908122574102265882) (lf 14564384969) (lf 14564384969)) (lf 9372076526007534436538)) (node (node (lf 50031738724379) (lf 6863008546213539004462) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 909834887673495620) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 1098989367538040870) (lf 6376054815) (lf 6376054815)) (lf 3473695)) (node (node (lf 12081004709) (lf 9371900852629469298742) (lf 12081004709) (lf 12081004709)) (node (lf 120410416455883) (lf 9076536751577721241612) (lf 120410416455883) (lf 120410416455883)) (lf 1941613) (lf 9371648630159615164432)) (node (node (lf 11879653521) (lf 9150666037728258162766) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 1125997771565187094) (lf 1728595) (lf 1728595)) (lf 136905641074869) (lf 7527046286976412385308))) (node (node (node (lf 112710479126669) (lf 9371729708147047514152) (lf 112710479126669) (lf 112710479126669)) (node (lf 8254873651) (lf 1157540563290570778) (lf 8254873651) (lf 8254873651)) (node (lf 67626072694859) (lf 7231925407792333471780) (lf 67626072694859) (lf 67626072694859)) (lf 9445872513900345000124)) (node (node (lf 51129237069837) (lf 9150485876150976970798) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548473) (lf 1062960573539254346) (lf 1548473) (lf 1548473)) (node (lf 729169) (lf 7453367409167124955186) (lf 729169) (lf 729169)) (lf 3547567)) (node (node (lf 127555698237604) (lf 8043708259921224646714) (lf 127555698237604) (lf 127555698237604)) (node (lf 100344237589254090412032012) (lf 9076599801972504543244) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104396091565) (lf 8043618164838932889616)) (node (node (lf 133053390700723) (lf 9372081014206750490710) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327672045651) (lf 1108000964973576214) (lf 64327672045651) (lf 64327672045651)) (lf 140204444672215) (lf 8043681221830785957916))) (node (node (node (lf 5436219409) (lf 9372026945722454507560) (lf 5436219409) (lf 5436219409)) (node (lf 4094124085) (lf 1062939682818326564) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 8560199067492894195748) (lf 120410684874907) (lf 120410684874907)) (lf 2105473)) (node (node (lf 52228882915351) (lf 8855419035764380090414) (lf 52228882915351) (lf 52228882915351)) (node (lf 378344154973380612) (lf 1157562558757945448) (lf 378344154973380612) (lf 378344154973380612)) (node (lf 9445732885817342951584) (lf 9224317890641246437426) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457393)) (node (node (lf 90673421238059478307602444) (lf 9372062984415078187066) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 882790193923571734) (lf 121509793800333) (lf 121509793800333)) (lf 7584194665) (lf 5829873772398985314328)) (node (node (lf 16443187381) (lf 725164211797442572) (lf 16443187381) (lf 16443187381)) (node (lf 16443449557) (lf 801725399423041562) (lf 16443449557) (lf 16443449557)) (lf 66528440393833) (lf 9372062967922403770396))) (node (node (node (lf 47830836387863) (lf 9150485875051465343020) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 141301337702438) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 945853783786012710) (lf 6241755165) (lf 6241755165)) (lf 3408145)) (node (node (lf 270353) (lf 9371900851529957670964) (lf 270353) (lf 270353)) (node (lf 7047028805) (lf 1098955282677153804) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803303) (lf 9076743951245441122378) (lf 136905372803303) (lf 136905372803303)) (lf 3383707)) (node (node (lf 516143) (lf 9372026963314640552008) (lf 516143) (lf 516143)) (node (lf 1712209) (lf 1125990074983677974) (lf 1712209) (lf 1712209)) (lf 16577880243) (lf 9372026936926361485336)) (node (node (lf 104465954169010) (lf 1157560353560641548) (lf 104465954169010) (lf 104465954169010)) (node (lf 1108007568621101266) (lf 7453367395972985421850) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 68727731871803) (lf 9297996769550045495326))))) (node (node (node (node (node (lf 106501) (lf 9371846796239801221150) (lf 106501) (lf 106501)) (node (lf 135252682399922) (lf 90170758299670) (lf 135252682399922) (lf 135252682399922)) (node (lf 135254830145746) (lf 9076680874462378754074) (lf 135254830145746) (lf 135254830145746)) (lf 69277487677498)) (node (node (lf 1253401) (lf 9298086849239174463532) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 141304022384678) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 1125997771565187110) (lf 14832804045) (lf 14832804045)) (lf 3424537)) (node (node (lf 1351717) (lf 8043618185729653817398) (lf 1351717) (lf 1351717)) (node (lf 1044953874766045380) (lf 7231817308207136849932) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 132506789159081) (lf 9224435001823744327762) (lf 132506789159081) (lf 132506789159081)) (lf 6862873421732043227152)) (node (node (lf 7583703087) (lf 7896161338824648720460) (lf 7583703087) (lf 7583703087)) (node (lf 5436448785) (lf 127550328455190) (lf 5436448785) (lf 5436448785)) (lf 2007157) (lf 6862900449926877265948))) (node (node (node (lf 221195) (lf 9298239963929923944478) (lf 221195) (lf 221195)) (node (lf 12416622745) (lf 801725399423000602) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 9224470999834437779482) (lf 14564368537) (lf 14564368537)) (lf 68727329366109)) (node (node (lf 405355854179819530) (lf 9297978763947629002798) (lf 405355854179819530) (lf 405355854179819530)) (node (lf 499761) (lf 1157552660737228868) (lf 499761) (lf 499761)) (node (lf 14967070927) (lf 1098993765584617510) (lf 14967070927) (lf 14967070927)) (lf 3424565)) (node (node (lf 3624255527) (lf 9298276005921082507318) (lf 3624255527) (lf 3624255527)) (node (lf 128656686547147) (lf 945832893064986636) (lf 128656686547147) (lf 128656686547147)) (lf 68177238007884) (lf 7527046280379342618640)) (node (node (lf 31889461510195) (lf 8043744303011894837332) (lf 31889461510195) (lf 31889461510195)) (node (lf 6040502355) (lf 1098986069003108374) (lf 6040502355) (lf 6040502355)) (lf 1135041812513849524) (lf 7895990175650529263644))) (node (node (node (lf 112161729937549) (lf 7527172394363048755240) (lf 112161729937549) (lf 112161729937549)) (node (lf 138001394393243) (lf 1098966830100152346) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357961242) (lf 9002812838871671652388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8523833439)) (node (node (lf 10478164998020239958028) (lf 8043708253324154880046) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515681) (lf 1126010968322555978) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 9224254840246463135794) (lf 2105567) (lf 2105567)) (lf 3359067)) (node (node (lf 3959808011) (lf 8043735281518988918842) (lf 3959808011) (lf 3959808011)) (node (lf 114912724082829) (lf 9224254819355742208012) (lf 114912724082829) (lf 114912724082829)) (lf 1080994218401956012) (lf 9371846788543219826704)) (node (node (lf 11363464596172608782372) (lf 9372081016405773746266) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12544308438262711230546) (lf 1126034055449444374) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 135805995245751) (lf 9298086840443081441308))) (node (node (node (lf 936845490254913676) (lf 8855220876281263800364) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8389107765) (lf 1157562554194542628) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 9076743930354720194596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105599)) (node (node (lf 10551960982613844549658) (lf 9372026949020989390894) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 116561924391109) (lf 1157562559026380908) (lf 116561924391109) (lf 116561924391109)) (node (lf 16577798375) (lf 9224281871739832057924) (lf 16577798375) (lf 16577798375)) (lf 3449251)) (node (node (lf 130304812884133) (lf 9150512912042392404040) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 1107970178647539734) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057856721) (lf 9297870665461944008728)) (node (node (lf 1499191) (lf 801729253753634828) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1062934181702844442) (lf 1761367) (lf 1761367)) (lf 113643749955258445145505848) (lf 6862972508620426952734)))) (node (node (node (node (lf 4630618117) (lf 9298086841542593069086) (lf 4630618117) (lf 4630618117)) (node (lf 8120639543) (lf 141299189956630) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 9002920919765170602010) (lf 5973385289) (lf 5973385289)) (lf 140204578660539)) (node (node (lf 118759605141657) (lf 9298239971626505338924) (lf 118759605141657) (lf 118759605141657)) (node (lf 4228243487) (lf 945853786940391474) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 1062957271447273510) (lf 16980353181) (lf 16980353181)) (lf 3440925)) (node (node (lf 24191940468740) (lf 9371864823832450269238) (lf 24191940468740) (lf 24191940468740)) (node (lf 1663051) (lf 6567779557548658819084) (lf 1663051) (lf 1663051)) (node (lf 1080992019110232232) (lf 9224480052113669275756) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 6715317483540607893520)) (node (node (lf 7583703081) (lf 9371927886321861476428) (lf 7583703081) (lf 7583703081)) (node (lf 14027448521) (lf 137447141064726) (lf 14027448521) (lf 14027448521)) (lf 68727329169461) (lf 8043492070646436053020))) (node (node (node (lf 42334217674763) (lf 9372080983420424912926) (lf 42334217674763) (lf 42334217674763)) (node (lf 16711622809) (lf 882794047985975322) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 909817289648685092) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700)) (node (node (lf 120409073901723) (lf 8043618181331607306286) (lf 120409073901723) (lf 120409073901723)) (node (lf 401441) (lf 1157559257807093828) (lf 401441) (lf 401441)) (node (lf 17114587351) (lf 1126027458379579430) (lf 17114587351) (lf 17114587351)) (lf 3522875)) (node (node (lf 3288670247) (lf 8043681238323460374586) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921925) (lf 1107962482066243596) (lf 44535388921925) (lf 44535388921925)) (lf 139104396091627) (lf 9371729694952907980816)) (node (node (lf 102816619602099) (lf 9371927890719907987540) (lf 102816619602099) (lf 102816619602099)) (node (lf 119861130461395) (lf 1044946171204288534) (lf 119861130461395) (lf 119861130461395)) (lf 69827109511223) (lf 7822239228152575868956))) (node (node (node (lf 1433745) (lf 8855364989270316662824) (lf 1433745) (lf 1433745)) (node (lf 138001260109979) (lf 1125988427864424474) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139035) (lf 7748515306650433257508) (lf 138003542139035) (lf 138003542139035)) (lf 140204578889951)) (node (node (lf 103914386186381) (lf 9371873826633658515502) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105505) (lf 1157559258746617938) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 9002920932959310135346) (lf 2105565) (lf 2105565)) (lf 3440993)) (node (node (lf 3892690954) (lf 9150566947541339553850) (lf 3892690954) (lf 3892690954)) (node (lf 130306960629963) (lf 8560235083095773691916) (lf 130306960629963) (lf 130306960629963)) (lf 8523751471) (lf 9371900831738748370960)) (node (node (lf 12416622771) (lf 9372081032898448162936) (lf 12416622771) (lf 12416622771)) (node (lf 121510330785989) (lf 7453223280784909303834) (lf 121510330785989) (lf 121510330785989)) (lf 9372063017957968363734) (lf 8855401011470265925660))) (node (node (node (lf 14295670941) (lf 9371765739143089799212) (lf 14295670941) (lf 14295670941)) (node (lf 12685107381) (lf 141300398063654) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 9224416962136467374116) (lf 6241869909) (lf 6241869909)) (lf 3416479)) (node (node (lf 122608365592731) (lf 9371765743541136310324) (lf 122608365592731) (lf 122608365592731)) (node (lf 14228750533) (lf 1157562559697469558) (lf 14228750533) (lf 14228750533)) (node (lf 66528037642281) (lf 9076743947946906239044) (lf 66528037642281) (lf 66528037642281)) (lf 3391869)) (node (node (lf 1062952877965025444) (lf 9298113886230101524552) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 663631) (lf 882795691481792534) (lf 663631) (lf 663631)) (lf 9445818463007429755056) (lf 9371765728147973521432)) (node (node (lf 65424633258023) (lf 909815644810723340) (lf 65424633258023) (lf 65424633258023)) (node (lf 7986667603) (lf 7231925402294775332890) (lf 7986667603) (lf 7986667603)) (lf 136905641238745) (lf 7379517371482252951582)))) (node (node (node (node (lf 4899151889) (lf 8043744273325080887326) (lf 4899151889) (lf 4899151889)) (node (lf 3825541145) (lf 141303619682326) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 9002956948562189631514) (lf 5973286937) (lf 5973286937)) (lf 9372081034555501002938)) (node (node (lf 50029859676187) (lf 7822230230848925761582) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 1157559256599134258) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 945866977925742630) (lf 6376087583) (lf 6376087583)) (lf 3359007)) (node (node (lf 98967590600869) (lf 9298086854736732602422) (lf 98967590600869) (lf 98967590600869)) (node (lf 42886054371338) (lf 8560027917512914272268) (lf 42886054371338) (lf 42886054371338)) (lf 15906726091) (lf 8043483056850111528976)) (node (node (lf 11879686313) (lf 9150548944137946316878) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 1044932977064558614) (lf 14027432081) (lf 14027432081)) (lf 139104664576181) (lf 8043537106642709839900))) (node (node (node (lf 42334217805837) (lf 7895990182247599030312) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341787) (lf 945840589646340122) (lf 4228341787) (lf 4228341787)) (node (lf 52232909905995) (lf 1098968476816818212) (lf 52232909905995) (lf 52232909905995)) (lf 139105067245757)) (node (node (lf 119859250954395) (lf 9371783754641110941742) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564849) (lf 945866983227408458) (lf 1564849) (lf 1564849)) (node (lf 778333) (lf 1108019656671526950) (lf 778333) (lf 778333)) (lf 3473729)) (node (node (lf 128105521160357) (lf 9371846811632964010042) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162629) (lf 7748434228663000907788) (lf 59928820162629) (lf 59928820162629)) (lf 139104127639725) (lf 7379535378184181071888)) (node (node (lf 1089973376620331187) (lf 9150666042126304673878) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1744981) (lf 1126010965704917014) (lf 1744981) (lf 1744981)) (lf 65978684325942) (lf 8043618171436002656284))) (node (node (node (lf 113261375897744) (lf 8855401018067335692328) (lf 113261375897744) (lf 113261375897744)) (node (lf 1126004373065261210) (lf 909817295487451172) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245001371) (lf 9076680879959936892964) (lf 122610245001371) (lf 122610245001371)) (lf 9445881521099733975230)) (node (node (lf 8117414157133615939724) (lf 8855401021365870575662) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734143692805) (lf 1157559260223012968) (lf 46734143692805) (lf 46734143692805)) (node (lf 1777825) (lf 8707809056576439468082) (lf 1777825) (lf 1777825)) (lf 3539297)) (node (node (lf 7315365933) (lf 9298239979323086733370) (lf 7315365933) (lf 7315365933)) (node (lf 114912724033677) (lf 738675003700232214) (lf 114912724033677) (lf 114912724033677)) (lf 7516831790) (lf 9372026932528314974224)) (node (node (lf 16443154611) (lf 141303082745889) (lf 16443154611) (lf 16443154611)) (node (lf 16443416787) (lf 9002749782979330211866) (lf 16443416787) (lf 16443416787)) (lf 9372063017957162926262) (lf 9298140883638609985564))) (node (node (node (lf 14228553884) (lf 7527172396562072010796) (lf 14228553884) (lf 14228553884)) (node (lf 12685058221) (lf 141300800765990) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 9224480012531250675748) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 270367) (lf 9371846808334429126708) (lf 270367) (lf 270367)) (node (lf 704584) (lf 882782497342144524) (lf 704584) (lf 704584)) (node (lf 65978214719528) (lf 9224471022924181962820) (lf 65978214719528) (lf 65978214719528)) (lf 3506557)) (node (node (lf 3288719399) (lf 9298122893429356281928) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 1062939679260966934) (lf 14027448523) (lf 14027448523)) (lf 16443662515) (lf 9371864807339775852568)) (node (node (lf 93696104730989123407757334) (lf 1157554856002420748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986667543) (lf 9002812833374113513498) (lf 7986667543) (lf 7986667543)) (lf 2056315) (lf 9371765731446508404766)))) (node (node (node (node (lf 39585103151108) (lf 8855419026968287068190) (lf 39585103151108) (lf 39585103151108)) (node (lf 12416639145) (lf 84664945745946) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 9003056027753991962650) (lf 16711885015) (lf 16711885015)) (lf 2072701)) (node (node (lf 32437673615371) (lf 7600878309163263246382) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819226783) (lf 1157536168062566468) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 1107996566926999590) (lf 8523604047) (lf 8523604047)) (lf 3490079)) (node (node (lf 30239724216359) (lf 8855401025763917086774) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509478091) (lf 9224110704167666089996) (lf 129206509478091) (lf 129206509478091)) (lf 68727060930637) (lf 6862900443329807499280)) (node (node (lf 16174686377) (lf 9298239990318203011150) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 909834881834975254) (lf 50033618231379) (lf 50033618231379)) (lf 139104664330421) (lf 8043555121041219354652))) (node (node (node (lf 112711552868493) (lf 9371765736944066543656) (lf 112711552868493) (lf 112711552868493)) (node (lf 67623924949019) (lf 1044923634571608090) (lf 67623924949019) (lf 67623924949019)) (node (lf 50033349713947) (lf 7453286336677250744356) (lf 50033349713947) (lf 50033349713947)) (lf 9445872513899808129212)) (node (node (lf 10478020867438799962124) (lf 9371846805035894243374) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1548465) (lf 1157554860163170378) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 7748515314347014651954) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391821)) (node (node (lf 127555698294953) (lf 8855364999165921312826) (lf 127555698294953) (lf 127555698294953)) (node (lf 100344827939109294114947084) (lf 9224173754562449391628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057627309) (lf 8855274904083629555728)) (node (node (lf 1482805) (lf 9298239996915272777818) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 1126015363751493654) (lf 64327135158341) (lf 64327135158341)) (lf 140204444672183) (lf 9371846795140289593372))) (node (node (node (lf 10035389090458612408332) (lf 9372062974519473537064) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4094124077) (lf 1157554857613033508) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855771) (lf 9076707901557701165092) (lf 138003407855771) (lf 138003407855771)) (lf 1056895)) (node (node (lf 52231030431771) (lf 9298140893534214635566) (lf 52231030431771) (lf 52231030431771)) (node (lf 41786274258948) (lf 1157559260491448428) (lf 41786274258948) (lf 41786274258948)) (node (lf 1925351) (lf 9224434984231558283314) (lf 1925351) (lf 1925351)) (lf 3482023)) (node (node (lf 97318390243469) (lf 8855355999663247949896) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 909811792090447894) (lf 130305886822541) (lf 130305886822541)) (lf 7584194641) (lf 6862891440528599253016)) (node (node (lf 12685058213) (lf 1157509776025010188) (lf 12685058213) (lf 12685058213)) (node (lf 14832804037) (lf 882790193923670042) (lf 14832804037) (lf 14832804037)) (lf 66528440393817) (lf 9372080982320913285148))) (node (node (node (lf 47832447000599) (lf 9371846803936382615596) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091053) (lf 141302814277670) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1044932977064558630) (lf 8389369885) (lf 8389369885)) (lf 3440913)) (node (node (lf 1319071) (lf 9371927873127721943092) (lf 1319071) (lf 1319071)) (node (lf 598085) (lf 1107962482066112524) (lf 598085) (lf 598085)) (node (lf 136904835915977) (lf 9224416983027188301898) (lf 136904835915977) (lf 136904835915977)) (lf 3408255)) (node (node (lf 12752126127) (lf 9372062992111659581512) (lf 12752126127) (lf 12752126127)) (node (lf 5436465229) (lf 97859890626582) (lf 5436465229) (lf 5436465229)) (lf 16846315731) (lf 9372062965723380514840)) (node (node (lf 1107989974287311026) (lf 1125988426924900364) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122060287959250) (lf 7748515301152875118618) (lf 122060287959250) (lf 122060287959250)) (lf 69827243499579) (lf 9371783745845017919518))))) (node (node (node (node (node (lf 303109) (lf 8043699237328807100446) (lf 303109) (lf 303109)) (node (lf 3825655861) (lf 90168610816022) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 9224254827052323602458) (lf 5973401685) (lf 5973401685)) (lf 140204713140467)) (node (node (lf 5972893719) (lf 9371873825534146887724) (lf 5972893719) (lf 5972893719)) (node (lf 4228309039) (lf 882803394304573490) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 909834881834975270) (lf 16980353237) (lf 16980353237)) (lf 3490073)) (node (node (lf 29139809902597) (lf 9371783759039157452854) (lf 29139809902597) (lf 29139809902597)) (node (lf 118761216090308) (lf 7748326142271943819276) (lf 118761216090308) (lf 118761216090308)) (node (lf 136904835670185) (lf 9076897078030818508882) (lf 136904835670185) (lf 136904835670185)) (lf 5829873768000938803216)) (node (node (lf 3288702993) (lf 9371900864724097204300) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 129749620146198) (lf 7583965257) (lf 7583965257)) (lf 68727597867093) (lf 7600770212876601507868))) (node (node (node (lf 5033385995) (lf 9372026940224896368670) (lf 5033385995) (lf 5033385995)) (node (lf 16711622837) (lf 801729254693158938) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 9224480007033692536858) (lf 16711885001) (lf 16711885001)) (lf 68727329366077)) (node (node (lf 102815008792731) (lf 9371765740242601426990) (lf 102815008792731) (lf 102815008792731)) (node (lf 499745) (lf 1062957275004371012) (lf 499745) (lf 499745)) (node (lf 17114587355) (lf 1108000964973576230) (lf 17114587355) (lf 17114587355)) (lf 3359031)) (node (node (lf 1384489) (lf 9372062982216054931510) (lf 1384489) (lf 1384489)) (node (lf 128657491853515) (lf 1044912086343532556) (lf 128657491853515) (lf 128657491853515)) (lf 68177238007852) (lf 8043555114444149587984)) (node (node (lf 3624304691) (lf 9150548947436481200212) (lf 3624304691) (lf 3624304691)) (node (lf 120410953392339) (lf 1107993268392067094) (lf 120410953392339) (lf 120410953392339)) (lf 1135043461982617780) (lf 8043564128240474112028))) (node (node (node (lf 112161730035853) (lf 7600959370658021179432) (lf 112161730035853) (lf 112161730035853)) (node (lf 105015911276699) (lf 1157559254988521498) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 9076599815166644076580) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8523833407)) (node (node (lf 10537361549) (lf 8855364992568851546158) (lf 10537361549) (lf 10537361549)) (node (lf 2105529) (lf 1157562556744679498) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 7748542335944778924082) (lf 1826977) (lf 1826977)) (lf 3539291)) (node (node (lf 3892690988) (lf 9371900854828492554298) (lf 3892690988) (lf 3892690988)) (node (lf 121509793849541) (lf 9002920912068589207564) (lf 121509793849541) (lf 121509793849541)) (lf 1135037413930401964) (lf 9371864802941729341456)) (node (node (lf 11363716799950966136882) (lf 9298276037806919712880) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544308438262711230532) (lf 738675003834531866) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 140204310323383) (lf 7896161312436369653788))) (node (node (node (lf 12147990681) (lf 9297942734051098345516) (lf 12147990681) (lf 12147990681)) (node (lf 4094009373) (lf 97865192325158) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 9224317882944665042980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105597)) (node (node (lf 10551960982613844549654) (lf 9298276001523035996206) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 116561924391109) (lf 1157560360539963508) (lf 116561924391109) (lf 116561924391109)) (node (lf 16510681319) (lf 8560235113882099269700) (lf 16510681319) (lf 16510681319)) (lf 3506553)) (node (node (lf 130303739076749) (lf 9371873840927309676616) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1125984577425457174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057856689) (lf 9371702677753190219800)) (node (node (lf 31339772796967) (lf 1157522970164740108) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587159) (lf 1098962979258679322) (lf 48934106587159) (lf 48934106587159)) (lf 113643749955257345633878072) (lf 7600842271570151194654)))) (node (node (node (node (lf 4630814725) (lf 7896161313535881281566) (lf 4630814725) (lf 4630814725)) (node (lf 3825639465) (lf 107762944606230) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 9076707896060143026202) (lf 8120901717) (lf 8120901717)) (lf 138005018534075)) (node (node (lf 1269787) (lf 9372026947921477763116) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 1157540564901183538) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 1098986069003108390) (lf 6376087639) (lf 6376087639)) (lf 3473693)) (node (node (lf 28589986979844) (lf 7896134305132256542774) (lf 28589986979844) (lf 28589986979844)) (node (lf 50033081294923) (lf 7231862344203410636812) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117020816129196200) (lf 9224480056511715786868) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 6862891436130552741904)) (node (node (lf 7583703057) (lf 9372026965513663807564) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 882803388063301654) (lf 16174948559) (lf 16174948559)) (lf 68177774944340) (lf 8855148809891132719132))) (node (node (node (lf 24740957921293) (lf 6862972514117985091624) (lf 24740957921293) (lf 24740957921293)) (node (lf 1531963) (lf 1157532866709061658) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 945846087204519972) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672121417788)) (node (node (lf 102265185861787) (lf 8855274920576303972398) (lf 102265185861787) (lf 102265185861787)) (node (lf 96718788214909369626001440) (lf 1157560357318737988) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 1099008059235991590) (lf 14967038111) (lf 14967038111)) (lf 3375425)) (node (node (lf 7046766631) (lf 8855337977568157040698) (lf 7046766631) (lf 7046766631)) (node (lf 59928551710789) (lf 1125976880844161036) (lf 59928551710789) (lf 59928551710789)) (lf 132507057873101) (lf 6862999522521609830416)) (node (node (lf 133602945179827) (lf 9298239993616737894484) (lf 133602945179827) (lf 133602945179827)) (node (lf 133055269994707) (lf 1062960569982205974) (lf 133055269994707) (lf 133055269994707)) (lf 66528440148023) (lf 8043600157037493141532))) (node (node (node (lf 1695889) (lf 9150512894450206359592) (lf 1695889) (lf 1695889)) (node (lf 855787295844221082) (lf 1157562553523453978) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066955) (lf 8560172045895129923620) (lf 122610245066955) (lf 122610245066955)) (lf 140204578889919)) (node (node (lf 121506572230797) (lf 9150539919346505515054) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445588753034933305504) (lf 1157560358258262098) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 9076707909254282559538) (lf 1810593) (lf 1810593)) (lf 3473761)) (node (node (lf 1417261) (lf 9298140900131284402234) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 8707809035685718540300) (lf 121509793849485) (lf 121509793849485)) (lf 7583948847) (lf 8855419019271705673744)) (node (node (lf 12685058227) (lf 88520082333708) (lf 12685058227) (lf 12685058227)) (node (lf 14832804051) (lf 7748371185964799000602) (lf 14832804051) (lf 14832804051)) (lf 9372063017957968363702) (lf 9298122869240100470812))) (node (node (node (lf 12080873624) (lf 7527109346167288709164) (lf 12080873624) (lf 12080873624)) (node (lf 12685107373) (lf 111055640772641) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 9076861023945032040484) (lf 8389369947) (lf 8389369947)) (lf 3449251)) (node (node (lf 14966841503) (lf 8043618184630142189620) (lf 14966841503) (lf 14966841503)) (node (lf 5839118409) (lf 738667307118805004) (lf 5839118409) (lf 5839118409)) (node (lf 62129453998121) (lf 9224317900536851087428) (lf 62129453998121) (lf 62129453998121)) (lf 3416479)) (node (node (lf 1062952877965025420) (lf 9371900862525073948744) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989323) (lf 909817289648668694) (lf 6375989323) (lf 6375989323)) (lf 16577896691) (lf 8043618169236979400728)) (node (node (lf 65424633258007) (lf 945844441829752844) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839151127) (lf 7453286331179692605466) (lf 5839151127) (lf 5839151127)) (lf 9445854497302812229816) (lf 7600878300367170224158)))) (node (node (node (node (lf 4899282961) (lf 8855401012569777553438) (lf 4899282961) (lf 4899282961)) (node (lf 8120639529) (lf 141303753916438) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 9076743924857162055706) (lf 8120901657) (lf 8120901657)) (lf 9372081034554964132026)) (node (node (lf 32437539397643) (lf 9297969756748374245422) (lf 32437539397643) (lf 32437539397643)) (node (lf 17114325179) (lf 1157560356110778418) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 1044946171204288550) (lf 6376054863) (lf 6376054863)) (lf 3408159)) (node (node (lf 11544101029) (lf 9371873831031705026614) (lf 11544101029) (lf 11544101029)) (node (lf 49483124137994) (lf 8707601870102859120652) (lf 49483124137994) (lf 49483124137994)) (lf 16846250187) (lf 8855139796094808195088)) (node (node (lf 11879686289) (lf 9371909873022863589454) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 1062947375842476054) (lf 16174948553) (lf 16174948553)) (lf 139104933028053) (lf 9371702679952213475356))) (node (node (node (lf 2804103272981491433476) (lf 8855220874082240544808) (lf 2804103272981491433476) (lf 2804103272981491433476)) (node (lf 8254906427) (lf 945844442769276954) (lf 8254906427) (lf 8254906427)) (node (lf 67626341195859) (lf 1107975676205776932) (lf 67626341195859) (lf 67626341195859)) (lf 139105067180253)) (node (node (lf 119859250970779) (lf 7600959373956556062766) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564833) (lf 1157540566511796298) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 1126034055449444390) (lf 778329) (lf 778329)) (lf 3506497)) (node (node (lf 101166882300068) (lf 8043699252721969889338) (lf 101166882300068) (lf 101166882300068)) (node (lf 59928551661581) (lf 8707664920497642422284) (lf 59928551661581) (lf 59928551661581)) (lf 130307900154029) (lf 7527109330774125920272)) (node (node (lf 133053122248883) (lf 9372026971011221946454) (lf 133053122248883) (lf 133053122248883)) (node (lf 48933972369477) (lf 1062964968028782614) (lf 48933972369477) (lf 48933972369477)) (lf 69277219209270) (lf 9297996768450533867548))) (node (node (node (lf 1187857) (lf 9298140890235679752232) (lf 1187857) (lf 1187857)) (node (lf 1126003273486450842) (lf 1157536165915082788) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003676356763) (lf 9224254832549881741348) (lf 138003676356763) (lf 138003676356763)) (lf 1153061709118423230)) (node (node (lf 1302559) (lf 9150548926545760272430) (lf 1302559) (lf 1302559)) (node (lf 46734412128261) (lf 1157560359734657128) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105553) (lf 9002956961756329164850) (lf 2105553) (lf 2105553)) (lf 3408241)) (node (node (lf 7315234829) (lf 9372026955618059157562) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323533) (lf 84664945688598) (lf 130306155323533) (lf 130306155323533)) (lf 8456355886) (lf 9372062961325334003728)) (node (node (lf 12416622757) (lf 141303753916449) (lf 12416622757) (lf 12416622757)) (node (lf 134704738771141) (lf 9076536759274302636058) (lf 134704738771141) (lf 134704738771141)) (lf 9372058511608756486326) (lf 9371927859933582409756))) (node (node (node (lf 116560313417880) (lf 7896107278036934131756) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685058205) (lf 115454224154657) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 882803388063301670) (lf 6241820701) (lf 6241820701)) (lf 3383707)) (node (node (lf 270365) (lf 9371864822732938641460) (lf 270365) (lf 270365)) (node (lf 704590) (lf 909804095509020684) (lf 704590) (lf 704590)) (node (lf 61579698176040) (lf 9224480030123436720196) (lf 61579698176040) (lf 61579698176040)) (lf 3539325)) (node (node (lf 3288719399) (lf 9371909869724328706120) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1098968476816801814) (lf 14966972619) (lf 14966972619)) (lf 16846348531) (lf 7896161310237346398232)) (node (node (lf 135802102669491) (lf 1157559254048997388) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 9076599809669085937690) (lf 135804250415315) (lf 135804250415315)) (lf 69827377979483) (lf 8043618172535514284062)))) (node (node (node (node (lf 1812045835) (lf 9150566932148176764958) (lf 1812045835) (lf 1812045835)) (node (lf 12416639129) (lf 88521021112346) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 9076861018447473901594) (lf 14564384921) (lf 14564384921)) (lf 68727732084845)) (node (node (lf 50029859659787) (lf 7896026214343152943150) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325151) (lf 945863679390810145) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 1126010965704917030) (lf 6375989279) (lf 6375989279)) (lf 3522847)) (node (node (lf 29689901285415) (lf 9371909859828724056118) (lf 29689901285415) (lf 29689901285415)) (node (lf 129207314784459) (lf 801717702841647116) (lf 129207314784459) (lf 129207314784459)) (lf 68727060930605) (lf 8043492064049366286352)) (node (node (lf 16174686353) (lf 9372026966613175435342) (lf 16174686353) (lf 16174686353)) (node (lf 49483795300435) (lf 945863679390810134) (lf 49483795300435) (lf 49483795300435)) (lf 1135043461982863572) (lf 9297933718055750565916))) (node (node (node (lf 112711552966797) (lf 8043618178033072422952) (lf 112711552966797) (lf 112711552966797)) (node (lf 8254873627) (lf 1157552657918656538) (lf 8254873627) (lf 8254873627)) (node (lf 67626072694811) (lf 7748434241857140441124) (lf 67626072694811) (lf 67626072694811)) (lf 9445872510601273245884)) (node (node (lf 10478164982626875817996) (lf 9298077843139431333934) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1548449) (lf 1098989370558283850) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 8707746006181656166450) (lf 1827037) (lf 1827037)) (lf 3457357)) (node (node (lf 1044936280432255140) (lf 9298086856935755857978) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 100344827939109294114897932) (lf 7453367388276404027404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104127393965) (lf 9297996761853464100880)) (node (node (lf 33538661834789) (lf 9372026973210245202010) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327403610181) (lf 1126027458379579414) (lf 64327403610181) (lf 64327403610181)) (lf 136905775440087) (lf 8043699236229295472668))) (node (node (node (lf 11879456909) (lf 9372080988917983051816) (lf 11879456909) (lf 11879456909)) (node (lf 4094124061) (lf 1157559255659610148) (lf 4094124061) (lf 4094124061)) (node (lf 138003407790235) (lf 9224281854147646013476) (lf 138003407790235) (lf 138003407790235)) (lf 1056893)) (node (node (lf 52231030431767) (lf 9371927869829187059758) (lf 52231030431767) (lf 52231030431767)) (node (lf 46184320770052) (lf 1108015261510713452) (lf 46184320770052) (lf 46184320770052)) (node (lf 1990887) (lf 9224471013028577312818) (lf 1990887) (lf 1990887)) (lf 3506545)) (node (node (lf 130304007577765) (lf 9150503904843137646664) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 945840589646282774) (lf 130306960629901) (lf 130306960629901)) (lf 7584194609) (lf 8043483061248158040088)) (node (node (lf 16443220149) (lf 738678858970333196) (lf 16443220149) (lf 16443220149)) (node (lf 16443482325) (lf 909811792090546202) (lf 16443482325) (lf 16443482325)) (lf 66528440393785) (lf 8043537107742221467678))) (node (node (node (lf 47832447049751) (lf 8043699245025388494892) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091037) (lf 141303082745894) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 1062947375842476070) (lf 14832853205) (lf 14832853205)) (lf 3457297)) (node (node (lf 1319069) (lf 9298239976024551850036) (lf 1319069) (lf 1319069)) (node (lf 860233) (lf 1125976880844029964) (lf 860233) (lf 860233)) (node (lf 128108608430249) (lf 9224434997425697816650) (lf 128108608430249) (lf 128108608430249)) (lf 3506559)) (node (node (lf 3288719405) (lf 9372081006510169096264) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 107756703236118) (lf 5436465225) (lf 5436465225)) (lf 16846315699) (lf 9372080980121890029592)) (node (node (lf 1107989974287311026) (lf 1157562552583929868) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1108007568621101266) (lf 8560172040397571784730) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 69277555056730) (lf 7896107270340352737310))))))
set_option maxRecDepth 524288 in
private def p26202 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ac49185491bfa0cac1ae8ad509d6297a6f8c51509c219ac334866709ae133416582c102d615241b18df107c2167a6f8cdf71be1245e28984e10cd2199c26982c705820ae448b859f03c606ec12a80c71c03363c03849178a26145433386651252133426282c1057201ac036876d0f62245c12a8467120e248404d85fb149d37de28984e10cca19a449386671252135c16682cb058e0b0415c85870b12246c476806b00da078c0dd876d04aa245c6fb8065027e1ccc009883c922f19943348927082e03e433389290f6211f4135808f01821a2c33686cb0cd6248c32d8e010a6e24340218383097a013c0258917093e1fd2700c66b0cce199426b84d305960b1c2a48dfd06ba0c2c09f890b003220f2350c5130056146c3328669124e19ac491866712520b0415c810502ce21b408d818904d2056c0e886a104a219c4483868f1bfe161c48d806b00da1db43d880f908fa03126ffcae904762a526fecdf7005613a43328669124e199c494866b0cb621b42a1854904d21374270832b06ba142417c8df914be167c2d0806b00da1db43d880f90432105c23e85e7018a36243704a5f955a297c6fdc00f05b937e63328669124e199c49484d30b0e379448d4df78cca19a44938667125219ac26b84cd05960b040b585430a92137427085150a120d8c171859f1236161c6f84df593ea054452e4df3914e153c48b4df193ee199416582c114be05ac0a8886c9bdf15fc12681ba9bdb05e453f4a8b8aea2a2a6f5c6650962136a6f4c287040e0aba6f3c195022604da247c6610812123c25e4d9f9b3e1aca6f2c3911ba9378e43d80c49bc312f432586f90d91377e35181c89bbb0f840394ddb9b9a118a6ecc57f036d375e2b884e29bab0b8c1834dd383de06aa6e8c2e3090a0d8a2b6c66b0ad91ac635882ae9b9f156c2aa4dcd875a0ebc2be84669b97044c09f45d58ade173a2e8c5d109be17526e4c1fb0406371e2bd81b89b8719d436a4d9f8cde1b8a43dc4bd0d161bbc365487788da370a05ecd9f01790f9e43b887b0cc20f9a6e1c48f1b85071614181c49b8b03fc245803f01a9370e203839d097a0f0c3658dc18dde1b02368c6730da212f237cc6fb0df136fe633843d18bd071612d820703460abc0e286a30dde1ac26dec4270be136ee28985469b7315fc0dd4db78a0e17ca6c6cd8d0d41151628985449b6b065413a811302d536ce28b83609b63298c53282ce9b5f04046c784d3059d36b61ae816c9b5703140e4868d0dca1a926d4c57709c5369e0898da584ea078a6d1c2e30615368628984e29b3f1a4415786730d6d36560378d9500e9367608c8d9b845236526ccc14f0291365e0e881b89b2b10946c74d9383a201ba6c8c101085202326c7c10101190fae1358d8a87cf0fac1f384bc9b1b1b743474d8b8cbe11f415780c50d623626377868a9b0f0abc36d86dd0d6936161e983b09b0715e41d94d81897a1b1437d86c89aff15ec2714d7d83c2046a45fc66b0cce19944d1854d1339219e3338867117d35ee16582b902f935662bc8d589af305cc0904d7783a204626a1c66b0cd2350a6bac3691ae70f9417b4d718cd619a46b6c5091acb0be41794d4389de13c44da4d2786d2295e1f682f6924b199c33282c10572295c49286170c2215fc12749eb801e0442492c9eb124a349c2168a5705960ae46b6817d09c619a433282c7057215dc2bf8a9703fa05e46b28d43074935b65478d638afe138a4f5cd2714ae199c33284df0c2608bc4f58d151475357e33586671ac534be1a582ec93d7295c333866509be184c6af84cd098a349c23186691a5208bc4f58d2e945f13941f68ae693d708bc21689eb1ada35bc1d183b51a2a05e4517814702ae0bb41a589dc93d727ac6b7c3bd074535b668a8a429abf295c333866509be357a488c5510a9a24426b5c4df0cd2199c1d283a307ca0ed42cf81ab0cd219940f281ed0ba22b9a6b4c3ed074935862c481a89abb00cc4fa49259a4e35842b88577124a28ec6ae8ace924b24945238ae71abb08e46a849259aba068415c82c703fa24924f5c66b0cce15042a1834906a2053c51789eb003e359e0bc8148924b10b43348667034e24941d14d658cd219940bc88a7114616ac1d24d63869215026b0c1a114ae199c3328d5f85820ae41278612955f2b9c1de8aae9a4f295c33386650afa116469386129abb07b46a94d5b8256048a6acc6691aaf199416382b903f6173a492c58b0b1a24926aac4d709a60c1c2884d5383d6285a6a8c1ed0355353e0e081a89a9b0f4c03a4d4b8cd2199c1ea859e9a93053c0a54d4787a60bb26a2c32b1a7d350e2d78d418b6223a269fc029062d34f62d789a0951719a433381d30b41219e33586671516219a699c32f062d34be68a8a4694af199c33284e10a26145c697861514ae10b46998a431a77009c69cc371063134de0dd8d3583ca0492699ca57085a0ae4165817d00520c5c0bc8a8b029134c611c81aa951719ac33385210a46238a52bc4e114662af40bc80251a3e052411c814f02a62a2c52b81bb022e0794093811e90cf219c28e88649a5f145c693c22f1a2a349a696c14f1a57074408d4d2983aa1682693ca331a4b05e46904d2382ae052a690c0290299347e012814c9a3b0dc45604d1b87fa173268cc5210a4626f268bc37105ed34560128d1382f20532688c17914f5) (q (ReplayFast.packedGroup 6 0xbc02489f482ef0b2c163813c81bf037c0158665122e1db43fa890b09ae0b3416580151c15037e332866b12461fd448583870cd2249c275866712521ccc436851f0cb606242b186db0ce21b3c35a86d90cde1a1436b866d0d1620f40bb8add0b1223b448b876d043203e429b841300da022406f87b08e67199433589230cd2249c3fa890b09d605dc333892905960b0448d858911da1ccc486851d15a605b433586690226144248dc665107a19ac49181770cce24a456e851d121a1cce33289170eda1fd448580151bfa1cca48bc5370cca19ac4918669124e1fd448584eb082605dc33389290cb60b2c1608ab7123601ac03488ed0f62099410985e7122e1b840b8866d020a377a48dc5370cca19a44938667123624a255bc83d0a6e199433589230cd2249c0bb8667125221b428f8add1237162448d483d8a6e199433589230cd2249c3fa890b09d60e1c33389290cb6161441e850909be168455b886d0312147c13485630dae19b4376863108fa01b43d84ab7907a19a4333866b0fea142426f85a11bee144248bc02b0cca19ac4918669124e1fd448584eb0826199c494865b1c0a245c28e8733007a243241ec5850a6e199433589230cd2249c3fa890b09d6104c0bb86671252135c2668ad30a3e1474436890d107a0d9c015803d0e66245c10c82130eda246e03588ec907b0f8429bc7f505d6199c33289290cd2249c48d85870cd6248c3fa890b09d605dc26b84cd058e37cc4868367005620f46fc8add0a3e21b401e87330a6e2ada41ec4cd09ae05dc3328667125219ac49187f5121637cc4868367005619a449384eb05960b1c569851f10da00f43998ab7042e084c41e8dcb11d937e633586690cce167c26f85089be714741698aa88feb135c26987f51be60bb41834df38cca19ac49187f5121a0e0c33389290a3a11e40bb8669124e196c26b84d3123e0b4418484e91be61ccc0c785630dae19b435e833f00621ec403683e111da162456e4df38cca19ac491804d009e37ca48fc4d309ae0c1a3fac7f502ee37e456e8e0702ee1994334866709a613142cf856f0ae62b8456583fb07da247a703c4d31bc91fd626b84d30fea0c1a48bc6650cd6248c1c4818f01f619a4493865b122d2ade3338665125219ac4918389031e03ec33489270cb6161c20789178bce1b8c337867d00b91fd633286671252245c33489270cb60b44171891b0b0e103c23a890709d2179c370866d0d820f1a06fc6670cca24a432d84c5059a0ae423e826b097a030c15780df011e03c43fa49178cca19ac49186671252147c4368669124e0b1c29bc217042620f46f388ec8557044c2854177922e14dc28d86650cd2249c33589230cce24a432d84d3099a150c2a08177055612e425d840f0826105c48d890b0eda0b8c1f1858500d21ec413586310dda19b46fe86d70e6624860c78562855705dc33586670a6e150448b851b0cca19a449389290cb6134c26684c5055616142c38589123623b41f1806b00da0d243b687b101f211f41358e070cda1a2c37680c10c5e023c2318921087e110455b4e078cca19a4493821901f2196c26984c50d061b8404485e507ea16a41ff891e8557245c28d86650cd2249c33589230cce24a432d84d7059a0b2c70387b101ee11f41358e050c620aac37686f50cda19cc36b86910ac603141c4802b1c1701943994e078cd6199c29b85410a86245c28d86650cd2249c491865b1c0e179c371866f0db237f4399818f0712158a704c2650c61381e10c82130eda019c4764e0584d611f42f386310dc2375637786ec82ef1994334892702ee20f410b839b0cd6199c29b85410a86245c494865b1b82246c7028dd50bce16244768dfd0e66004c035876c9bfb135c16682cb1bf9375632d86670cca24a43348927122e0e6c0bb883d042e370448d866b0a6e150426b84d3082637544854e058cca19ac491818d0cce14dc2a08543122e146c32d84d7059a0b2c371866f0db2158c1c487331bfb00f40324dc18b0e103c23a85e7078a37043704d4b801e0b820bbc1770d4b15cc6a541778cca1a940bb88ed0cce14dc33585431bef0b1c6f348a7885a0f941d941778cca19a4493890b082619ac49183870cce245c28d89290cb60b2c15c85890426179c3718a810cde1b642b1817702fa229a352c66b0cce14dc2a085430cca19a44938929058e0b0415c8dfd0d4a13fc27185810afa369c47685891bfe37da352c6650a6e19ac33385411bfa245c334892712522b542c486a511d937f6334866709ae134c2b9859f09c60b8c27f8304922f199433589230cd2249c275890b09d2241e26b84d306111a96335866705960b1c6e585428d431b9437845378a36199433489270cce24a432d8917020a1a84476811b0b12099410985370392243435284790cde1bc431846a1922e37f435085130a2a13743328669124e19ac49186671252135c16082b903a209444838dff0b0e246c7028dd10a92044c41e850b09da380a702c66505720b0412889070cd2249c3358923121614242758e03952208ec56d4dfd89c237c6334866714bf07842d049178a26138428d86650cd2249c33389290cb60b0415c8df1122e23b42d0858904ca084c5748a5f0a6e243423c86310de219bc35281c7034208ec6fbc251120d297e3328669124e199c4948df1122e23b42c484e10b42) (ReplayFast.packedGroup 6 0xd741a482d1065611d433586690cce196c16582c10b0e103c1e386c10d8619b433786cb0de218c4153836b0b4e167c0f084e102d6150a1b5c65b158227dc011831506d60dbc25e42d3876a0bb416948f785fe2a92169c1710cce19ac01c86690cca135c262854109ba14541bc82d30b0e268437988f706e22a72379c66b0cd2135c26986f285a7135c26283790cca134c5568ac105a60dc44b38d71060923de334866509ae134c16882d3060a25f2460c6690cca15bc2e683e50741220656583ed15c11db626984d7060e19ac33486670a22142435184df14bd1d9e33586670cca1db43b389ca8feb08ec0d447758cd2199c3ba46df95262b8416382b90fe90c2e0328754839313c442d417182e2220403381c90e66230401c82cb058e1b7c18581e1027d220633586670a82138444046df8e6607240b88067118200e416582c70dbe04f4185c4d709a60c2c332884b0f2e14743d88ad300d313b442440678cd2199c03480670b4d1dce26b84d3061619ac33486650ef61df43d8877283931ccc0b884d709a60c1c0e448c18cce199433489cd0cd6272c26b84d3060e07243d8897e912719a43338665139a16bc4dd48818cd2199c2d0806d0b3d1d9e290889282e31d9c163817103c23652379c3070a1105c601c888100861bcc0b848818cce199433589cb009a013c475854f134505c633386650cd6272c26b82cd05960b0403281710eb2224c019852113e91d9e16582c705820ae43b38daf00e11d9e3b3886d00dd1db633586650ed921b616582c705820ae46d747678e66161401c81e100d61d9a3d8c4eb05fa2a923cbc66909a6135c18386650f2d1d9e335866909ae134c16582c7026e1d9c6aa830a8ecf0b1c16581370cd21994425851d0ece1e5e4be877d003221723b3c2c7059604dc425866b0cd21444332865b0ece21243de8773042e13b43d84767858e0b2c09b86650cb6104c2758a5914fa04a43cb876704323812425c66b0cca1dec42d801912f51f0654b8d5315051db628e8523111d072633586690cce37e4284806d03911cce1f082ec8d470b2c1638136838f162413281c70bce1a8c37786e0807319943338993007212ec335898f0eda147c39988808edb12ec01c8a5d0cca0b2c163876c8eeb15d4694476d826e29fc094884a8c4f07ac06f417b859600e433284bb0cce264c335898f058205c4440851f1be900e601c81e10ee900e63348665132219ac4c78039109613b425d866713261db42c3898710da2b4c313817b1af6230229bc17914f905ee3348665132219ac4c78039109613b44e98775031a085c29b802b0cce264c0bd806d1b161f02436c6650cd2264433389930eda161c4c387750a6e19ac4c780391096063410b802b09760b2c16382b90a1613940be88c11bda189c0e8806d03fa1f0406f80f7050e362a3bac0390231072626f85a0807314dc33286691322199c4c980390b12161c47b8987022601b402340398a6e00ac08286690cca2644333899303921d1c01c87c1008e11f4135811311ee084c07b8daa807314dc25d86650cce264c335898f00721dd20e4c4bb0cca199c4c9866b131e072408988810a3e078456e41c98cd619944c78389031e03ec29b802b020a19a44c88667132623dc132821303921a8c336867b00b91dd6440851f1afa2b7229bc4bb0cd219944c88667132619ac4c7877511ee21b448581130a6e22043e0851f15ba01b42c38986921712ec16582c102de045a436c6650eea078447b45378cca1dd447b84bb0cce264c335898f09ae0b3416581131102019429b87468eeb12ec33486651322199c4c982c7057206f42c4877515ba2a2c2d08a930ade2b843fac7f514fd1dd63328667132612ec335898f05960b043ba483d83420b1c15c84e515022b9c3fac1fd03da037a3bac51f02de220225dc6690cca2644335898f0cce0b2c16082b90a9212ec3fa87750a821374289816b1b6a142c545884b04a213b470189388eeb12ec333866b0a920b2c160883d02d6199433489910cce264c2c3898709761fd433586670a921994089884b09ae0b3416580650e8e004c0358774907b1fd425d86670cd6152433286691322263c37981131096150427684dd0a162b523fac6670cca19a44c8899311ee1b7c2c4876d8cca0b2c15c817d150205e446046f38cce19ac3b685488dbf19ac33486670b4213842a044bb8cd219944c88667132619ac4c784bb0b1223dc3fa883d09da212a25dc6670cd615240b386690cca26444c782cb058e1b7c09f884b09da2b542a084e10976168236fc6670cd61524015851b0cca263c32d84e90a82144c28a86f30f8200e43a380fb031e0e242b186df0ce61a0402e46f38cca199c4c9865b099a131416082b901ee11f413586310dea19cc34880c3011e095423389390136263225dc6670cd6152428d86690cca26444c9898f0cb6085c0c684ed10da00e43e0847d04d6381431884bb0de6158c476c6710db521b63348665132219ac4c784ed031a085c28d865b0e8e010c1c485630db219bc37185e7081e01b44c3483d8cce19ac015851b0cca19a44c88993131e196c2c3898700da01ac3e0877501ee11f413580c50d1619b436b87f51096063400985630e8e0e0402789828feb199c163866b1bce15223d8c4171c091db616582c102d51cce16582c102d914de05c814f0a3e))) (q (ReplayFast.packedGroup 6 0x19ac33486670cca196c26b84d305960b1c15c82d3002e0c1c02684e90a1214441f384dd09ca15046f3817d1bfa04fc0ad89c90eae240c474838701f6063c13285630db619c435a8de90406037a0adc4d309ae0c1c09f82b9059605f4332841302b62264109c2fd031305e4536415b89d2196c2c48213107a071a09fc2b9059605f4334866512fa23d445e8589015305e4540404d89a6135c00b830705a602a433586690cca0b3416582db12f625f44b7818913a62b542c488f500da01ac3de8773043204fc424818d00261d14032802b07d6012c0268805051a22f209fc01705b6134c26b83070cca19a44be82d303122b542c488f50cd6199c16582c7027e09a40ad85428313005c269866509ae0c1c16d866912fa0b2c163813d00d1056e33280a909a6135c00b830712de19a44be82d3098a14541bc896702b623d42c48d1c82b70414332866b12f6199c26b84cd00da044c3de854910fa03dc23e826b06c60624015815b1b1a0eaa00bc6690cca135c26982cd05960b1c153830905d20d7403282ad12fa1d5c00b813d10b90ab626b84d3054e0c241748349098a0de415384d709a60c2416582cd05d20d740328349058e04f426b84d3061219940348ab906e2259c42880170e910a9e169866b0cd2199426b84d3098a0b2c16382b9055a0ba417585090a220f9c1a483d309ca0de46f383fb02fa0a9c19c833f0a9e25ec17789b6867f19944cb88f90b1228bc5664339917a233417788d8854f19a4332897d054e2682156c0a90cd619a4333866509ae134c26282cb05720ab44e489b31bca150428a83791342153c0be88e8855b13a4054866b0cca196c26b84d3059a0b2c16382ad067212ec1ae8de500ca26c44d5874d0712063c2b186d90cde1b8c1e1840904320cfa204c65b09a613142f285a908050f0e33284d3058e105c19fcd8f0ef10ce627482d105a619ac334866709ae133426282cd05960cac2a482ed0a820f4c26e85130a2a0de428584610c1e0ce433686d7067e01946da83c30b122b041b88d70878719ac332865b0e622484480433f8cce19ac195833f0a910eae13580c4855b02a416983ab09d20b4433586690cce135c26984cd098a0b34165848f1bca0f4c01c85490a8211e426e85130a2a0de428584610c1e0ce433686cb0dae0ab4032833f82ce1a8a156c4090cd6199432d833f092e12f407d82ad0ac61d5219fc9990e9203ec1e143398c1e11e4332865b0d7a1bb431385e1067e0ce4015830f1b6a23e2307c66b0cca0e0c1be899e8bc319ac33289bf11fa0e0c6da802b067d123e1f2866b0cce199432d84d7099a131416682cb13620bb41a4835d00ca1d3407d8389031e158c36b86db0cda19c434586cf078626b41d7846108c6144c309808f01561f2c23e826b01810eae274866b0cd2199c332865b09a60b1c26f84e10a1615042a18d5f1bca37f44d8874d01f60e240c785630dae1b6436d866d0cde19c437686e30d9e0eac4d583c3091e26b42fa857f0c1e369c4a388fb04b6162431543ab8cca196c26984c5058e0eac1fd85a90af617146d380df11f608342c485e08757199432d82c7075616044d68da708de23ec313c5891c11123e332865b099a13141638409078626b423085811b4e23ec2c482130bcd0f0e237848e85a702a433586690cce199432d84d709a6133426282cd059605c416983e106920d7417589b11366167c03283090ade15c42b9874d09d20fec23080fb0712063c2b189ab135a1b6c23786710d9e123a169c6690cca135c26983070eda0b6c169897c85b70bf447b42d38eda02a416582c7027a134c26b83070eda05c41958069154a002416d41c9952a2a0416382b9142a07ec31340698cd6199403484eb039101a6335866500d225ea134c2cb058e372a054c3c301520b4c1da866b0cd2199426b84d3099a0b3416582c705820ae41838daf00e201cc134836300ca145433d8de7109614443d887451092004c3b9467b8cd6199c2a1426985960ae416082c71b5e134c26b83070cca00ac01f803b07ce1dcc09e884b0f621d141c4826887cf19ac33486670a1213742a1426981f6103c2c3866b0cca0864134805d002a063c4bd426981f611d4334865b09a6131433d867d0cfe19b433786710d821bb434286cf078a18c4044839b04d200541fe83e6878702a41da866b0cd2135c269886d00e60f0c183879702ee1374284449f897a01741b786ce878719ac33382c70f2e379c2a1439d8d0a1b94366436f8ce219fa153c2ef137102a616986690cca135c16682cb06ba0a9c05480fb00ca1d5a054c6690cca0a9c26982c7015210446c7877c86d71bec34a40a9854e0b4c1a482d108ea196c1b7839d01520dac25e40a985a60b441a482a706de0ed41e186690cca135c26286a1138602a4415849f06f22682054c4d3058e02a470046a18cd2199424884951342014c41543c388ea19a4332865b099a131437889c308c6119c1cd85f5078618bc35086c28de319a433284c5059a0ae424a80f110550e7623a86690cca196c26984cd098a1b2c33686c10dda0f0c317839b0bea11844e1839d07fa26e21b7c6690cca11d432d84d3098a0b04135826104d21f6c4ad88911b8a02ac05389c3105612541b584bd10ee1b2c4dc866d0d820f0c1cd83fc86d71994334866b13920e041c489a1009e1d5a153c3b505a6) (q (ReplayFast.packedGroup 6 0x135c16582cd038e01943aa817110da1dec009885b02b60b1c20981c9026e0744039415b8cca19ac26b82cb059a071c032875509a60b1c0ad885b0026363c3bd41718cca19ac02c87d90cce272c33489c90b0e1624204415b8cca19ac26b82cb059a071c032875502f6199c4e58669139236d44808589002e071c0b889f700722b7419b8aad05da0f4c0ad417b8072071c33586670cca223c2a487671ab901660e386670cca19ac4e586691392135c16682cb058e0b0415c80651b5e1d543bd8059007200c4009885b02e227dc2c489011b6a15243b389f480b31994334866b13920b2c15c82c1058e36bc3bd84d7059a071c03287550312199c4e580590b0e26c46e8833e80b3016426b81c7031213341b2851b0cca19a433589c905960ae416082c71b5e1dec10c8417059a01943aa80b90cce272c32d8e0513ee005400984e9005e25ec42d888f1ba209a403b405989ae071c0c484cd06c60d9428d86650cd219ac4e482cb05720b04163817b1b5e1dec10c8417059a01943aa8667139609ac23e80f70cb6134c26285850c1e18c4376866d0d961b842f185a907fe26dc1f883f313e2016425e4189870e19ac3328189011e0cec33489c905960ae416082c702f636bc3bd8219082e0c2c4df845b08be199c4e5826b08fa03dc32d84d3098a0304345866d0dc2241c27485e70bca16142c485a91202160c1ff81af07850cee332866b05960ae416082c702f636bc3bd84d7059a071c032875503120c2c4df845b070e004c42d890709fe0cea1c3c6650cd60b2c15c82c1058e36bc3bd84d7059a071c032833f0ea90c2e332866b0616124424a899f00a6209a185c42d0312023c186817b0cce199433589cb04d611f407b80c10d1219dc362844307360c2c26e84e10677131433586690cca134c436877b07fa17341f3430b831202e4058805306510b4e16382b903f50a9e07b84470d8a19dc34480c083130c340e3866b0cca131416682b901e2209c0c489bf012a12544ee82a70ef61994334866b1392105c33389cb04d611f407b81c70cb6135c16682cb01821a2c33686cb097a016418542a78cca19ac15c84c5059a03c44138495012a199c4e5826b08fa03dc16082d30182291c34486770d8a111c2fa85fb12ae1dd412941898cce199433589cb04d611f407b81c70cb6135c266838706761dec16980c1148e1a440b886730dea18c4153818886770e1c332866b057213140bd82cd01e2209c33389cb0cd2272426984cd00f601e44db80df06760eac4d883a708ca0ffc28b85c50c250eae10c841704d611f407b86690cce196c16382b9076a161c52380c10b4e075434583eb03fd0cee0bd86650cd60ae426282cd01e2209c03d86691392105c1c3842d0cce272c135847d01ee0eac19d89b10b0e0304346866f074a1b0c1e243878cca19ac15c84c5059a03c4413809312ae0eac1c3433b8cca19ac15c84c502f60b34078882709a601ec03c89b701be0e9c1ff85cb06750fae33685a90dc2178a1d5c2c10572145c12a43878cca19ac15c84c5059a03c4413817b0cd6199416582c705820ae46d7877b07d601ec03c83e7136e037c272833b8b8a138a153c26b08fa196c26684c50b0a183c153417b8cca19ac0e382cb058205ec19d816b111d0cee33386650cd6272c23e80f70ce219b434583ab038e135c16682cb005e0c2a0bdc6710cda1a2c33386650cd6272c23e80f7038e19a44e484d7059a0b2c0328755070e26c40bd858912020eac017888f02260cec035884a8677199433586710cda0e1c19d89b082f719ac33286710cda0e1c4d886ed0d16199c4e5826b08fa196c31686310a3617d4332866b09ae0b2c16681c700ca1d5433389cb04d611f407b84cd098a0eac0608031011e05ec1b383e107a61194566843f137d0e1e332866b09ae0b2c16681c700ca1d5437686c10d16199c4e5826b08fa03dc33489c90cb613342c3840f0c62146c1d583c700620b441b3817a8677199433584d705960b340e380650eaa19c433686bd0d16199c4e5826b08fa03dc26684c5123e0b44171803900620e1406189e30676023c492830d13fe119c1c346718cca19ac07b866913921a0c436877b082e086404446278cce199433589cb08fa11d43ec806d1361175633486650ba9183e334866707a215cc2cf45e18dca1a1225dc6b3055d123e6cf82ae838f1994335886d0cce272c0e3847d08ea11e43ec89b1007200ec3aa84138cca19ac3bd84d31bca0cfe00a897a838f1994334866b139221b43bd8219082e196c1f584e9038e17942f385a90b0a0f9c19f41c78cca19a433589c910da1dec10c841701f200ac33389cb0cb6134c26282cd058e0ae437086e70cda19cc3458687075602243ec80c701e2209c03d8079136e037c1fe81fb073606846e081c7081326c4036890087d7135c26982cb058e04f4184884a87cf19ac33284d3098a0b1c15c840304060f0e4db807d01bd005e28d8016870f11044df433f8cca19a433589c910da1dec10c841701f200ac33389cb142a02242c385890d0626c4480866d00da1a2c1d587d886730d2c18342d38cce199433589cb0cd227242c38589136201ac48042ad8df61a9a153c4650bea18b2132c0f7012a125443d80c28313146c1b3415b942a19ac33284d3098a2b341fe83ef136d04fe3698686809b062417d8536802f) (ReplayFast.packedGroup 6 0xb3616688bc8d87134c26282c7057207f4576867107f6116c36b46a791ae20d427688d485cb16b40d542cd8f2e1502026c6e709d20b0415c82550cd619a416582c702fa1a9c026876d03ca1e8417286e70d861a9c02682c1057209543b681e50f42131416680f10b96072426f866b02f21dcc504854d12921fe41f7807b14f61dc41d7806b03711e8611f8a230f3305e4092404d8dce0b2c15c817d09d20b0412a866b0cd20b1c0c4804d05cb22c445784ed027a20ba026c189009a07940bc81ab14d1013636181890dce1a9c27482c1057209540e4866b0cd2199c33284cd098a17443bf87730a9a25542fb894b063611941d3890705ca0134497477389d219a433284d709a6005c4ad87730ab613ac6f689350f2f0d24182477f8cf619ac332893d0a9a25023bec43f07491a9e15c82c104aa293c542869f0d4e34523bdc1e503551b9e36184e515b628fc29b86bc8d870ae416082550d861b9a3b6c4df03751b9e16582b902fa0b0412a81c9058e07f40c486e70eda1b043bcc6e102f229a432180df03de28223b9c017011a137433586670a8200e428e8dec8d830ae416381fd09ba19ac3338665116a22cc457889b0bee22b418d854111521474360476d8cca1d9c37086430cf625023b3c66b0cca22ac45a854b115d1b9e3738a848eaf35a453d475587de0e923a6c7c103da07c450646e795da354454c46cd825e048a0e4c1c90cd619a416582b902fa29d40bc86e709ca2ae40bb89070d9a20c441b84eb10711b9e53a817905960ae40be8ac30db7134c26282c70572100c10186708393135c26282cb05720724272817d06f21b6c48386e706e21d123a4c8af0bf2238a3a2c0290cce199446688cb0bee0c6236dc4e50cd619a429b8177120e19ec36d854d109a266c27889628e63213442784eb108d1cb6334866500d22172395c23b0de307ac0d546ed8c86155a373cadb06e21b8a338c6690cca19c2371c66b0cd2232446384eb116d1b6e334866500d226820e4c1c90cd2199426b84d3098a0b2c16382b902fa1b6c1bc840304061b8c37386718ce21bb42d685ab113d1bb633286690ce2037c2d788d88dcf0b1c15c8203098a134c20186670cca0dc450b889d119a232c46187c10bee01fc36188c5015a1f9a371c4c509a6100c33286e102f219ec3218a0907ea265a370c17915051b6e334866509ae13145428aed02f20de41b888c9119a16b409246d994f607b454746d789be134c262840307651b0e26f82c705721b0a366c12f15711b0e10181ba8d8329fc57081ed15251a862fe85fb011919f6014842d0631072635084cd098a119c16082b904aa199c0e48ac7146608fc6bd867d0d09072626e866b0cce00a435986c1005213342628467029a0b0415c8255059608fc52183710aaa0724272817d1496190c34246c18052137433586670d821acc57246c18cd2199426b84d3098a0b2c15c837906e215542ad8adb09ca05f457688c9119a16ac20188c28d7b08fc68f46b39b32150a353c4df1a6e0622351c0291b311a8626684c508ce0b0415c825509ae1a7c350867b06f2199c332893b128217dc49f46a1847e05e4511469f82f22a1234ac0290cfd1a4626b84d306120ba2346c02502951a2e014814a8d0f00a418a46858cca023446f85fb11691a0e432854b10c51a06437879900621c8a33fc32b062919f645685f7116519ee2a8854f002d00d601a87148cef262c4c4851f10fd19d645b89670a9a258a339c4a70cb119c64518d4111ad19be0f68124854b039434a86fb0cf21a2402e82a5018519b61c8848109b516762ce84870c75189e33382270b3217ba2e2c2cf039605aa27fc26b0c5d11ee259829f0cb2195c221c577082713946d04409897e130c1b243c7883612ac1c684da873b03dc12f809b0181060e0c1872d030a1d520c1c18f03062392062c0fb006211ec06242178ae60f541d842138432105c25e839d0111023604686670cca135c26982cb05720c1c4bf817d042623aa0fdc5770c25023616682c709a60234204866b0cd2131416582b903f6085c10184e50af6142c1e3813707fa07441e98072842f199433382cd058e134c046877f081219a449482170cd2199426984c507fa100c2c084e50b9d07ee3328667059a0b1c269808d0efe10242748669139a131415c81fb1252104c03e89bb07fa100c2728d588827105c10c80f90cb602245068a090d0e07b436986e70bc910263338665059a135c26982cb058e0c2409e808d12fe217c00c877e87ff0d2c02143f388b60fea1f5c6d30d010f9e0c7838900b90f1e334866509ca17321e2c56f0b990f0e1f082ea842f174410b43ab8ade0e1e27284e2867f054c52c42178cce1994449821713750cee23e826b0c620304185c6f504d31b4c348421780fa285a0adc15b0fae1ee4050879282b7056c3fe809512a107262ad8a3e8313062411f82391531071e33a869e8313293c11d8a2a82f713b410b8d870ac505c600b86690cca256c276884282b7026c049882280cf019c38d80350e55019e01880330f4101660f0816a802f05ec0ad81c70cca19ac2668667139619a426b80590b4e0f8400b836680b319ac33281c7099a01643ec806d1362189c33489c900ce1dec10c841702b605c433389cb0cb6135c269801706ce0b441e382eb0d820c2433684e90dc2179a0bdc6650cd6)))) (q (q (ReplayFast.packedGroup 6 0x6f42d3491b824e156c27b40cf816203fc06784da922f10f418c49138bde142a488c1ef10bd243e19583ed121b22a41d0490b876a0e8a483c2f905b1240e014890186e20c5230bc2190d71185630b84e10c2923f6094882691f70fb468b48f986e20bc247bc3150a9e14a247ac1f10249236634e82ae91af0cac45048d585f20ed417548c9885a0c5a462c1530221230e17d82f4917f0bfc17a48bb887a34fc1d188b7865622a61da82ec9147049c08b48a185d20be417a489f8012000a44ec3b50741226e122824b059d2266215807286b70d6c1764893865e002416e4891837a06a2447c2fd05e921f60048b6c90f70754424487782a621b6098882690cb00a4431c00700051b760a58111045e1b7242fc1c1034d217611282ce90b7002c08648598472214242ac3bd074121460d4814b037a213e0a7811a909b031c023484b82ae0ccc29546d587da1b52424c57f049a06e2423c31505f21bee19582e88ddf0ccc18a46e583aa06e236ec1bd03711b5621e83a48da7031c03a42a5800e04420c6c0f7054905ee0c6817a8b8b09d42e2421381ee378a05ec0f7017903e607c821284cb11c4132447b8cca11ea19dc0f706751b3e0268d708d0b1a1400b44ff8cbe13fa35dc6691b6d179e33085e68bcb19842f240c381ee030a060c0f7018102fe07b80be8c97197432545e38cc2178a315c65f0c55017607d805c8ac7198c2b1408981f20222316c65f0c5918c632f86308c53197c314462f8cbe18ba356c6bb0d591a4e35d86928d3b1b4c34e46bf8dba1afa354c6e50d511aae37786aa8d8b1bec36244bd8daa12f2365c6cf09791b2636584bc8d6f1b2425e42af8d6e0aba35ac6b5055d038607a80e081c703d407140e581ea0392073c0f501cd1e5e28b87968ce71994339459d8cce1672421c6691b790f9e07d83e6873b11c41ce483d8446369a41cc67b117d0196081806481ab03fc06a40f181fa03c22b5c66b0ad515a63358568906b14546af463f8cce18fa2f9c6690be5196633286588be319a42f845ef8cd217ba32bc6650cad195633286548ca71994329463d8cce18f231dc6670c75175602685d4906309ec6e246b9855e12f46e186b8905f10b4415c0c70169209e003810c900b054c0a447e78252048a357c6af055d1f6e15786bb0d711f660638075016a0ed43bcc42d0745037e06f867b0ce116b602686690cca134c262877881bf037c33486650b591f063e082f68f97190c30247c18cf604920fdc6670cca07ea3d8c0170cd6199c3d847bd8c3e2b523d8c93d0bf226723d0c643002d1e5e333866508be15dc30847798af6346a06fc6690cca1de469e80de8ef316ac2d889128e6308bc0dd44f18cd61cc43bc84f109da258a3bcc66b0cd2266c27789648ee7116c194476d8cce199422c86108eaf117c49245ad8b5a265a0e4c66903911cc633586690e611cb63968aec8e9b0da417b41c983921db441c84eb10611cb61f68ad08dcf19a43328017138613b442c46db887e254236bc66b0cce005c4de85f912951b0621683a48d4f187c30146758cd6199433a469f8cce19944bb89710bee25d22e5c42d0c09072633586690dad01a64d088c90a9a266a026c04d05960ae40e4817d0d4e1394360866509be13743338613049a249453e869f03ca172c3bc80688d3f199433484d3098a1a7a360c66509be13743338613049a249451180250c2210b422c8d3914e91a9e15c81c90cca137c26e8667009a184c308866909a61314160824f08ba0b4c34fc3fd0ba116b648785ad13291a163358669136a16b448e42cd80520c620e4c04d09ba199426f86670c26184421681c9049a24945118a831a760b3453a41c985960ae40be866b09ae131416382c103fa093c22f83790392037c48886db113a0dc456142cd88b21d5a0e4c74d14121f040f78a6880d319ac48381770d4e01a42a688551a8625ca034c6690cca005c034872d09de25f2026c2cb057205f402682cd03921a1427281770dce07942e5869f0ee61b04353c6a7024a1de650483ef14f51a9e33586690d4d1b06335866514261b0456447739a2205e433d8a090ee30fbc17b46e789be1374334866509a613142e881b707fa116c19486e707611db627684ef11751b9e029806d01611b5e470883709e222e2342c2b9058e080c34246c387f60fb446c468585960ae40be804d039219ac33284d3098a100c3428671142e1a7c56786c187de236437388d48d3f137c22d83b28d0b1b8433d817914120fce1fa82f6859b0b4c0e4804d05820ae412882cb02fa1a7c1f984e50d0a19ac33486c1059a22c445784ed02ee20ba166c4dd0cd6199c350823b059a17e447188dd0a96156c4658a9306361502166c4dd0cd619a4333866509ae134c00b88e90ab613ac1668a928d83199433483f30ba2072402682c105720944165817d0d3e1394342866b0cce134c262817914d208ec3b9854d12aa17dc4a5845b07f91a1633486670cca2a4453e8537047622d445988b10bee22b422d8ac91ac235aa1f9c1c9009a0b0415c8251059605f434f82c703fa1b0c1f98a9704761b043b343f389a61314321867107e61a12361c2b9058e07f43bc469f950a1a7c54c86c309ca1b5c169866b0cd219942e883e50dce22840f58a188dcf152c17b46d795b6137433586690cce199426b84d3002e23a42ad84eb15ca) (q (ReplayFast.packedGroup 6 0x54c5304875811a19ac33388e31195215e0de86d2908b2b5c2ad85268ffb005c28e808c8f7b005c046855b0f7916ce16d86690cce190c04685b3074a0e842c386a1076a2b7448e81a88f630fc41d2477f804a023c33284cd098a0b0415c85f5087e08fc232825512a21b5c2a6814c8ecf35cc2e646fb88b60c9a371c5f70ff916b60be85ab8efe1d9a278c34b06490b960c482c10572094416d866b0cd2199c332892f126624d4498892b0a3a2b841728a9289db0f541d743c586d20bca0b8c4e909ae134c18483c502e21bec48143c582e213c41e282ff09d20b6c33584d709a613341b0830509da2ab4197855b12b913b626b84cd05b60d8426984e9060a13b42d580290cce19944e0842d029608bc3508615110d16ae3358667108913b616d866b0cd2199c16582c112ba25844af87b10b1213b443a85ab11e513c617f82f509a6135c27486e3060a0b6c1e28add02e20bfc02686690cca13141f285ad10ae173457085db09f20dc4093837909e1215e16d866905820ae42bc857d0b022b8457282511526176c11d89308b5b0f9416d8aa915ba013433486670cca134c2668acb110216b41f183bd0b9a15dc549896b12de25b442b8ae48dc70b6c17f84e9009a19a433286e315260bd41f288c1110217342bb85d115ca079450b48c189ae134c1e9830905d51b8e17a83e50b5a1a7e2c0897c8b5b0b6c2d68880878b05c4371869f0c1e230448d82db009a19a433283e5078a220248dc2db0c1e2b2c334866711420b8c1d2859f087615c457248c18dc61a7c30782eb076a0b6c565804d118222041d0469f8dc60bfc27484d709a60c1435282db155219a4333869f0b3e0ed46f88a7d14b91a7e16d84d3099a13142b7857107f6220457284610d3d2116290852312f11ec6335866712ba147c4b046e385fe05c437187b10cd2199c422859e91f30fb41d0484589d219ac33384d709a613141bc855b06e226744b18523060a0b8c4c047b185820ae42b785710ae615d412884c509ae0de42ad837111f21ec439646e382e200a417f84d7098a0de427484d709a605240b986e28b57044c422417182e22b0c16d8abd05fe156c00b84f30b560bd20b8c2db157a0bfc26684c505820ae456085770af615e4563825108c2246c0b84ac1809a19a43328ab7927e1732552c2ff05e52a7616d82cb058e0b0415c8ae502a636c24e0c0291a71221e563832f1565215e2fc82db0cd2199c44381a915ba06f42b785a08227044c0b6484182560482373c1e5037a06da0b8c84102e21a8437348418cd619a433388570d4217dc4aa895909da210242bc6670dae270427688570bf220fa4e0c6690cce27042fc894c94fb003c16f4797829e051a0fdc2c1057207ec3cb824e94db0544517476d8afa1db244ac2fb05e50b6e6bd82da907719a43338894906f0ef41cf48338cd6199441d88370a9620ca3a4c66b0cce1d2252fcdd50d91220e2cf83b5118101a6441866b0cd219940344a5988760e92471c54b11c5291e6c78072947f2a1457681ed1531234618d8460919f003c0864895919e23442c4889494772b3c3218ad094672b6c3218ad6942f08ec0d548bd877a0b82443c5f91ac119d611d814a85b719d416d874586e21b3a16dc2db0e8a19d2341c66b0cca1a0a3a2c6690cd6013428581270e891ace00280028ceb0b6c26b84c506f21acc55c84d709a60c2417f86748e8b274c53a46b389ae134c26282db06f21acc371c3090ce91ace16d84d7098a0de417c8371110e1b8c3a286b315b5221e17f85368d6700a433586670a261aca441c67b0cd619a433288e10a9623a2434cab305f62b6a341c8830d0621a2441c67b0cd61994441854d110d22e60078a18906b14541a8832485b728cc50b84d309ae20d418282db0ceb19ac33286750cf622e42a588bc946720d4379c04d0de5285e41a8a16945f00840a44a2b801a0b72511c00d14330bec16e4a1786d20b6c1794a158a2a0c92509c0d504ee01ca506c57f1b2d09ee13d816e9413156c29449f58afa11741d844f58bb613d24f8c2f90a19260e014898293df049c08a49e389820c224eec4b106f1274e0bc8120939b0fc41d04983930605224e5c32f05c20c5c4e4c3b5085a0ec24e1c5070b4526fe0f68122937315f46c249b783e2048a4dac3b5075d26ce22e89249147053c45149b180be04f24d6c27503220b3a4d5c9f113de0b3a4d1ca3b146e0b3a4d0c2ff09f1267e1de8592933707b40d349978bb616424cac149029e259408b499386660cbc5904991833215a24c7c1ed123f048c093891f023111166c0844493170794091498987da0bd20ecc13503b204624c3c0b9006d182e30585a492ff05e461543f387e623ec014897b005230bc0bc8125029a07940f6822f12fd260e18a85210aa925fe6dc8c3e87e723ec0148153029205e44bd837107e62e0a4bec3d3075d25ee1b88319085a24941f28d1692ef0cbc17049738c32184c14d867292e3186c30882730c7d259e11085ee919315f41d7489386562322102c2fd1125080610282b30401211e42382f292cb049c090495787ca223a4a4c3b500120b824a0c2f505f224ea49fc3e505e924f62be83b092770f4c17549399a7e0cac176492787a20eba492c57d0765248e02f804090bb031c41580b100e201d4122824b01fa2172490c0290005247e0de81a6923b) (ReplayFast.packedGroup 6 0x2b843238645009a19ac334854d0aba157c1cf850b024e08340d981e5023e2a0a106c069073616142c182db15c20b6430f817113ae199c32d82cb058206f40d785930b220ed42078aaf07761ae4697820d02de24c4435431f80d20bc41cd85850b060b6c16c864315c2187c335866705960ae418f81b106410c7e17882d90c860e6c03482db15c2187c2c28583063e0e04334866705960ae426b854d02fa225c41d858b11cd135e33586690cce271c47f858b135d0e06335804d0cd214242c282db15c20e6c03484e105b205c426984cd07c60b8c193842d0d4d0c7e16d82d90c862b84034866b0cce0e7c4228955029e22040d8811a85e301a416c82db05e20c7c2b9857909ae0e043218ae089af190c573438185e201a418f857905b216040bd823b0c3e0e021cfc55b14650e0616082b900d20c7c2c0825105e20ce6335866705960c864aa817d0a9a22ca18fc2f105b20b6c034866b0cce0b0415c8acb147615bc2bd8acd04a22a3c30f823b12aa152c18e86cf15910bc603482d905b60234178856f0af22b3430f8aca85e3023400b82d905b601a4178831f1596147c30f8acd0aea2a3c11d8d11028d0c7e03482db0b021b7c16082b900d2160412885730cd601343348509011a005c16c817105b6199426b84d3059600e428f861f1bfe21cc19c816e85e301a416c82db05e20c7c5698ac90ae61ef218fc2c10572094400b806905b20b6c3348665063a15cc18f8a9315ba2b8411d85db12b50c7e2ad8016863b0b6c2ad8aca85e301a416c82db0b0215d43de8aca82f7190c54b41779236208209bc0950f6d037e16d8a4305b2199426684c51596119436d406981be2304178817705b6037c16c89d50cca196c16582b9026e08bc11b8233037607940be8a7f00d2148c1cf85f9119a0e040bd811e826f05dc06f82db05960ae40be8a7f026e04844518146826f0b6c53f82cb058e297409b812910650bc60bb82db01be0b6416582c105722a4c128823b0b5906260c488b2839308ec68f4189916a17dc456417785b6037c6bd8ded06d20b6c26b84d30d9e05dc56983090391037e02684e305b2037c35081890c3e17dc00b851f02e200e418e82d905b60134335866905960b0415c817d0d0616ac0b6825115161ef4540850b05cb05e44b2418985b2037c350817105960ae40c4817d073e0c743cb886683130b64046864302f219ec02686690cca1d9c54140df82e2013433586690cce199416582b901be138c0c482f10b9a173c1f281e502fa0b94545831f073e0c8446e854d13790e7e41c8874863f0b6430f87c115010b9616582b905e205f4334804d0cca173c0f284e305b60b040b682e50d06054c3cc8a5085e30b6406f804d09c6062432182db05960b04178816d11020b9418f861f0eea2b9a18fc66711c62212178c2d90312190c0b8866b0cce0b2c15c8a8b15ce187c17889bd064220e40be887485e305c433382cb057215342a5817d11960c8446e418982e2199416582b900720c7418f89990cf605f446f40df85b2037c30f808d0c860b0415c8251009a19a433286a70476062454b85cd07ca0e7c2ad854b152219ac02686690a120be41f282f0873f0b640b8804d0dae116c2718a8f063e20dc1cf88a91511037e16c804d0cd2199c33285d50b9a19dc2d081bd01be1fd454b40df809a199433485cd02e20b2c16382b90c8600e40fe817d01be0c7427145d58cd2199c2ea86770b3e16841da81bd05b21a8c307823b0d21183e26984c51512183c1fd46a385b2013433586690d2208ec54b86a30c862a443fe89070a111a4616c87cb03522a5a33bc2d915ce37fc3e545d58cd201346ab45238e92005a172c171063a0c8433b42d9809a19ac33482d915b6142c09389d315090b6627482d90d220b6416d8ae502e20cac1a589ff02ae282216cc2db15ca148c574866b0cce135c26984cd15661bcc56d830510d20b9456883e3077a0b644b6851d12d10b96559852315d205c426b84d305960b1c16082b909d20bec18285d51532094417a83e505ca0004006800f13fe36c442c8a4f08b620aa172c17105ba0b7c19583b5075e0eb42bc845b05c9175617d82db15ca013433486650b02156c27985db156e2bb2291c5d515b60bfc17a86a515a2148c39645d58cd219ac026850b024e17545328a9d104d1756334866b009a142c0938a8b150a048c0f285d5147d222e2c083b29113055c517488389420a3c6f047e38a961a1a3dfc7bf100e024c49b47a188ba02c23c0c7810fc6026c3f0474584d20302347c0c307ce0dbc34740398ffa00e233bc66b0cce19dc43f888b0a3a222233bc14f0cd6199c68c86768d47156c3d04523809a19a4333856f11050cfe0a585230c0505c619f892b02e205cc3514171925e24ac0b88745009a19ac33484d7098a0de44638d6d0a6d231e3358667118e232a497c37112551d1616d874515a5231e343851d118d220616d8880867f24bc0b88933009a19ac33482cb058e0cfc09b850a926724ac08b874502ed24c616d8ae102ae27ea497c2cb057205f426b84c506f21a0a086c153021924ae53a817914ea0134335866902e22ae448ec9650a15246e4a780930fa90b3622082cc8cef19ac33386769207003c08748f380460cc418a48e38cd6199c046854b1119230616d8dec910f0ef416f433f85b60cfc569488195c2))) (q (q (ReplayFast.packedGroup 6 0x1b6c1ff86d9029e010c19586df146e02bc11780388dbf0094000845b0b8a28b236dc2c5057e0b2415b89ab08b6276a36cc10301fe010235dc10301fe010a351c6a3020603fc02186ba8d471a8c36bc029004a28c2367c5e90b411a8e35186bb805200844f646a38d4603fc07e80af020601040a7832b01fa03fc15f84cf05920adc0148ab515361e841ae825105b22b1455d816d0b021a9455f83d103a61692352c61f0a551a8e08180ff09b2133c168836106c601040a78167005229c447e8a5480730b1415f82c9056e008422d89ab0072040c07e80ff00aa0c6c02145e18182038c1b58688897702242f084ba8d43053c08846918aea06da342c3b500ed10160b3811a880310142608400832708740c9813c8d0710fc1d1467b86960ba20afc16502be01a233bc15d02c601a2338c2790b3919b61f783a08cd70ed40384669818e02ba333c35102ce0112332c3b500e51836253860d0ca9196e30a861b0ae218fa255c17109560bac20c808c8c8b0bb419382e90842129423f838d0119160e25185828c470cc416e462194be18b2307c43b0745175608d8223022d17461cb856a8b9712c432b45c585fa0b722d9c43b063116b61fc83b28b570bec16f458988b224922c1c41b03f514de24083628a47087428fc19504de01a2279c0ff0202364a26dc251015d135e2c083ae89a713742a38543072615aa266c419098b12ac046441d865e1a1a207c2f50b5e048a1e3c1d303690eee0f58122873f145c1934339883a17c218fc22b0d750c7614182070d610bc623e8dd51b1218bc11f80c285b70d2450a42d984fa14fc31e42cf833e0192165c459064d0b1e1ae82e88583120424283b081a7132406982b9879e096603a8071044a363a00bc0171359095e00b885c819f005c067420d802e226a0fdc0170cd905c600b83c6823f005c2e2408d802e136a034c017059d013612b82b104b1005e00b808d0ae201a40268a9502e2145c0fd8ae71502037e0bc866e8153031c02980b0809b0b1c0348171002e145c0fd82b903fa037c3358669009a02a408f85db0ab635ec470411f80d2037c0b880170a2e07ec6e7836915061d5c19440a982e2005c28b806903f61b84054806901be05c400b85170eda07ec26984c507f60fb42ad8684809b01343358669023e14dc28482f9041a2624054420d82e2005c28b806903f61b8208fc171002e145c03481fb009a19ac334811f1506247456b411f82e2005c28b876d00d207ec26984c51af60fec33840df85b6047c52e80df00d22a4c0d488c1037a213c0a3411f81be01a416d8a93002e02342b88d4f15b9037e03482db1526005c0b886670cca08bc11c861508be290a054c171002e145c3b6806903f602342b88acd159e02a456485db063a0bfc27940a98cd219ac026850b024e05c400b85170eda01a40fd8acf14f61b64091408d80d205c400b85170cce199416082b90c22184c22f824e80d305c400b8517009a358a01cc173028d005e054820d002e01a42ba82d902f208ec534401785b20b6c1788069015215d408f808d002e037c31086230a3e00e416082b904a2199416588730c0a05bc01e803f087e00ac3a0868f0f71037e03480a90ade0b6c06f420d80d202a42b782db041a037e06f8ae0841b01a40548575023e023400b82d902e2013433586690ffa00e42ad851f028e0524517823b1c0600044f3850906960be416e8a8881bf0b0415c8069015215d4128811f05e20b6416d86690cca2a4c11d85b3035616bc4ad40a9823e023416c82db00d213840b882c1057202a411782510af6037c30f8ae111821f2c376842d06d20ca206fc17105720b04054806904a215ec11782d9023e0b6c270804d0cd619a456e8ae70f7a14243e582f9085a0f1419440a985b2047c046801705b60134335866901be2b743fe80390a3e1ef428482f9015205c40a48a2f000227dc16e834b1559037e16c811f011a037c16d806905960ae430f823b152615ec570820d02fa0b6408f808d05b6187c178839b00d213840b8804d0cd619a433284d3099a23a42c385db0dda234c569836907c614241718324841b047c04682d90c3e230206fc11f0cca0b2c15c80df02fa2a040bdc1791169037e3348665023e256c04682f107360b6430f85870b12037c4a388f100da172c05a411f85e20b6416d80690cd2199c16082b9023e15bc2bd8251041a2a4c56e823b02f60b6c10682d900d2047c2bd8a93047615bc56e82c1057209443358669059635844a9854d02fa22c2106c2f100d2047c2bd856f05b2083430f8a950bee17e43348665074a0f943bd85d085a70cac155c3690649083615583e5041a0b6435083a505e10aae08f86650cd21744034857b05a5083616082b900d2047c2bd8251067105ee4ac86690cca06ac0f285d103520f942c583a0823f0b6432186e105b2190c08f8ae702f6053c6be888082f70b643218069023e2b9c2ba817b0476051a08fc2db05b2190c57082f1073619ac33382cb0572187c3bf8a4b063e08bc08f820d055622340a0817d0a450aae16d8ae1009a19ac33482cb0582053c0b682ab1089083603482f1073616140b882db15c20b6430f84e109a6133416582c109ae0f8c106816f069613c41c0c0c70643013c021420d8cd6199c446811b1101047e16c831f046608bc03482f1073616142c1864305b6) (ReplayFast.packedGroup 6 0x17f412f882d026e08dc07e81030e42063c07982af04d2030c01780310a5504de08080fd0eca082c10c87f3055a20a2060c01501fa03fc05982bf09b2133c16480c10c7a29342b487f9103a17ec41241138e8a0aba060c0c101ba19042a940f98092276a060c0dd01fa131c15f84d9099e0b2432d85690a2e0de440540a39b120302044c0fd01fe136416480890ad21e3a044c0fd01fe1e343c280b3002a131c15b80890f2217ec52686150cb215dc30c8517014603761b486e0814703f407f84d913ba1e1a044c0fd01fe02cc00a8a410ab628f415f84cf0c7a18fc23c87930cb615342a58517130628c200ac0150112026e050809b014603fc08180fd0e0e0404008875a811303f404480150ec203fc3c2809901b7040c008871c81b3131c26c8378813f0eac31f86188113040c07f8015012a01de387809f00221d8200ac07709b20b2409f810100ee1dbc00a894d082e08640c580ff0f6a040c39d80fd0fee03cc15f84cf0592022448d863d0c7e036c06c826304ce23bc4388013022620fa06dc1010ede040c39d80fd0fee03fc147828d0512056c456890508f2004c0c9883e81b303641c4818f0d720abc05d83eb07cd03660c780d88113063c20b821904d6022406cc0dd01b612ea044c26b08fa0e240c7841704321ae406c80f8802b062c03b81010ede03fc3da81030e7603f43fb813709aa0b1407982bf099e022400a82150416084441f890511de216c156894b02b60e24250851d0c7e17bc18f891b0b5224b423e841511051476080876f01fe1ed407e87f701e616142cd8599128a246c23b84110c41062e03b84d90592198c09fc5691295005603b81010ede040c39d884500ee04fc044818b02061cec09b885b002a0e244a5413f81fa1fdc07f828f0512056c1568904811303fc03b87b501fa1fdc15f84cf04c609ac477851d12350056080876f01fe1ed4081873b01fa1fdc26a80f3055e1ac409f8dd5002a24b418f85bb128a11dc20880890d7116ee2c28597123611f4316418b82061cec0c5818f107e216c4a5458789aa03f410a82110fbe1fac2cd831e812f135416280fd0e021bdc32585a90bde16142cb80968adb131c15b85bb0cb114762cc863e89d703f407f8093055a056c081871f0712097c26a80f30c4e259c42e88210c2a1614575862d0dea192436842ad898e0adc2de8658812f18b4410407780ee03f4049876302061c7c04b80118022000a12ec0ff02021a1203bc0ff057e133c08082ad0faa18fc12e85990b2e01da12ec4cf057e03fc15687d50c7e03f43c6828502061c543b184d905921f4c10c84170a3a15b43e884eb04ba096c3ce87ab0b0e004c3ca4587857e0b2408944eb81fe040c38a818f082e0864330858501e61f6c37485e709d61eec26a84d90611147607f87d30cc2133c15f863d0c7e15c42c280fd0f1a0a14081871501e6136416484e90bce15a437487d1031e1f6c12e825b0f3a1eac23c861b09ba044c2854479898e0adc30483ab0cb10ab607e80ff0f1a0a1408187150ec6136413082ad0fa6086420b862508f213a4434861d0c2a105c10c865f098e03cc15b87db0dd2147223cc61d0432105c31286150cbe03fc0818715098e03cc26c82c9056e15b43e8818f0fb60abc374813f08f214762f285a90cb111e637b80ff059213642b687d10c3a04dc07e84cf09d61eec28e862b0c5e176c2c3847915be1f243df857705c636cc30c451d81fe0b2426c856d0fa213ac3dd81030e2a0e2420b82190cbe03f43c680f30a3a1efc32a84bd0113036c044465589aa03fc26c84751b461f22312c0ff01fa04dc26384d905920adc57186af0caa056c31284e90ada1eba312c0fd01fe1e34250865f02061c54079886b0fa2063c1c487db0d721ba431285e690d7136416485688d5f197c07f81030e2a03cc26c85a90d5e13a42f286e90fb621a60c3818f0f3a26443e846af826e2b8c07f84d9059221a2156c61d01fe1d8c09b84d905920ab430a8ae30d5e21a62b68ad90f5f156c3e846af81fe040c38a801500261eec2838794855b131c15b865904c2197c07e80ff0f1a0a1408187150ec603cc26c82c90b5216f43d78079041615a43e8818f047207ce35782ad03e5219e26382b70cad1d8607e80ff02021d7404a8760826f17d426382b70cae04da40fc7d30126207a42ec09308fa20823b1c0fd01fe04043b180930ebd216e26c82c90a0615b209bc4cf057e17d431e80fd01fe056c41d813709b20b242b4894b0a9a0624427c2c9056e05f2422c013107d039e03c820b11b2039a41dc0fd01fe17f42fc8176826f03f407f85f7026e1fea41cca3113b60ccc52042038436080a41bc243037120ce0cb8064904f10941f147fd86920c9a3e5c02500051f0601389168f7b15dc289861a8f730c9c1c583288f2f144c2b886330c311dfe24083648ef70084691438f871e15aa3bac0090b891db625986548ecf06e410d81ba8eaf0d2c19147498a2e25c2291c2910236148c08c44cd871615f4160857d124a13341d8472d87920baa18dc2db094a0c9a01cc42d00720c6c014875514211b7e6b282e886371b8418d80ff0206010c36f46f382b2216a36fc6e106d200e417b83ef0dbd1b8608180fd05920adc0be80548dbf00844ec46db857e0b240b686d88d4703fc07e82bf056e136a01cc6a3020603f407f80250042)) (q (ReplayFast.packedGroup 6 0x145436b8a31020634fc18c832b0a9626f43e88535006203e2044c01501fa03fc05989511296138c28a8a310a9a348203dc015010e03f407f80b3149a0b1415f82c9056e022403d8a27143e060c0bd84930bee071c0da818d09c61454518817d087605e405188b2836b287c16482b702fa05e40da418d89ba03f407f80b3143e021c5268015098e136416482b702fa05e432388af0fca22cc3d183890a9622ac1bc818d064e00bc29f8860838f03f407f80b3149a0b1415f82c9056e11c421887b70147028c4d141b5916614ec29c80bf10c105ee50f82c9056e05f40bd418381fa03fc0598a1f00f6289c5268087011200544e884d5098e0b1415f82c9056e08dc11985fd0bf608544d18431087610dc518851509c605f40ff817903060eac3618a48830704043b584d5058a040c07984d9059215ac47281830712071c47485990be217040da421581fa03fc0598a4d0bf617f403d8a2701120afc05181ff943e0b2415b817d02f223aa0e3c4170c2d027e32185b680f703f407f80b3149a01ec04f823b0042052a04fc01501fa03fc05989db013e039e28a80e186a20c9a04fc2c5057e0b2415b80e080f703f407f80b3149a08ec0438015058a0afc16482b7017e01ec07389da80f703f407f80b3017e0054015807b013e28c205fc14f020603fc02489db006600bc3d9408981fa03fc05985750ade0224513409f829e0d444ed81511afa286a044c0fd01fe02cc5248a1703de2802043c0fd01fe02cc5268103057e133c0e3809f0c76021c2ca85750112289a043c0fd01fe02cc52681c7010e02240dc8a268113040c07e80ff020208ec38e87050e1e1d04397849508e20a3c13185e100f206aa043c2bf099e03f407f80b3149a040c0e3809f0c7602244e8801501e60b24080859d03fe289c11d871d0e461c143878739092a14fc29d84710822021c39e838303c21b240b58d89005602fa0ffc2bf099e03f407f80b3149a040c0e3809f03aa18ea0e3c0fd01fe02cc5268103057e133c39d8753047617e451387510c76064e2ba86e48113053c07e80ff0166293400a82c502060afc26782c9056e027c31d8089143605444ed804901cf0d44070ca310876085c4d140a3837216741d84089857e133c07e80ff01662934081809f0c76053c6be40878e6e17f43a3407b81fa03fc05982c5057e136426782c9056e0c3421d836313460f442b983b0802b03fc0518103002a053c020401581460c7c05186bb057e0b240c9816d010e005407e80ff0166040c267807b0c7a29340448867013f027c2fd85f70e81027e39f85fd0eb1022600a80fd01fe02cc52684cf057e18f40438a4102061cec3a8823b0bf2187c5138753148a15d40e983c7055a168203dc07b01120384043810301fa03fc05980151482131c15b851710d61d3c32c855b013e28f2070c07b01fa03fc05980151a7e28c2044c087002a03f407f80b302060afc26c84cf0592196c3a985690a2e03843a7407b8146021c07e80ff0166005403d8089029503863f18a308113135408180ff09b21b5c1ff8a2d05fa0c1c39a407b81121254051802b010e005407f810302020a1403d80e10e0501ee04484950bea064c05182bf059205b40158087002a03f407f80b3099e039c51885170cb601ec238825f0186111c362868880f70a1424a85f5058a040c07f82b70462085422386c70d5a071c12080e3034201ec03c87130e1a17240ff4215948211bc29540e7857e0b240c9816d010e005407e80ff01660b1408184d9099e0adc1868361042a08c4073846f08da10bc38c871113460f4431f4231820603fc15f84cf0462098412d8a270e321c2c0e9863e81cf0854044849501120a14043801501fa03fc0598a4113a2131c08180f309b20b2415b828d06d615a438b87e30aba157c073871b0d6e1c3432c840b0b921c4a146c01501ca022210ac089050a1254051802b002a0386238825f01861a241b580e48147021c00a80fd01fe02cc5208103057e136426782c913b605bc0ab80a306ca20e439240a381fa03fc0598015010e0b2415f816f1482276c0ab81030e461c9c05185f50e12097c2388089092a0c3415340a382060afc267863d149a17ec3944087802a03f407f80b3010e028c518832b057e133c15b83270646145c31e8a4d0b961aec520810301fe0afc16489db02de00c40ab80670f3a17dc3cf40a38656040c07f830d008620e2043c0fd01fe02cc00a8a4102060abc00a80fd01fe02cc0448a4109b2133c051821514620d940158d3f13a21254295852908de03cc07f810107120f9c33c836f06d61b2c07080e5010e0a8c142868f0eb9085600a80fd01fe02cc08182c9057e064c0b783ff0eea28b20c9c0fd01fe02cc00a86d913b6062c51740a3802a03fc04482bf05921aec0b7879b10fe21bc2388495050a097c07280a30d2d03062f48508811308540c98089018203f407f80b3002a0a3218fc32b0d750abe0a781570082276a146c6070c12290426382b70cb2156c1c38a3c842b064c04484c709b20adc32c85770c32145c4ee86e0813f15dc15f84cf013d064e04482bf099e196c28b80d8831705e450f40d981b21b82044c01501fa03fc05984c7056e2934044813f8cae04de09b85fb0bf2208a09bc6e30fed022607e80ff016600545208a4d099e0afc31e80c10112274441087fb08e2) (ReplayFast.packedGroup 6 0xb2e094810e833f06640cf8044855f09d40b6427783c609dc03842ad844a0a9e20f8d8e8547187c11f8602851f187c2c9428d804a08e40a54285852201a209fc345027d09ae014889e84d30ca43dc84c484cf040407f806e84cb05a40b0806884c705e447a426182f2210212fc23f1a29097600481fe846b07ac3cc423386561dd2118c47f090a0c9a10cc1c11335085604280728427021400e421185ee082e1b486c1065107fe17e82de838f116404e84cd065106d61de88f8831f0c441d1418d875e0f94461418b801e25da0c4c029030f003c001418387de230a0bdc2391a9d05de11d8d4e82b70bf453e413f869e023209dc465002104e61da86d2826f009444f40f987de2152079c3a31a960396216832b064d0386012885881bb03d444140db84b60c72062c6450649030e2b9892681830d2418d40bf8cbe0cea05ec4e5018102ee28a87fc816704ec161813881470c0c396409d8a2e0b2a04dc5811b2d026623e84fe812f0a7c3b6409587320b3a049c2970c19024624482d8811316040dd40878b0206e203bc40f09f1019e00485aa80bb09f4243863c80b711cc19e404988d612fc234403587ea0bd2019c5750b4500c6241863a805f059c08b401989ba0d04174838d064900460198011013600440198019012a02643b080fd01b50066008803301fa03fc3c2810300ed004e00680028023040407f80130ebe040c38a87b5006603f43c6809d002100562dc84e2802700cc033802f002a08d40094015820603f4019806701261c7c00a80ff0cc6197c00c88210a7214ec40380490062273a017c10301fa00cc03380930e3e005426380ff056e061c0c78781003214c429d802f0cae19642bb8618805f040c07e803300ce024c38f818f0032005407f81870f0214f4403853b10ba016c12f851b026e13fc37a82690189004e07e803300ce024c12f876301e603fc15f84cf002612dc25c840b0822105c20a8815102200d4400856d0b0e056c3ed80970bea20ec2cb863a802703f4019806701261d8c00a851b01fe00bc105821904221fc401a87eb055a056c02e805b10ba20ec27f86f50dd61be40438499102a170c00984eb0031021e08180fd0066019c049871f01e61b441c4864b003216a4009405d802a135415f84cf0c4e16643de863a805f03cc033825f0d6202243ed86f70d6a0dbc08180fd0066024c38f80150a36131c07f82b7010e017425a802f00621e043df853f00b618bc2fa813e8113040c07e803300ce024c38f825f002a146c07f838507121efc00c85390a7a016c3c0802f05e1021e35a86b906de02ec02e4067806603f43fb809102061cec08080110edd006607e80ff0fa2024c40e40138066135416285f10ec6040c281850100ce004c00c874280cf03f407f879501261f7a01ac033006a253202dc03301fa03fc0bb403581fa03fc40f4033802a03f407f80b30066276c0338513006a15dc30c861d0f7a1e5c15f82c5148a021c50d805b144e078c0e0825d0b25021e08180ff02ce010202dc5770a2606ec2e384e2806b00d4033857d002a03f407f80b30a2618641d883b50c3a1e5c522810100de06f42c94035858a135400a80670f2e17bc07e80ff0166292415f82c9056e268c0438a0107e2016c01a890d145900d607e80ff0166005403385130066276c0708a310f2e29144e884d5099e0404168803507c626143bb89a7101e250c4d287c7065a105c12f826480b70adc15f80fd01fe02cc16282c91346021c5008a4907e2135400a80670f2e17bc289803313b603845188a4513a2040c267835d074a28b41f1842f086a00d44d3874b101e250c3e385df0bba0a1412f821300b602f2043c4d5098e0fea019c03301fa03fc059801500ce1e5c5228513010e1ff45164087801a00d4193832b05c100d616282bf05920adc1da83bd127a268a019c0fd01fe02cc51880230066037418a403381fa03fc0598a3101fa03fc0598331145a0cac01181030066053c0a482e902e60be41e28054806703f407f80b3066228b4081807b061e021c0198034810f040c07f872700621e7203dc32b0dbd019e42780fd01fe02cc52684c7057e133c15b865700ce18ec03d818b031217f40c485fb11d501ee07e80ff016601ec0c588de80f703f407f80b300f6062c0c4407b81fa03fc05985f903162372033c0fd01fe02cc526807b00ce15d42b78a27149208ec321895080cf01ec04380fd01fe02cc5268067109e161404480fd01fe02cc11b818b0fd2237c051836f09421a6c07240a381fa03fc059810300aa137400a84d5098e136416485f90c8629242728a1f147a15ac1bc817911b61ff43d388dd07ce0c9c5168305005e14fc17d88788113005428d82c501fa0b2408087f70ede2544250828f0112252c0c7838901ca1a6c4768563002613a409e883e811303fc3da80150a36028c438853b0a7a253c49b847d04d600c404440a381fe1ed400a851b01fa02cc05f8267005e14e44a7847d011318c418580c280cf01ec00a808701fa03fc05980670112138c2978531017e21c2033c07b010e03f407f80b3149a03f407f80b300ce17e400a82c9056e028c50f817d02f2237429684e280cf00542c280fd01fe02cc4e8851b0fae138c033833b1389019e00a80fd01fe02cc08185330a6a2634024806713b5028e04485f909c603f407f80b3002a))))) (q (q (q (ReplayFast.packedGroup 6 0xf161e286808d4334540bc822f1a6d1a0603c80d90d760dbc3e589da8cd703fc080866b05c118fe21d831681fb06f4350407981fa01e435d89e880f303f403c80210c62000a31dc43b0f6118c600586308c5f00846898a6a81fb0fec07e41ab8042053207ec1ab01fa03fc317863b029a00e401280b113b518ee0bc89e0898f03f407f84c68c6313cc52941ab80f208bc07e80ff015e1aec27981ab09d2003c31883eb13b518c611f840f13f913a6516823f156106ae531823f143501e615f82b704a203f407f80af0c7e06ac26782bf00f218ec15b8251002210b42748aab145a2ac435686a7154e14542a3814f051913a615f82b704a213a20d5c2bf056e09440088039150e004c0d54079857e0adc12880fd01fe02bc15f82b704a201e408180ff09d2010c4f444e9802200e444f41ab950e18bc4f24079857e0adc1288011007201e40098a8680f318fc008842d0d5a01e45168a4d0356187430141ab802200e46a481ab148214542a340798d5a18fc008842d0d022ac431880790c061454274463180560afc16486308d0318fc356802b057e0b2435785150d0218c6318816a8d031ab4008842d020603fc2a3861d0c061ac40a886808d6335f453146af80560afc164816f03560a340a88d7d14b506ae19b815710dd01e613380fd02022a9c0ab81ab0fc201e43b446ad847208ec526431f863e0e8a32ac3690d0d099e13389d9020603fc3178665141d154e0a8811084cf1ab432a8a0104ce06f42798553141519561338655045e1abc4488a0a8d5f192401c84f30d5e2812342c0fd01fe1a1405846ad940a002c13381bd0d5a0442357c0fd01fe02bc117868c8d5b054450246a388b6192234dc0230ddd1a5e095810a8d1f0ed426b468d82a2052a344c15111f91a1622d845f027519e607f8101121601c2317c62f0d7519961ff80d889b70afc15b84590022136c127465d81fe04041e980708cb70ef40ad44c7885a02c209dc6a3098e04ea32bc14f0d15195607e80ff015d192607e80ff016118fe26382bf099e0adc31f4647845e1a2a322c1ef142d136e07e80ff057e0adc3d084da8c7f095423380108c630784133462f865603fc080894900e118b61ec83dd0119022e04580728c5715ec0db4627845618960ca813c8c47108c039403387c200ca310c1190a3e046a139c27304a9066e0cd80648c2f08fc30ac23b1791122e13c863a807700ec245448d891a18fa13dc19504f518360d685e700da02d2142c21b0509182631985130f2e184c253847f08c507de0fb81cd036d158e00e856305bd0a9e2c083af1aee07440398135054d181e00382ca8bf717ec303843d087e3392303ccef088233822fdcc0717fa10ec5fd45f98bf22f645e7843b179917e66df8441087e31622fbcc99190e0cdc59145e78b020ec2134c23104d117960e581f70b99178e30f85908407022410180868bbf02bc14c81ba8bbb324c30f8c8c8b9b16040db448b891603520e9c57503a606dc29181b88b9715cc2cd83ae8b9315c42d2859f084e089c2f84269883209a22e1c47f0832128c046459b8b360baa2dec8990b4516ee0118331062d0e5e1cb85408b6f0a5412845ab887617fa2cec251052a02c22c1c583068e05c4194459b85da160c1d845298a5205122ccc1e10231165e02980b68b2b1ee42458366878f00341e34587801a188a06ec65d01b9071e28b81c681831454060456d844a078a037c0c700dd15a622f882a8ac70214332427d832a09f40b7455f84de093a2aec6330c21154e11c81a8810707ac1f783a501061bc22a6c2fd05e108560de82148a9702e40de80748a7f15bc367450386e20bca280c5010a0514f63198dba8a070bcc2818120886b0ad4127436f8a2e10d20c7c51706dd05160f580030356051409240a1831e000a041c0a1010514ee1da85a48a7313946d443a185f2176428742d587da0bd416a83a08a6b05e44488965023114c6287819d0ad114a61f78529074114be28a83aa8a5b15bc2f4859e86af06a41ab86028a530b54178452187de345a28ec32b0a8d134e26f86330f2e184c26982b50ce5140e09389f0853f0a7c32c45018ab2155227fc5711b4111b6319846d0f2d13de31985a489d70cc459444e98c3a151a129c43b1add04ee15b84cf057e094c09d448f891e178a26ac4ad0cad111e0f78446898b07ac0f78ca6897706f408844b987720edc35c44a18ade128225bc42d06560c8a25ac5171b5112862f485a2892b05e44ca44938bd2173223cc5e90236168c02ec05d0b4111c609f808d08960c8a237c5171ac511b6308846b852e1962234c48906cd11960f5891e8673089c19c444796ca07ac5f443578c3a06f42d242d986ae0b6221bc45f01cd063e000818f05c110d622f8326886308e468a40f1852a03c2189c313074910be0888143828606a220ac2f1175d104619788b8881f002c1f5440b866e056401b43fb801a0fae010800287cf0cdc170423d887e08f435343c7866e28621e2c01f00050e664f7812287130fd40f78082870b04f408a43838ab60de609784f686df117c19442ab86560aac179435f847e1a3219dc15305190cb6603823919890c7e1da831c8417082c3b8431d9aca0b9a18dc23d1a9d0c4617e8886861f0bf4179405780ae006a185c2fb119e22e429084f685e30fbc17a42d986be0232167c0c700e1) (q (ReplayFast.packedGroup 6 0x146c2fa84ff0b7216fc2ae83050abe113405680ab0ca60d8c40b88090f16206c3ff8819101e0dec331849d081a026203fc5710c66167c289854107ca157c00a80930ae218cc2cf89f5011e06540c885eb0a2616a42a0851b0b0a17d42ae8435089a115c055808d0ca6040c1bd807f0b82138a03fc11d080e038c03f82890516077a03fc40701ea126c03f856512120bbc48a40e3880e038c0ef80f50936159448a88a50aa224a20efc1df0f05038e071828905170a2c22486fd1baa0a5c40182ef10190a5e23a8628851320b405f879281c7101c07a849b05121594071829706d611dc2cd82a90d6d04762f9849b0cbe01fc14480e30d321a7435486ff0892214c08e88d28cbf1eb405f89188be71e2405f88128acb197c23a85648abf024c0b082b50ae218cc2cf85130abe135c6bf85f30b7215721cbc4c909a20d8a182c30507220e5a328c1d50abd17ce240846309860d8a2b2c6c91baa18a229ec4bf090211b2269c5130c6615c40cc811f00d2186430986510c9e113426984d10aca17c2269c5f30ad510d628986330ae2184c2ae8481095202b423144278902128c0464305884e0c1214bc7c50fba15443d441df8fde1fb43f9849706fe197c04c409389ee07540ef86bb09ee07540ef853d0a2618cc2a183930ae2167c14b8481011a17b421585eb09c6024c30984d308691b4623b84750f9d134e05580708127144c04984d2852f144c31985710b3e15743cb8297002a196235dc53d0a2618cc2a183930ae2167c27b822709821b442ae86510d76159c03446d18a7a144c3198543072615c42cf8457094e184c27184fb086b10d42b546cf88a20232057c0c9048602ba24cc499075d03061a482db01820e32292c55b0a490e3617682e9071a0f12363c2fb05562862362c4550ead1b0e06380408bfb17f42ab46c18982132446846bb8c9a17c4161856a8d73313c0978c2a845b10ac11685f08a671224299863c87fb130c26883fc8d6b0d0404644f78ae213da358ca0d03a208346ec455d8ae2144c2ae462783c235f42cc86270b4513562e985cf052e1352357c1d1041a06da356c4e10b451aae26f85a28d470acc15d81cd04a10f9e00683e68d0b0bec2e888c28d031604267467f8afa133a33cc1d50d2119de0e88dc68a4708ec353429985220a64057429d8a460a74057466b818e3652332c1ef034d19760348267048304cc08b41a38cfe0bb206dc25b0346036c3558240850b09b41424653894a0e2c04644fd8ca6129c25683ac890f17a42b784a1090e1682249c4e509250b261e98d8509c20c9c16482ea85c70fbc3be42c985c60ec41d684e10591088611085c109f9192e2ba85a3078601cc1168d9089fb13f44214649866e1dd2318c83506a20e020a4c151029106be0bc8a2e835b06b40d789728c5f07b4366462d845204f2310c2e905d60e2c1e2427784ee01ca2e8c3e5136a0b7a179c2bd0586078a169c2f305a60b7219fc23b067d16b603080428a0b284c0384499855a01c2185c1310615122e3ab834b06d21b7a199c3330d49112624c85ac806300c4245827f00e9082628b844883eb011406a411d841204740fa44ed879a0bb20b8c29102e111f62b984ec813303dc23e8a5f013106760ce85050ba1183618182ea8be717b404645e1845a10ac6c745cb890a0e440464039872a00e22e1c42b045a17ba2d6c5b10c95166e24d807f0bc116262bc85ac8b0717cc059813d032a35f2291c26d052601a228fc1a909e70e8c2c6860289d30d2c06243c9879210a417542d987a20b6226dcb8b07da2e0a224c449064d13660a88b28899f0f4c0e944cd88ba37bc306884884e302c41388250898f00a40108b22895712a4257888a88e30c0417443ff8afa36820e9c3ff075d004600881d287ff00442cd43c5802218b2134c01104d10b6600885ca859b00442e1428580220a12164c0110b050b160088620857f004416c42b7802211c20e3c011038d04fe008813e84cb00441324267802219da0afc01102bd0836008852283f7004426641718022147a09dc0110955031600880c4802f004400b411f80220832081c01103f503fe008817081b3004408f409d802237aa046c011011901a60088068807b00241884039807a20ca008c13b0072192400880ff020603641ff813b004a0272127c371059904ee001801101fe040c33283c5000a04ec00389de8277004416282bf05920adc32e84f3000a26ac12782e90276004417583b504ce27344fc424f856e0b14008865d057e0b2400289ab049e099a09dc4e502750f160028011058a0afc16482b70cba26ac4f98267073f0bfc178413b827615dc26c84cf096a36841b2424f85f20bc203cc3b50cd900460088009002201e4195866a813b00844ed401181b20e7c001809d085a004415f82b7078a27a4318824e878b01e41a886db078a13cc54343c5813a10b400882bf056e0684127c685049d0e7e0128a2d098e0272080c3291aea222a04ec079013a27a436c80d906a22a9c0a7867915420cac07f810100e20f5455586a51562136c27986da813b027433c8aa1099e136403c802b06c60d9c28a84590b120f943a68328813b133c26c807900560d8c33c8aa10d4613a43174079873e01e406c82670dc202741b4877115410e7e004807901b20dbc13382c5057e0b2415b83c5073e027421687551345) (ReplayFast.packedGroup 6 0x160c00a45cf8446173c5fe83ff0b81173e11185cf0bb7062411145cf979e172e1ff85c887e70fcc5f245c987e62f4a2e1c1530052359a2e0c3f3180116fe09489be8b730f8400a446d86ba2282111cb5d08da120c11145b5837a181a2c1c3b511f1136e26d88f888db2fec2368c0d007a088a236c46d0b062fec2b785b9181616d403345b9801207fc1da856488db088c5fd8bcd08da196c606446d979a2f7c2c18bfb0b72302c2b7846c8b7304a42dc81228b7b0aec6ca45b98bd213942b781e512ae174a2dac3b50c4d15ae1f6888e84472f7c5ae822308ca15aa2d1c00905bd167e0de86648b07303c5fd82fd0b05166e1da82de8b0700d45ae456b98122fbc1068223844630242bc856b075e0ed41118c090af22f34267815b17f5088e5e68223181e160c606891116b9088e5e68c090ad62fbc26b8223000e30242b58bef09ae0ed40ff4583981215ac23e446d85f6003c23682f305be17640de83b50b4515ae4ab8bfb07ca250460445678382181a2b2c1e109410e8609185b505ea049c1d0428583ca19e2106c1d1010f1734106808684470f4c5fd40bd89ca0ffc25a85770c6617a405e82cd0a7e143c2b3828504da088c2e7864f00d1157e45f83ef16a915761f283ef075e2f3a2a8c32b120111a617c8034864f0c9c3dc846889630acc2a882910c561a4425845518566371c0c984b18b86188c2f7448f83da07ac5d9444986e223ca138c271016d06fe33081c1037e123a1ebc43b08822fc2134c579076209a46c141ad8aba12c40d643d18fea32ea07fc3d71a5d030e1e880c301fe0b9a1bac37508910e3619183770719153e668861f1995152629e83d3090212946ed454589be1aac2a2859e89ff120427f4279812218f413c811a8a8b09e431e453d87a60eb2298c19b0606188227fc48507590f3626f84ce817f02fc5a7815118c502fe0ab80be868702341e6835a83370d1c35a409586860c92032c06503360254161891289f70d241c6883489ef145419344db91aa2622269c43b074610ec1da89388967131c33a44ad8af2133a24dc1530af61b72098c6b9093604c4645412f96fe04bc5d044a3837609b40db434d82ae0a321a1c34d06860232196c32d047e08ec5f6449d800a001c587449b82521ae2120c24100d112660948902892712ec250448d8ae218d42d0448385e223543364109821206a223dc14f06bd11de30e899e88eb176c236c13113410a2e0ea828a88c70fb43be444d839e20da0a1c00f0006050c4f5442788be02da20fc41f084d03c610f8d8e814f015407880a7008508c6118842108930ddc04644478a2a35fa21ac12f13a50e5e0bc8dce84ff09fc246438f86960dba1bdc06b03ae3644175436b8a6214221b1c49900e90ce60e082f280ef0bfc0978076860b07440b8c6771aee18ac0b8811a85e704c4003810e8063120c018429d856a0a72166c60900290aa61ed85bc80ff111c03f429f8456160a0d6c51303590a5e014880485170f84325408b83ae022a144c2470bbd0a0e360822684eb116c164422d8ade124a019c1d5006505c610e8170844f120432941fd8842172a0efc4b3053d06b62b8846c833b17a42b7859f04f212820b5c2c706ba059c0178405033a151408b82ed05d219c40ce8548823b0ff416641038472053207acafd03d62cea071c3db0029037631985a081b704a44e940bf82a62c4a056c2f31b29027614180da8133136c1fa83ef194d024e5dd81ed172501fe5ab81ed16c900562b886330a26167c0498015033201fc27184fb071d01fe049801509ee09d42b886330b3e089c0cc806909a6144c27184fb0ad6132c26184d10be2193c2df855d04ea07841d7816b106a118a00ac5710c6613dc289859f002a14b42a085ed0132037430c86130ce60ad4049827500fd02662b880150c6614b42898099013a1574256846c813b02642b886330b3e00542f6852d017d02662b886330b3e13dc11380930a26150400b80e3068618cc28985410ae2167c00a85ed0a5a02b404e80930072026402a40e3812618cc2898541002a14b405685710b3e17b404680e309ee089c04e801700720152071c47b0952157206ec619094e184a04ec38b0ca602742ae40bf8946100a056c5130ae214f204cc0150c66144c2a0857108f60ebc21a4059835a25cc14881fc802f0a4c00b40158c66144c2a084f7012609d42b8859f044e00542f8822d0b92130404c80ad06a2196415a8058815b024c1e18397007e01c204cc6330a2615c4309855d0b3e13dc11380150be2134426485c9067215040498099056a0584328845f07860d8a04cc6330a2615c4309855d0982132427b859f044e047c04c8351075e118a04cc4f7012609d402c407f857e016200ac5710c66167c2f084f70ae218cc2cf809304ea089c28985410bd601fc00a80690c9e13dc2b886330b3e089c2898613012609d4034824b106201c203fc343069a0234229864d0ab9005604982b50ae218cc2cf85eb0a26150427b801506b20d4c046864d0c26157422b8650802b15c4319859f0a2601fc00a861280ff15c428984e3013201fc049819102c215c4319859f0bd616a428985410a3616142fa85b90b7e1574182855f089a02ac329808f06c60dec05689a912ea26ec368840d01b902b605f87c30f9a153c3d2409980fe024c0b085710c66167c2f585130a82))) (q (ReplayFast.packedGroup 6 0x9da024c025009106d61a480bb05b610b41b4831e835b349c16d41a385fa0b4a0bfc4591371012611c804882eb0094431412b82a604ac46740198cf634bc27880190461042628b87b90652137c27281ad064e0d9c30c8611097e11aa06fc2230a5a042406f8be28213042413081090446037c1b8817502f206245368bff161235941634129825226da00ec0df003a137c111817f0a5a133c5ff417f8bb6042611180df17a2140c1b882f905f62f2c34a82e881bf00742728223036a037c08484e502fe070a06fc1b50446007427280df02132fa447d8be081bf088c00e84e5036a068c06f81f100520dc4084849883e305fc11141c38742309a0dac01d079a037a0bfc17906e21e642ab85b11a2d037e111801d01be05fa0d1cbd711f62f3a0bfc4e502fe06240da417f978e2f5c3cc81f116a9037e111801d09ca037c0bf8189180a23ec5fe417f81be00742728bd70b062f3a06fc223003a05fc272826b17ba301406f8bec8317054436e417f8446043e1b88d1707ca1242084c3e10345041e0148106817b24ec1e982ed05f20cac0148317085a24fc29e409d8052054c00386dc8093000c084814a803b088c00e8049013a02f4014821917d5041e1b885b28093007408385771b422f945e38877009102f600e8107013a12b45f040b383820a9204ec01d178e176c5ee4049803a2f8c0838577178e088c0248bdd1b422f940148153052e23dc19582e905f2140a024c223001e012404e831317cd02761118215017a2f92024c5f5144228745f083ff17ca01240c58be680930ffc10a8be4803b00741cd810f020e16a4111809d075e0fcc024832f0abe0cbc09580b3024604840bf83f9087601341bc417f850e28a45128bf505e621b417f8207038605fc17881f2865f0cbc5e843f9867230921f9c01d07e609842af43f3820e15dc6d0810f02ea088a1d7c09d0446041c087856f075e21941118bc917b208ec69243af9b4205d4130856686f308ec41f427387c200cc0ea8193096209cc2d241bf86ba0bb20c2c3e103aa182c0c9417597a2170c60d409d820e007408783f30abe2f4200ec10f020e16a404e8175179e28d46088bf102560484091828703ce04ac00382ff05e600741bc84f9082e06140df42c18af20b020bac107095a05d204ec10f02ea041c1118533075e30442aa8a39146a15ec2fa8da1182600a404e43af820e15ec0ba855d05830f4c6c283af07ca0fe417a846705f20b04173455d820e15ec6d0810f0b82170c11145338af62f3c5e88b5507a6157445f452d85fe140a0cec3ab0e660f840ce85330a59159e5e9853b82f211161b8898286af15ec26a81ba82eb11142df81750a760d5c2b38bcb17fe2fb419c8c028acf088c0c4856686af16fc2228175020e088c2b783571796301c5ff812b14b20f946ad81e50ba617644d04357820e15bc2df84450a76088c0c4839b17b217e45e483a3076a18541ab453b82ea11142df839b020e088c29d8bcb0bf6301c5ff857b1ab629640f283e50bae190439886048a77041c2df84450a760fcc2b3c39b0bf235bc5ea453b8b7e041c2228223031215ec1cd8bd90bf207540c9822f0c06187429d83a282eb11142df8107044605d45e585cb17da16ac2b38c028b5716ac60345cb97960fce2bd83f28b57183c52c83b507ca14b4116861d0c8216aa2e4c1eb0fcd0b5e014863f00060b5c30745bf82ea2f2c0878bff025616fc5f6812303d62d6a2dfc175020e2f2c5fe857907e505d622285db02e915561d08c1882eb088c1d08bd8813b04ac0a98121024605d434b809d0295124e0a986dc888b043c0838577088a088a248c67d111511162718513088a30042aa8bfe888b081460d841d86e22252197cbf30ace3072166c3710a01062e197818b1bf6107469f83bf07820dfc2488444821f043c1114215801e054c24983b5031502f60078015017a0ed417c82de821f0dc40bc8500820f041c5e388650445041e10a8bd7020e2fdc03f87e6820f0b3410a8c2717ae041c145810f184513ce1f78a58821f088c3408c17087604a400387e703ca043c0de81b3045e13ca10cc63f116e183a10ac10709b6041c2e485cb0b7e0864094800712760f4c17c801d042a043a2dfc2d90b7e2fc22e5c681025226dc5af45c9859a041c1118bd90b9210ec014890f062d17265e7810712760be401a8b548433305410c8bf08aab156c1b881790aa9170621a8c1a8933308c09480070fce043c0f281bd038237645fb42cd81b60b321f9c129000e1f9c373810e859b041c5eb8223059a136c5e742cd8b962f5a083c2cd020e088c0dacbdd180a06d460343a186e205e4014814d0bfa0c62166c26b044506d60bc83710dd9041e08381b5059a2f745e58bff03ca356a166c1b5020e088c0c481e5178e1b345e841b5820e0b340da8bdd180a07941f683a0836b088c2b581b486270ef405042cd8446173c5eb8c05182e15f41ff8c1f001e00a44e541078446041c60281b583122f5a083c223020e2f741668be107e60fb418981b517cd0c4e44e8014859b0ffc1f941078b9e088c2c182cd093206245f683ed03da069c091810700060c4c17b44998b06088c2e08dd9037a1262166c2230bb617245f681ed059a217c60145c98afe06ec1178d248b07088c5e585830b910b361cd8571059a08bc6a8458387da160c42a8bd48b07) (q (ReplayFast.packedGroup 6 0x6741a58179024a07b40d58b1a8547020c0ce83c305b2311c17c8989187d0a1618680ab046a07241f082ed06922dd418680ab063a0bfc1c141c9850a00640e48c29186a0adc1518c390a2e05fc29c82db185d0a8e11d861f0c02190c61b8b69095a120c61741c9818205e4041828500320a8c0e48c71086222245ec81fb163907261428019054605e411a838103922d521c0c019050a0a8c11a81fb07022bba151cc43010631240bc825f11122f240fd8b0c850b0a1461a82a3056f030461942a3861a02ac61882a3187205fc1cf42a384761a9c30f842d0a4a0cac1c64285861a02ac21a831c806710fc151401980320adc2bd8033061a068405584e508de133c1c38515093a0a14245cd2f076a1de4245449d985e2f3c17bc25f18cd0ade08480c10032068418680ab03f60674142c4e5050a0bdc15b8c3908d706bc58e42f783ea2c5a15bc61f056e07943cc81f516150ade31582f706ad0a160fa8b1880330adc34084fb05160a14041851708de2f1c00c80250d662c2a142c4db17ae31d46398285087e1a9c0608c6e856f13540fd80c10d0213ec26d82b6870300845b4849d16e90ade61b853318dd07ee1a581fb0cf60e04180846b056d14ce0d78b1a89f730bc632826316e113560d0830d015511ae1bb86c488b317a426a40c38692086c06142f7837a17642c842db89b630da142cc75047e2f5a12ec45905ed030e06182da815711ac2ae846b010602ac299843508d502ae235825d09f610d40bc80ab189e002417e82df077a04941428c6889db0cac35240ab82f204940f280ab037615ec2768c6a815705e41178d13028e00840a78b150696122c055804684bb11ac2ae855508d6157c12e84fb886a310212ec45b0bce0ed42b184fb04ba313a27dc56308b6222c1f288c309f5158e22d83d30bcd157e21a8c608aab11ac2aa855d886a316a2abc3d31a5d15562aa846a812b14541ba80948aab020c21a853397a2097c636439f985e30c41cf8b6888d730c46148b6905fe11ac1788c2e88d730c4299846b117d14ce61882ff18560c9c262c2f507ca1a3c16f4093898a024c5c1453198ba316c3178c3c8a07003c0068b0a89d7264c27544fb8262274a0bec2c302f913c611f877a89db098c21a8b7289c7054c1af44b184c62db224ec1571acd1266014802504451246014802116911226070822288f300240a2446b87ca1a7a233c2d91935040622d810088b30f941d6441796de036c5c0439780120e5a205cc2b00162c821ffc00710f90fe60028b0487e700240028b20879b00240038c3a864f001c19343af80122dfa1d3c009000a2bd21cdc00918ed0e5e0028b3086f300140048b4486cf00140048b42865f00145974329992200345964327801230aa190c1190c4a046a13dc11904f6046a18fc1d702310c7611a8b728633264c18a43138b5e16420ecc57303c207641ea82a9148d0ae62b78478819713240654273801a102a019c03304e50a76159829c84f3122413c421b868e13b208ec3a7023907de2bd81f6822700242b140598436016207bc0f70225032e06582b8860726245bc42f383b63642177c66905cf012c36142d3851209944918068858f115c07580b085570ed442b426186e2211a110c3711a2e229c18c4209876a0b3a103c6d300de0d74413418592ae11f2019c57f0066061433c83c30442375a07fc3710f8102fe17788868177054c0474083838e02ec04180ff040e318405f8bcf031e10dc1b4839718c502fe21880be840f03fc0f880bb010607ec10a8c4c83f70c0c33d40ff810602ec0fa8b12817f02ec0418c3f041204245e740bb810603fc10380bb08be0dbc1a5818f03f60cac3ba85c9173d02ee103845f031e0dbc0fd836901060aac1638261017602fc5a68397169d02fe041820708be063c1b781fb058e0aac13080bb017e0084005818f06de117c1958053130e02c2130c26119cd0b1e155820708be063c1b781fb06ee020c298868916810aae1188207838e05d40418517042a2ff42078b07040e07c207fc08301fe063c1b7845f021207ec0bc8231197a0d2c5368b3481ff071c0ba80830a2e2fc42bf821517fa1a24583801909c5020e07f808306de0cac1a580db02121dd461d823516d90a1e11a8ba2846308cc1b7408381fe020c28b80db04622f2c27883690ee22d52118c08301b603fc0f88b550a5200f45e48bd50afe075415441c397aa0a1409240ff81b608c40c7836f021203fc1a482870386001415541c3961a05e40e1428786d20a1c1f582ab846a2bba0d7c157035d03fe07f82978012127207fc0db04620dbc22f810901fe0fac587852915dd03fe1958b0d1876003450c8c4101fe22f462242318106036c580800501b6020c1f58b0083eb008435941c39112310a084c45f031e09342cb40ff8a2e04246eb408f8afe1b72041c083073608c40f884c109a2132410481a1011e145c1a584f101fe13ec1e28321009e0b9c06881c303e9020e1cd820902ea145c04181f316d908c61cd820902ea1f2c11c80050de22bba104c1750a2e08c461f8209042a30ec2788369050f1dc45b5420982ea08c41048b0c84170fbc10542318afe1a82108c3ed0421085628b81f2841300143e54207869613c41ec8369063907ce17e82ab0ee907c628b81f1064a0ca4229813e83e30ddc1ba813f0411070e214816d0586) (ReplayFast.packedGroup 6 0xbb410482f9076a086467c824f1825086630784148413341467f8d0d0daa30820fdcbc308ca33720d7c019035e146c25781fb09f6082421a8cd28413120c21a8b9483f711042418435177d06be09a851b0432082413c831f0882146c09a8279035e119427581fb03922be20d7c519035e2cd228cc1fb04be2fc218fc31f0a3604d413c848309f614642a5c1af15e514660fd825f16b10c7e28d813504f20c7c23280e116ce07ec0fa8afe863f120c5cd427983a2365413d834b018a138435781b8846b0b946bb421984f20c7a104c51b046a086425784410a96146c10c8235095e110428c846519ae331c30f82091096075c59a811909a708a40374235843208d424184d30a9310d45d6423589062ed42968bbe8433086411a84410a92152e27583d68a93086411a8441026a14642a48465198d1526395820999ae187c4258b35018e36540de837b0412164a28ccb9317562ee411d80290c3e1a9c216884b02962be40a780c71056046c058826d0b6d110666d8465177908d609a851b060a07446bb8d95024e09ec0638235088212e65d589b719f5110625c89b71a0e110460b44b997722d7c220c44106e508d65de89b71a11086611a84b90a32126410c8223087e08fc3538ccd0de22ec228cc51909a614ce24181f515ed146609a80c71b2a06f40ee865d01d219a4058822f085a1a9c0d48b9909e6333225cc235097214642418bb50a3f0a1457f4519826a031c6ca81bd03ba0dec32e82cf01d20ed4334822f035219b45cd4235826a146c0e88d7702363654093814f04f6031c11a45078c1e0d7c1114235824607940d9822f0469140e014849489f708ec29a44ed931606ca275c0e109ab11945af44b9897211945b388bb17690f5e66b8cc717e208fc1eb86a68973334445d8bf880ef333c03b8cc88963340c67e862f19a10c7e6be8599063e065431644af83a2046c08c8321032a087411482b3057605bc0d9806f04a90dce09186a703ca0dca13cc3e10786166439981e10a0e09e42d341ad89a206b206ec57101b9127e16884ea81270684049449d8a92351a1fcc00907f1102e281840a863f07846ee4135826a0c7a07dc0fb093d11be1da80a488d708ec21d851e888f08ec28f40a1801202821acc35907ba0bb2218c327000510661e2860d01190fd61fa88be876316040a3439f805208820c5c00b03150e362c084928707235c35243818aea124a1b9c22f0365029611c80a50a9606a21b6c3eb16610dae2bc8146827304e40ad434989c2051a0dfc3d3037d0d0e1a48d46864712640014295852a07a218ec2cf0ada1b4a179c3e107861b4c17982ce860715cc1ea8362855f05b415785bc815b0b0c05642f788520c22156c6d3084a01ba151c34906dd0a5e28b845f06de165405a426984d633ca131c147197d076e051834281bb076c06e42358932052a119c3710d3507b6075846083d3094413685bc83cf0084346418b8042062a0e1c45b04d106ae26484c108c105362be81478012020e17e85d105e900660a38083003200a44bd826b18ae0e8461541478106051c0d58b6f0012070c0a68c3c838708d461641ab828e00240418147029a020c0d581c7038631245e486171a2a30a20e1c1c3046a000c0128bc683871f2c5aa41ab8106051c0d584e104661bea0d5c45b05fa166c1d8414d85fa13120a3c0830032051c0008c4b052e071c62b897f185605346b3822f047e053c1778bca828f312c5b6831d0342071c62b8c2b0156098c12f817918aa2f2c272845b0bce222c2c4841900060084587813f06460da42804137860e0daa041c019010609ac1b88c4d0ee22db2041c019028e079c0d58137179e30bc04182f6826f04dc00487cb178e00f40bc81c2826f04dc5aa8bc90a522f1a0f3cc4b179630ac041825f18ad051e00c8147189606ae62c82fd05e22dba0a3c019028d05562728446828f051c0aa8c4d00122dc417e8c2f04c631942bd81f51626031c22681f705ba0a24034832b00be010a0aac14702aa153443e82fd03ea2bbc063830303ee36540ea888716ed05560a38109034230ac05584b118aa13940fa8b0f02aa111c62841558af6315c0fb844d018e365414481d500d2314c02f892303da010a0a3c381028e30fc1518c2e828f08c40d580c7028e2dac61480ab007a19b41318179188a0ed40928c4700e21b4c0f284e50ade17a415685d2828f0bf41788b6916f605e411d812503ce07a41878179140e280c17e800906d20dcc1b6883516ea274c16f812d028e055425c41ab85fa06ac1788b6a83570bc45b48aef03562dea1c0cb6d063b30ec11a8c2a835705e411d81aa823b047420184af0161006603d801883db053c2764019803207b461e8b6f063a12640108b11185a02ac0bc80c70706098c62e857b089a0a241c043839a6a37ba1c0c1ed003230f41318c5d03ee0e1c034851902c2248a18ecc3d185a05e400180051622359c0a6814f045e0bbc11186bd18be34d46dc42ff804e007216dc3d3056f154417642a3846a2dc2142c0230d6507b60f6807b86e201ea0f6c019185a08d45b7407b80f61a1a0e4c02102ae19d20d6c5ed06d506761f6809e8187187c2934019839200641e182d905f230bc1788b6880330724041828500320674638852f018631d40d68c66833b020c399834b08d50066142808303920064151823b0e66)))) (q (q (ReplayFast.packedGroup 6 0x6f40e883d08027004c014889f0075004e00981d10232049c1828133169226dc57b413387f600ee00981d10232049c1828023007633b44db8b9e8077008c0388013060a00ec0998b45168618ec57a4133850a00ee01181f5167d004e09b803b002633342248b38802701c409983bd0cda2e44014825300262cf209bc03b026e04f41fd8b50827b01c409b803b027a0fec16b8b52827b0fec5a34137807604dc232813b87f62be209bc071077a04dc014860f08ca004c57f413787f6119457b403b80e2008c01d8cf519d6338c21d8755174900ee03880230076331465d8cbd09e62e3a01dc071004600ec59f8b4108d62d1201dc03b024301c40118cef0e562e7a01dc021007611ac011807106f2000a01dc0230075013e41a804f0ccd026e0ca816f04fa0aec29f813c80e301c40e38071026e13340e884990b9a079404d822f024104de038857d004604dc0a3813b08ca0e7c094413b873e2e7209bc0710afa051c011813704c614ec65d4137873e00ea054c499092901c6358807081273494670407180e204dc0498495004a00845f88b35031e117c0544137812601c4099c503198d024e3588092825f01a408f80f581d219a2049c50301ea024c28981f300e2024c094c9d3024e040c0178b32812703d40388093042a049666481831721024e07a821500e2008c09280930ad6333a092cccd01f303e45c841218296053c1cc40f58a0601c401186b11976145c1058b8e80e301c4090851703e603d2090c0f50f3207ac135854881eb008c3cc89d303d604ba038c071017f0b942cc40938b3204cc0f0813509ca12842f483db091a01a4327822d07fa04da038c07101ea048404983fb0a6a08bc11c826b017e14a44c78afd086e2d9207ac12101ea024e049879881eb06841fd8535045e08e409481250a2e247c10880f50ad201fa094c179004611143378268824b14d411c822f07f602fa090c023131e11945d340718aee104c03840bf844611945d88af7105e35ba038c4e5096a01c42728179017e0b3408bc465175502fe0bc84e5059a05e42328501092a00045d880bf10a901c627284b5004605e401d8445050d00ee2328b9c804700ec33f80db003201c401d86b100460314077811700f6331a08bc483172222ec5ac402380761ac40388023166a040e0108494804700ec08180c10d6201c42418af31722008c130410380761ac403881030a2e0824105854a820700ec35880710412120c5798233172101c606d80710031035606382c701160f141ad82cf05d6106417b407180e200ec06a80ef8a2e13a206ac071007603bc062c0c7058e028e04583c50145022e1aa85ac80e300ec06d807101aa0062038c0db003200ec038808b082a00ec038808b018a00a429940c584c214ca045c45f0a2e0dbc0c787b9068e0ddc0298375078a02dc045822f04962244162407181b6006403880c509aa024c69840c589b603842328b6480e300ec0778517018203140388539068e0d041e282eb05ee1412077c07b091103562b880d507c2189a06ac3e1078616640f089c280e315dc25f84530c9a1d22032c15f048100fe091812103ca05cc150403b807e0f4c01d806500e2028e167837b0da501c6032803f07a60d6c6a3834b05d60e4403883090836040a038c03b007e351c1e9806500ee0dec0388831022e049c0ee81d7041a0134256820105d60e440ed865d01de13f46bc82a080ef351c08d88311a99019601f803b07a60bac6a383910656083425680d500ca0c2413b841b00e614f40de842d1a7e01dc258848f0249019601f803b1a8e0f4c17584ad0722028c26784df05b2019409483d305d6351c1c8820d01961064075845104e202dc1d6829302760152094c03f07a60bac6a382f9080624fc27f41258476069206ac3d3043609d406a403b807e1a0401f82d907a60bfc13c821901a60aec18e803b0206351c1aa82eb08360c22081c3d31276351c6e6835513c500ee01f893b05f224fc01f82ff07a60b6413c821905760c7416080d305da028c12c803b024a24ec180808d0a7a1274254805502e614f421683d305da0cac00e84990205049649d83010146023417c893f05fe14f424e84a900aa05cc0fd8125025109e601f82ff07a60c7c13c84cf06b2351c1a982eb0af20cac2048309083614f42168d3f0a6110262048418863f00fc1e9831f04f2351c1a982eb05ee16d40394279807e0bfc13c83e5128109e649d8d47072209e218fc03f1276028c180831f06b20234204c40301d6114413882b30431100e1e980d58a0a03546c8431f807e12b449d830107a60bb405182ff0812100c13c4103862e040c61e4125891e049217fc3d3043609d410c855701ab0aec28280d5044a01d213ccd470efe14f213bc2f71275086616c83d304ee0f246c741fb87a60bb4195893b060213fc29e8419085a114417f831682532e440948cce835f07ec20c403f807e030413d81af04f2119418f41af84f600fc0b581af043110562328bab050a2be218fc27b007e06bc0b58cc7050a2cd20d7c23504f500fe13d8105035e00fa13dc0db003109e603d8baa8433086413c84fb03ea2d2a13cc1f51665086610c84fb0a42147a10cc1070a422e6a0fdc35308e100fe01f81fb09f6082666a8483172d00fe01f84af026a09e201fc4af026a074408d83051b2a09ec01f80c705d2) (q (ReplayFast.packedGroup 6 0x2f72081c103022e04846448ca3040a3252090c00702423264091c26b191904860a98111037a1b4c3ec83b5045e19b40a580291701045e081811719120bf40a182ab14f9045e0038003022e06f42174117818e1b4c0378d950fb2109415981f103d1040e003810302271f2c5f04103800e1f2c5ee854d16ad02461de80908203070423340fb993e0c6c64d40f9964e225459040e58aae2bc203ac67903aa064c14886d300ea034412a40d3818e0c0a066c04b00c21b3c05840a789ca1162038c1f70af2116c038844d018e222c415858900d202c41fb805f00a2014c09f80a6817f145408040a9802609ea04dc1bd076a0a3a048c2e101ca0e8a03ecdc9036501c62c0804d83f2013202ec08703961972022c047008a033402f8068809b091c0dd403f804a0084582401380260834011803f009a01c4662805d074232ea02ec023007e004c0268071198a017401d807d04be2fb202ec023007e0134091405780120bf41a4851d05b9013602680fb0026002417e888f05be0f941da83ad00ae0c8a026c03f01f601341358128809b017417e804c80fb116c049404d840a161c59b403f804600fc0268465086a2e82026c03f08ca0134070843516c101360098071007e013407c809300af031c004814705fa0ea416e82cf0656021402b8042809b004c07d81470af2026a01fc023007e01c400981d9026a11945d480e104762d6c6a88ba70036013401d8093018e11440548d94809b008c090403f802602fc0ec80d3007601c4048804d026a008c07d807d003600240a382fd09be0b7c44782dd076a0f941958dcd075a130c26084a7095217bc18385090a1e067c093803f00d102fe04880bf01f701f40f940bf8932008c07083f900050246038801303b2024401d8093026a031c6ca8009028e0bf426f83a905ba0b3c19585e11b22213441e850e8153031c06584dd09c20d8c1e5808d00c21b0c021883d07220e4c28640918026032c03e801b0122026e0118465074e000c4c784908123116c3b9836906ea0f2c12e407d8692004a02ecccb0c922cca017c34903e5006e2bc8386802708d40178013004605cc65e4013805e004c038809b1726006c66b8d7d0b32049c4db8cd900ba059c048401b85fa0024546830f05be068c1e083bf0a2a0b744478cd5066a125c4e98799020604b403e80fb0035026e01780bf002601c4054804f0012044c0a2823b17722edc04d830e815300240544113828a2ef2054c1450275026e3ba8369096e1a9a017c013005e026c2cc812703c201c401180a9171e048c202805d136e330a054c599024e078403880230152101402e89bf07762e9a054c02300e216640938091137e2e9c1b38144813700bc2cc812703c20bf408940919afa16640f0856f013614bc15485150c4e0a7c1ef85a106ea0244192405d83c216646be856f05720172017c117004600bc5c780710046048c01d8cc505c60fbc5f680a90749048e1cb836c805f045c0388023024604dc03880230476285c0d481eb037a2e94223843f005e2d6a091c12103d6051450b8378824307d457a4117822e00f42a68b98822f045c01d852900e2008c07081211ade10b404984fb16cd04865e28b630476224401741178a52008c1d3800300420c4457d40f9857a0aec0ee80f880bb0c84313822b00b9004e05f801281f3058c1c240a188de0e8a017c6d300de10941f1847f090a024c0b1884c8027004c01780f903a20c1408c80a1022e00a40e8811b029e0464093814b045e13b208bc1270971028608b80a1005201c40e884050232049c1828121087634cc685863b1781048668789b71789045e0e88119024e0c1408b8d01136e2ec208bc1d1023604641828071077a045c1de814f03a235bc283842d00de20ac114824704cd045e47c8d0281f304f40178117005203e40918013007601c40af8cd502ce097c0908bf082bf34cc05483d6827b045c09181338052049611d88508243024c449884c822f03e408b8cc681f300bc09182d7005e048c0098121080a06f407c87f5199903e620281bd0fea03e2090c121199a11945d84121805e048c0098071077a1a0c11181210a9e267c0de81330249048601d807108ca04845d7412380e21104017812300e2028466f8465178902861de80a0824701c4668807108ca2ed2090c23d0746088c054c42d0127031c2ce882a807707740b1811a805f00ec0118013027a02a40908167080a00bc0e88123197a08ec04941238baa00a431f832b13620112090c029004604140af8ceb153e2a8c6738ce90c3e048465e81d1060a046408d8ced024e053c27a89970246052c2b081c482bf008c0388029087618fc0af81d10232046c0a7814b045e06cc10e832082bf0cac0b7844702be32fc0eb86a70232134c19640a9827a004c0548023024232f40e8811b029e04cc1af8bfc82e711945cf40a9827a00ec014801302e6059c31f832b109a02a20b9c03b027a10ec011801302e607446bb811b024e053c307835f076a1b4c6018373180105ce01d813d087604d4014802300e2004c31f832b02be05be660833f19e1057e2238cbf0d4e08bc1968669109a03a4133413d804601c409e807100460744182811919ee049c4db8ba8827b331409bc465175100ee009802300e2339401d81190236053c1af822300de04cc0ae862c8267031c09a8d948077) (ReplayFast.packedGroup 6 0x107c136842d08fa0c74038c01300c734fc01640478da60b3c1128017029e02f4009802d04ce03a43238668802f011c07e801708b601c42f34017802e18c40834017802e018c15882bb039e090c03e4017808e03f405480ab018e02c42258109002e01bc6ca80cf043e19e200bc669048e031c05880af039a01a4080892300be0a0c00b8054819f1b4c413806e8157031c05586d300de109406783e300960d3c02140cf8aea03c2055c10901f606f40ea8079022a0b3c1da80ab109a0cac00c8d4b0bba164a055c115059e07540e781bd008e03ec0d0814f02da033c08081950332112c25483e303fa108c055411581f6073c0e681bd008e06846c882e7029e05b40ca81990bc202ae1938511022202aa083c04701fb02a401640cf9056090c07d816d0586053c03180c7064e365425d801880c7011c07d80c7004600b41a58106808f03ec063830d00c6212408e8137022a033c07e8243027e011c2168143809602c2023c0fb023a0c3409b8063109203f4121804702da3514426404780c60c3409b8849022a03f411780cf018e0d7432b8046827f01046d68042826f0474031806f018e16042e6844d0512087c034411d8586018c335411580c603c60db86d300de10940784063861a031c0e681cf022a0474144806900c6040208ec57f036203f2031c06300d60c34063811d09921344214892302c20bac1b0411d80c601ac08cc0c704b10456031806b018e16041b14063839e073406382cf022a16041e5828900d2040403182bf095611440584063839e073406381150b020a240348101059e0f3c1e983b5015206f418680fb06c2018c020814f064e0444615897718650456167830d022a073c0e680fb018e0f7424280cf109a0404144826502d9045616781cf039a0c340638119019e0b4c08a4119839e073406383d90116023416380eb01fa02c412384a500d2017c491819100a904560ea81cf039a031c06783e30512134403483610201041e023816d0203031c02181971099033e063857f0aea03f40d886d300de10941f184bf099611fc24280cf0096010a07ec0c7105619a4254846101a7132423f825880e30f2c063845b111601c408e40bd8da60b3c11280d3063a369404ec26d05dd026e04e802c80f302f461a80070f96026c01680bd186a01e40c48c8e813701e4647809b005e329204dc079191e15345c4407981362e245f380bd186a01e46408101005a0e3c0608cb7003a03f2080cb8900520dc43b882db194901e603c802d005204046528581044104062908b8880f32e2403c8483194903f63228cb4817b02f4080802d0a2e03f40f98c8e820303f41358c8e81fb02f403d802d01de026a05ec0fd194a040403c80bd0059040607e8ca5191e09ac0168b89191e002417e8035196a1f2c5f38349038503f665b80fd020e00b207ecb8901fa153464740fd971203f465b83050182320465783ef11420d2c0e48b2a81fb32d465b8b8908c62f9c3228c8101f6026e0fa8b2a80f305fc1a1855704ea32dc6578b2b09e22f9a02dcb25185e001c23a8ca11952190c02d80678182328a02dc5a90b0a056430f86a50de6044429386010656049c0de81c10ab208bc17482ed18f606e40d9842109be259c285405782a61362016c057192a016c2b98c9b0afa327c0338c99005a321c0df813680b7015c64a802d099e321a02bc02d01fa321a018c13700ae00c46434057970205ac64c809b09063252018c10500ad00b617e800905a229cc537802d192a015c44f8a7d061e0b741dc83b706fa0bd41f484c70d96008424c86bf00f20cf2016c2fd001229cc537803114fa0c3c16e83b508e60df417a83e5092e101c26b86cb18f21afc0c28c9b038227ac4648c9f00ce016c016889e806300c40c28c9a80af30b402b8c9b0062325417e805719360024443405785fa002400187cb044616640f084c7024e084c0374031829a161417e8009185a327c17a814705be019c1f28581076a326463c83ad0062015c0a78167096503f62418b80809b15ec02640fb818e074408c806f023608a41338247053206ca033c09b190e03ec64b8067061630b207dc0fd0136321c07d85a281fb026c17e8c8681f7026c64383b505fa026c643851b01f62c8c2fb8a2a81f7026c6438585020230b46fd800f065603ec11186d301fa213207dc09b190e003c2fa80fb098a31e2080c2a718f20bd41f283ad085a148a033c09b190e187c64b82fb078e2c8c03383b50202265c64e8579031904061da81bd0b161b4c27c8223024e11ec08a40678136321c0338c9681371a0404d84ad1939026e63c8101013630b2080c67f193e31e408087f48137119c33f8c9f07a6187c17582ed05f20cac352814f023606f417a8313034d021e2c080870136074a09bcb23000a04da09ec2b302f904ee2b7853f090e20dc424863c824b008409241398076024a064c63902ca07740648280826f131c001412d835231fa094c483171504860708be0822f0fac592410385aa000a052c4dd0d8d01e60a980030052044464381bd02710076081810500f215e42ab8d8507a610b41b180c70932029400e4079800e01e46518483170d01e60a9833b022e0bcc08881bd03821b4c65280791711045e5f0848316ad040e0818579022e034c0638363076a001c001842f0382056c6474117800e000c3e58499005e))) (q (q (ReplayFast.packedGroup 6 0x2f7203ec0a916f9014664885f5191a190c03e801100f2187c30085ff045e08fc0a0842d17ba02dc05a809704fe0144475407d9922190c2fa8c8d002201e430f835f17ba18042ff822f085a02dc05a809701d209fc5bf820319120fc420089ba80e300ec590406d8076102a02ccc2b18ee01b40388059191a039c216883506d22a946b48c8b02aa3242038cb2118560544038835f192501c663b840b164230ac0a8801f011d01be02c8c8c80db03fc016406b807200440354039807201ae035840a807301b45ee803907e501b60308c8900f21ac40198c9280d730ac02c805280d31dec5904061841a0c9a02cc02502a60cec63b805906be02ec6494059820a0c9a00bc49b00420094590801717b9014e01d8bdc809700845814031815201840c783690a2601a429c803100a608c452b8c90806301ac05480530096016403681c7007200c463b8449163d01b602c80a9009631ea02cc0a900c2144c0348539038e329c035813500b2109c06b8389170501ae054805300c2071c21b840b022d01a602980a900c2063c1b48069154a322a034c0a900c210dc029806907f62c9a034c36f0656063c1b48a2301f1019601d8b1e80c300ec02984c700ab0fcc00140538046014c2dc807880a7015402580530cfe018463d8ca712222e0a031c48316f9018602a8053054600b4290800717160fb4001846d098d015602a801880bf136c641405380960154221867f0546006406d802d0b7201e4029848316fa0ce45c240558cfe004c151802d0076131c02f805500c20d4c17683b50a5a32843368b8480c30f1415b405588ae1304261805f00760a8c18482e905d60cac07582c7016e01b4125811b058a20cc009802d027a195402a405f86b204d40d7845700b2032403280ed016d0166122824b00c9014e2968ca08097012c054824d141a00ec42481bd0816017c02984cd049a21ec03c8109005a018401d88491bde06f41988b2508ee15fc28986190c2601642a0829b03320362029c4cd049a283401d887b00f221240de851300a50186266824d141a21ec01d8849037a144c19580a900f2014e205805300bf30ac2a98b2080a7102c08484c7005a21240de857f049a0c5c216861900a6187405c899f185e2c940a8803680b3151c2a183930a6d014e12680b4809715fc6d088491bde0934289804b0c6e014c27381af08ae186c0ef80b680a7008c2bf8da1049a37bc2e387bd085a0424016803b098e34e2025c0590b8e184a023cb7d07a612b417584691905010e1478078808330ac0f38b208077010c01d806f00820acc6c740418076031c0258017008207a4334403b8076010c426804700fa12040468455085a0cac69f80fc8087010401d82ad008e00e400b804305de0b3c351826d07b6078a023c041002e02ba021c42b08520ab403580470072005c01d81bd0992010442681ab06a20d2c177822f04da0c742a281ad0086014c07882cb0031014e00c81530259010601c803b00fa2134020848108ae023415680d5037a0cac00b8053076a006417780db0179014e01c8017007601f442680410902115c046845f01aa0d8407182ad013a0c72025c03b00fa213436982ad090a03ac0464041818e02c4173803b802e0104158803b1056092c049403b809612a4334822f00a6053c01d404b8096132423f81188097014c02082b10096092c07a40538072010415882b50c6205b2025c047002e1184049403b815200ea020c041037a053c15280390031010e0558018808300e400b80c70da601bc156804107be36542f082c3057605b406e82510cd202040758094808300e40238017018e02b40b4804100e2081a020c6d3002e031c021806100820f1402582c704a219a2020c0c700861b4c02382ad07c611fc0a14039802e031c01c882b016203a40f4804102ba099c12b81d71b3a01ba020c0391056031c05880e9002e07a412280c5008e21344918d7d00e201a40eb80ce8073014c009842d007221341958062807300e42548669045e014c009814f00771a2c0164039818e034c01c884d0082017c0428053008e118404682ad03ae047c07a82668073010402f8053008e120401c8461007617540974041810a014c06380410086059c24080a306c1021602380c709961344045806100860e2c12c80cd07c601bc6cd859880a7031c0298455010a0d142d64085810a014e00b80c7016204e4029818e810b005c0278013018e10b422f844b011a0ab40de81e100f203ec042804281f7004c15681e100f2117c00b8047037a10b40278283019a02160258669045e0212066c0c70082075c13380e9053a0152042c1a9010902f611781a918ee0e6c17040a3818e028a042cc7f0d4e3212040c047105619a423f81ec80e313242428258808f005c0638047038e116c41582950161011e00b80c7008e0ed41e983cf07960f5406680410086053c19580bd01ae03a407582bf00e220ac1378093015a26cc009826707ca04d40eb806f010a03ec1708081075d03ee6458a09191903c61e686f107fd01c60638047079e0f2c0668043017a03ac15f832b00820f542168017018e01c4056c0ad055d02f60638047079e0f2c0668043002e19a43d080b1044e015414981e8815f20ac1368092815727ac098810a80fb1b0c1ca884c808f1b4c1678017018e011c361884d05ce0cac1ca86690162) (ReplayFast.packedGroup 6 0x221c2c7855909de0be42ec8511164d00fe00b801d02a627ac0de8849003e00ec017851b0cf207941858b27027606745964017801200bc00b8c7b001200fa00bc009005e005c2bf801f00ee138c5f04017801200bc00b80250115005e08282d1002d00be08282d1064e007401080ad005d010e0378bdc806300a410a802c803b219401680390086011c00e8215003d00760218865006200b401c8047030e00840248a17003a153404e401d809607cc28a801d00fd011e0828327008d009e0138bdc808f01245ee8045800600840384043807202dc082832714ce2194018802d0122145c28a801f18fe138c0a9810d17b627ac107806500420f9c0f3814904e60ee412d8237030203da01cc03910ca018c018403990ca00c40168039090601060fa8af08073012401d834b01822f940a98733016601e2018c009005a31ec018802b00720304651803f8676022a01cc009005604141938077022500c6004840f164900be1c08078804f00c414b40238012322402c8052802f0c9c249400f837a010a004c0230d0200bc0548017005a00240118089049237bc2c084a3001e00e402e8027008100e600b80a9005a00a40268056805f00240118679002e00fc02380a9005a007c03c802f0245005e0548016805f002401185cd037a02241178581051e272435340178012008c33c802f0012008c2e681bd007e01e400b80190d02323401c88c4802f00bc0e3801f0012008c2e681bd0112003c01f8045191a005c02840458046071c00f803f0aae021c0fa8b28802f007c2728357012a17642f18078801302a40308017001231dc03e8045014e00b2022c009002e01f458f806118ee0b6403c8045003200fc63f8153066602e203ec0610012005c63b855700f600b2030c017001200fc0548c7f005e0814016401781520ec434080450032001c01f80610b0207946468017192202f404f849307ca00941d9845b17b9018602280190152006a022c20d0089015e01f80aa809b00fc24f8900808b004c00480930401003e007807d0152015c0048047191631dc022852d0189011601f8c8d0ab60184028861f01861794292814f02ae0cac59087cb17ba01340224047801202a4340804680af002401f80a90032015c016808302a614b46554083815200fc00c808310da32aa041c0a900ae00b4007807d0106007c05780df001e0064014803f05b602c2057c57d099a11746c28c7681070ccc12780c30ab6025a02bc00f007e02a400c830d018a020c02b835f10da322c63e856317c5020e00780a9061a031400c802b015e054c2718082815f00fc2ab8c8c810721b404b407d80fa0064009807905b2004c0078011001231da03ec00f007e036c03c82d9191621dc646400f8012003c05483b118f9003e03e80af0032003c208812b010600b2057c01300120ec45be83f506d6320a03ec02f015200fc016841d1955013e15982bb04aa1d9a01fc03f015202ec016403f868601f405780a9009e00fc02a404f868601f4054804f064e02d205dc10f004502be1d8802280fb02fc011c009015202bc641802318ee0bf401a807c815f02a4049c02306d631da011c0230012011a020c1c701bd006e432802c801302a40578093001202ec06583430a2a006405e840b0476079c02080c90af2006c3428b2681970c340658b0b1866072406240cb817a015c11d81e702ee01e410b845b051a2c0a05dc009012602bc05d85150196049405e40cb817a08ec6e98b2d0386032a05dc009012602bc05e80bb04ea0494065c0e1160502ee05e823b017600841fd8d23191902ee05e8b2106d602ea064ca1703de2cb419483ea8177285c0f78b2d039232c2034c0691919020e36384e10d090026057855700120c9c01d80bb00f215cc3e5808317b902ee2ab803b005e30ac0bd8bdc801300ec2ab80bb0012031a05dc557007600bc05ac7cb17b902be05780290006024c05780b50192004c05d40c9800a00240098071018f03845ee40b58152219405a85790afa30dc322801e816b24842678326815f024c047802d08f2008c05a4093815e024c01781c701522e345bf8343170e072407240c5805a02f60e3801e815f00a444f80af00262dfc05dc133017319fc00f40af8052227c0578b6916fe0b6433f807902ee2e32057c0db015d02de0548c76816b036c62540b1815201ba057c02316d902b60078159066e0f9c088858d0a5502ae64680a386e20c6204ec03b15e1025e593803b17c5009e013824f12f6007a029c0531641024604880790422320c1d586c718f9022e5f0807780762c9200fc08d003e00b41358c9305b201e404b8beb004e01dc61c800702f6022c642838d196501de04b8b8d011a007c016826b1926027465c868100ee167c642409d811a007c016826b19260b0404bc08d003e00b41358c930076032c197808b1a8e0d941c8893a811b025c0468ca8812f324c00f803d84d600b200fc09d1952025c59780a71926028c324803d065632cc00f84f708b62faa053c21b05920f4c13a844f0a0a0f240cd8d46812f025c654809d813a0234649409d971a153404e403d830e30e45c6809d02060fbc65c803d0cda22fc03c83b50aca32b2051c00d0b8902760178ca8812f155c0178c92812b15bc0534093882e023e009802c811b120c5c6408b80060d0c014802c810b00ec5f240818062)) (q (ReplayFast.packedGroup 5 0x4c020800900160064009848303ea2c92000c00b001a000c00c8009000202a400b800500ee07443588be10236007c11f8d48802f136c054801100f20014596816b00761ac46588be90066007a001c0a90016006400184db0251000e0048ca7000600240148021011e2c9433d82f9006a2e0a00ac0090026006a006c00900160064009800d002a005c002801b80ee048200bc013000a136c596803b01c22fa200ac0090026017c63d400d802a1f2c009800d09b62fa200ac013001a00ec26d81f51659003600480130f962f841f5807680170064005800d002a101400b81d1016d005e0098015080a06f40d4823b04720204649401580262c840108054801b002c00c800d011e004c646801700d631dc00a8b21039201a41a68c93045e009a00bc013002e0fac5904017802600ac3e58052802b004c01d80c6801b002c00c8013191a003405b806b12410036014800b0032004c64680a30012004c644802900762f7421e80a080170064005800d002600f2006c00900260854046400b8032002c0048013001a0fec03b400d8012004c5f0835f029e03846958c7a80170064009800b0d0619b45ab80190076004c1f981fe80170064005808f00260ef403c83b503c201cc0f985e10d59002e004801305ae29e453b8029001601dc00683310b76161c1708315086610e4206837f097a1a4c00a823b073a31ec6968036802b002400980290296053c08d81d1026631ea005c00905ae004c1278be0800f007400d8023000e002c073842d0a2a005c6b7807901e60ed400a80748047001c00580c10056068408280228017218c0058007004a0212003c00b000e2ca4017800b000e2ca4010802d191a005c0818cb0800f00b4003803907d6005c590856b165900e628a802d000e05540178b27164202946bf402d800e002c01683eb165100b60da80178012005c01680391912002c651851503e500e60048017005a002c033402f8af6062a00bc009002e01ec644401780520b44082843080170414005851b002e010c0368044801700240a9802f00f2002c01c809b0af615fc04c8383003d002e005802f00f100c62458af08017002c241840f013a05d45ab400b801200e40828031164a002c01084930af615fc02d8ca68063002401d817517c100be1458038802f007408282d1064e005c00f857f0062124a00bc15313d606f408282d1064e043401f801d002e00bc2fa835f1606011c03c8575032619e4027829104aa03446ca404786be049c1de861f0186221c2c7855909de0be42ec8511012d00fe00e801702a600bc08282d1064e00ec08689eb024e06f4424801f007e01e41de861f0186) (ReplayFast.packedGroup 2 0x54800700160064000807b011d0006004800b0032004c00080c1000603bc33d8d2f003e0be41da800505e2003465181710022003a006c0090006001400580190cf60be4009802b05e2005463d40058012002c00c8013005600c45c140038032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26202 : (runProg 6 (evenMask 217) (s26202,get4 s26202 0) p26202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h35 h50 h51 h53 h55 h57 h67 h71 h74 h85 h99 h114 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u71 (R u67 (R u65 Z115 65) 67) 71)
  have u75 := (R u71 (R u67 (R u65 Z125 65) 67) 71)
  have u83 := (R u71 (R u67 (R u65 Z126 65) 67) 71)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s26202 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5272,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1410 u75 75) u83 83),(R Z6234 u75 75),(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨(R (R Z2239 u75 75) u99 99),Z7448,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5480,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1570,(R Z6440 u83 83),Z1570,Z1570⟩,⟨(R u112 Z2376 112),(R Z7585 u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5649,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1856,Z6932,Z1856,Z1856⟩,⟨Z2671,Z7815,Z2671,Z2671⟩,Z3886⟩,⟨⟨(R u32 Z1206 32),Z5792,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),(R (R Z7324 u75 75) u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u113 Z2939 113),Z5058⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5305,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1446 96),(R Z6299 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),Z7482,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3166⟩,⟨⟨Z634,Z5528,Z634,Z634⟩,⟨Z1624,Z6542,Z1624,Z1624⟩,⟨(R u48 Z2411 48),(R Z7612 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3531⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5701,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1911,(R Z6961 u83 83),Z1911,Z1911⟩,Z2750,Z4782⟩,⟨⟨Z1254,Z5836,Z1254,Z1254⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7356 u75 75),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R Z2994 u114 114),Z5101⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5371,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1489,Z6330,Z1489,Z1489⟩,⟨Z2315,Z7516,Z2315,Z2315⟩,Z3211⟩,⟨⟨(R Z694 u10 10),Z5558,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1651 96),Z6620,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),Z7694,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3708⟩,⟨⟨(R u21 Z1044 21),Z5731,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1951,Z6994,Z1951,Z1951⟩,(R Z2781 u114 114),Z4858⟩,⟨⟨Z1316,Z5866,Z1316,Z1316⟩,⟨Z2153,(R Z7389 u75 75),Z2153,Z2153⟩,Z3034,Z5164⟩⟩,⟨⟨⟨(R u71 Z383 71),Z5420,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u32 Z1523 32),Z6396,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2342,Z7546,Z2342,Z2342⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z746 u7 7),Z5581,(R Z746 u7 7),(R Z746 u7 7)⟩,⟨(R (R (R Z1737 u33 33) u50 50) u162 162),Z6684,(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R (R Z1737 u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2515 113),Z7741,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3859⟩,⟨⟨Z1137,Z5759,Z1137,Z1137⟩,⟨Z1971,(R Z7301 u75 75),Z1971,Z1971⟩,Z2853,Z4926⟩,⟨⟨(R u74 Z1353 74),(R Z6050 u83 83),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2182 74),(R Z7416 u83 83),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3074,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5286,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1418 32),(R (R Z6244 u75 75) u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),Z7461,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3133⟩,⟨⟨(R Z588 u10 10),Z5499,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1578 32),Z6496,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),(R Z7590 u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3451⟩,⟨⟨Z900,Z5670,Z900,Z900⟩,⟨(R (R Z1869 u68 68) u99 99),Z6940,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R Z2675 u114 114),Z7832,(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z4753⟩,⟨⟨(R u32 Z1216 32),Z5807,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),(R (R Z7329 u75 75) u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2959,Z5066⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5310,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1456 96),Z6307,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),(R Z7490 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3179⟩,⟨⟨Z648,Z5533,Z648,Z648⟩,⟨(R u32 Z1635 32),Z6552,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2431 112),(R Z7617 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3575⟩,⟨⟨(R u4 Z992 4),Z5707,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6966 u83 83),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z4811⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5841,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2115,(R Z7361 u75 75),Z2115,Z2115⟩,Z2999,Z5113⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5381,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1505,Z6342,Z1505,Z1505⟩,⟨Z2329,Z7521,Z2329,Z2329⟩,(R u55 Z3228 55)⟩,⟨⟨(R u74 Z703 74),Z5563,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1655 96),Z6632,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),Z7706,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3758⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5739,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨Z1956,Z7014,Z1956,Z1956⟩,(R Z2786 u114 114),Z4882⟩,⟨⟨(R Z1333 u10 10),Z5870,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2164,Z7400,Z2164,Z2164⟩,Z3044,Z5173⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5430,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1534 32),(R Z6408 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2346,Z7554,Z2346,Z2346⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u71 Z764 71),Z5585,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6708,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2628,Z7749,Z2628,Z2628⟩,Z3864⟩,⟨⟨Z1141,Z5770,Z1141,Z1141⟩,⟨Z1977,(R (R Z7307 u75 75) u83 83),Z1977,Z1977⟩,(R Z2890 u119 119),Z4955⟩,⟨⟨Z1371,Z6062,Z1371,Z1371⟩,⟨(R u35 Z2200 35),(R Z7421 u83 83),(R u35 Z2200 35),(R u35 Z2200 35)⟩,Z3080,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z5293,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1425 32),(R Z6262 u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z7468,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3152⟩,⟨⟨Z620,Z5507,Z620,Z620⟩,⟨(R u96 Z1599 96),Z6512,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R Z7595 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3456⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5683,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨Z1880,Z6951,Z1880,Z1880⟩,(R Z2680 u114 114),Z4761⟩,⟨⟨(R u96 Z1229 96),Z5815,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),(R Z7345 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5071⟩⟩,⟨⟨⟨Z262,Z5330,Z262,Z262⟩,⟨(R u21 Z1471 21),Z6318,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2301,(R Z7495 u83 83),Z2301,Z2301⟩,Z3184⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5539,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z6566,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),(R Z7625 u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3615⟩,⟨⟨(R u4 Z1005 4),Z5714,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1931,Z6982,Z1931,Z1931⟩,Z2764,Z4837⟩,⟨⟨Z1287,Z5849,Z1287,Z1287⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7374 u75 75),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3018,Z5137⟩⟩,⟨⟨⟨(R u71 (R u67 Z343 67) 71),Z5396,(R u71 (R u67 Z343 67) 71),(R u71 (R u67 Z343 67) 71)⟩,⟨(R Z1514 u85 85),(R Z6352 u83 83),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2334,Z7526,Z2334,Z2334⟩,Z3253⟩,⟨⟨(R u74 Z714 74),Z5570,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1712,Z6652,Z1712,Z1712⟩,⟨(R u112 Z2481 112),Z7711,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3762⟩,⟨⟨(R u21 Z1101 21),Z5746,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1960,Z7019,Z1960,Z1960⟩,(R u55 Z2807 55),Z4896⟩,⟨⟨(R u74 Z1341 74),Z5895,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2170,Z7405,Z2170,Z2170⟩,Z3048,Z5183⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5459,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1548 96),(R Z6418 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),Z7560,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3335⟩,⟨⟨(R Z773 u75 75),Z5607,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R Z6919 u75 75) u83 83),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨Z2648,Z7760,Z2648,Z2648⟩,Z3876⟩,⟨⟨Z1147,Z5774,Z1147,Z1147⟩,⟨(R u55 (R u35 Z1989 35) 55),(R Z7313 u75 75),(R u55 (R u35 Z1989 35) 55),(R u55 (R u35 Z1989 35) 55)⟩,(R u113 Z2924 113),Z5008⟩,⟨⟨Z1380,Z6076,Z1380,Z1380⟩,⟨Z2205,Z7437,Z2205,Z2205⟩,Z3103,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z5301,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u32 Z1432 32),(R Z6292 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z7473,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3156⟩,⟨⟨Z627,Z5520,Z627,Z627⟩,⟨(R u96 Z1604 96),Z6532,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),(R Z7607 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3463⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5691,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),Z6956,(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,(R (R Z2731 u85 85) u119 119),Z4766⟩,⟨⟨(R u96 Z1242 96),Z5831,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),(R Z7350 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2985,Z5091⟩⟩,⟨⟨⟨Z287,Z5337,Z287,Z287⟩,⟨(R u21 Z1483 21),Z6323,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2309,(R Z7500 u83 83),Z2309,Z2309⟩,Z3193⟩,⟨⟨Z671,Z5547,Z671,Z671⟩,⟨(R u96 Z1647 96),Z6608,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2461 48),(R Z7632 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3619⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z5724,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨Z1945,Z6989,Z1945,Z1945⟩,Z2774,Z4852⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5861,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2141,(R Z7380 u75 75),Z2141,Z2141⟩,Z3030,Z5147⟩⟩,⟨⟨⟨(R u4 Z366 4),Z5411,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R Z1518 u85 85),Z6380,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2338,Z7539,Z2338,Z2338⟩,(R Z3262 u119 119)⟩,⟨⟨Z736,Z5576,Z736,Z736⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6670,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2485 112),Z7716,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3828⟩,⟨⟨Z1114,Z5750,Z1114,Z1114⟩,⟨Z1967,(R Z7296 u75 75),Z1967,Z1967⟩,Z2840,Z4903⟩,⟨⟨Z1348,(R Z6038 u75 75),Z1348,Z1348⟩,⟨(R u74 Z2177 74),Z7410,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3052,Z5189⟩⟩,⟨⟨⟨Z518,Z5468,Z518,Z518⟩,⟨(R u96 Z1558 96),(R Z6423 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R Z7580 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3392⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5631,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,(R Z6925 u75 75),Z1818,Z1818⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7798,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3880⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z5784,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z7318 u75 75),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,(R u113 Z2933 113),Z5041⟩,⟨⟨Z1399,Z6094,Z1399,Z1399⟩,⟨Z2227,Z7443,Z2227,Z2227⟩,Z3109,Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z5275,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R (R Z1411 u75 75) u83 83),(R Z6237 u75 75),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R (R Z2240 u75 75) u99 99),Z7450,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5484,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1573 32),(R Z6444 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),(R Z7586 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3433⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5651,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1858,(R Z6933 u83 83),Z1858,Z1858⟩,⟨Z2672,Z7817,Z2672,Z2672⟩,Z4733⟩,⟨⟨(R u32 Z1209 32),Z5795,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2044 48),(R (R Z7325 u75 75) u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2942,Z5061⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5306,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1450 96),(R Z6300 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),Z7486,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3167⟩,⟨⟨Z638,Z5529,Z638,Z638⟩,⟨(R u32 Z1627 32),Z6543,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),(R Z7613 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3564⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5704,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6963 u83 83),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2754,Z4802⟩,⟨⟨Z1255,Z5837,Z1255,Z1255⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7357 u75 75),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R Z2996 u114 114),Z5104⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5372,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1498,Z6332,Z1498,Z1498⟩,⟨Z2317,Z7517,Z2317,Z2317⟩,(R u55 Z3222 55)⟩,⟨⟨Z695,Z5560,Z695,Z695⟩,⟨(R u96 Z1652 96),Z6624,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),Z7695,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3710⟩,⟨⟨(R u21 Z1050 21),Z5732,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1953,Z6999,Z1953,Z1953⟩,(R Z2782 u114 114),Z4863⟩,⟨⟨Z1325,Z5867,Z1325,Z1325⟩,⟨(R Z2158 u10 10),(R Z7391 u75 75),(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3035,Z5166⟩⟩,⟨⟨⟨Z395,Z5423,Z395,Z395⟩,⟨(R u32 Z1531 32),Z6398,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2343,Z7547,Z2343,Z2343⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z747,Z5582,Z747,Z747⟩,⟨Z1749,Z6686,Z1749,Z1749⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7745,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3860⟩,⟨⟨Z1138,Z5764,Z1138,Z1138⟩,⟨Z1972,(R Z7304 u75 75),Z1972,Z1972⟩,Z2866,Z4932⟩,⟨⟨Z1355,(R Z6052 u83 83),Z1355,Z1355⟩,⟨Z2183,(R Z7417 u83 83),Z2183,Z2183⟩,Z3075,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5288,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1419 32),(R Z6250 u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z7462,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3140⟩,⟨⟨(R u74 Z607 74),Z5501,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1579 32),Z6504,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),(R Z7591 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3452⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5671,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R Z1870 u68 68),(R Z6946 u83 83),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2676 u114 114),Z7846,(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z4755⟩,⟨⟨(R u32 Z1218 32),Z5809,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),(R (R Z7330 u75 75) u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2962,Z5067⟩⟩,⟨⟨⟨Z247,Z5311,Z247,Z247⟩,⟨(R u96 Z1457 96),Z6308,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),(R Z7491 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3180⟩,⟨⟨Z654,Z5534,Z654,Z654⟩,⟨(R u32 Z1636 32),Z6558,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2432 112),(R Z7618 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3591⟩,⟨⟨Z993,Z5708,Z993,Z993⟩,⟨Z1924,(R Z6968 u83 83),Z1924,Z1924⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z4812⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5842,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2121,(R Z7370 u75 75),Z2121,Z2121⟩,Z3005,Z5122⟩⟩,⟨⟨⟨(R u71 (R u67 Z331 67) 71),Z5389,(R u71 (R u67 Z331 67) 71),(R u71 (R u67 Z331 67) 71)⟩,⟨Z1508,Z6344,Z1508,Z1508⟩,⟨Z2330,Z7523,Z2330,Z2330⟩,Z3234⟩,⟨⟨(R u74 Z704 74),Z5564,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1656 96),Z6636,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),Z7707,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3759⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5743,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨Z1957,Z7015,Z1957,Z1957⟩,(R u55 Z2795 55),Z4883⟩,⟨⟨Z1335,Z5871,Z1335,Z1335⟩,⟨(R u74 Z2166 74),Z7401,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3045,Z5177⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5452,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1535 32),(R Z6410 u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2347,Z7555,Z2347,Z2347⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u71 Z765 71),Z5586,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6710,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨Z2645,Z7751,Z2645,Z2645⟩,Z3873⟩,⟨⟨(R Z1142 u85 85),Z5771,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u35 Z1978 35),(R Z7309 u75 75),(R u35 Z1978 35),(R u35 Z1978 35)⟩,(R Z2891 u119 119),Z4978⟩,⟨⟨Z1374,Z6064,Z1374,Z1374⟩,⟨Z2202,(R Z7422 u83 83),Z2202,Z2202⟩,Z3081,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z5296,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1426 32),(R Z6272 u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),Z7469,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3153⟩,⟨⟨Z621,Z5508,Z621,Z621⟩,⟨(R u96 Z1600 96),Z6516,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R Z7596 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3458⟩,⟨⟨Z920,Z5684,Z920,Z920⟩,⟨Z1886,Z6952,Z1886,Z1886⟩,(R u113 Z2712 113),Z4762⟩,⟨⟨(R u96 Z1232 96),Z5816,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R Z7346 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5072⟩⟩,⟨⟨⟨Z263,Z5332,Z263,Z263⟩,⟨(R u21 Z1475 21),Z6320,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2303,(R Z7496 u83 83),Z2303,Z2303⟩,Z3189⟩,⟨⟨(R Z668 u69 69),Z5540,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1644 96),Z6568,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),(R Z7626 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3616⟩,⟨⟨Z1028,Z5715,Z1028,Z1028⟩,⟨Z1934,Z6984,Z1934,Z1934⟩,Z2768,Z4848⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5851,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7375 u75 75),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5139⟩⟩,⟨⟨⟨(R u71 (R u67 Z344 67) 71),Z5402,(R u71 (R u67 Z344 67) 71),(R u71 (R u67 Z344 67) 71)⟩,⟨Z1515,Z6362,Z1515,Z1515⟩,⟨Z2335,Z7528,Z2335,Z2335⟩,(R Z3258 u119 119)⟩,⟨⟨(R u74 Z715 74),Z5571,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1723,Z6656,Z1723,Z1723⟩,⟨(R u112 Z2482 112),Z7712,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3763⟩,⟨⟨(R u21 Z1102 21),Z5747,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1962,Z7035,Z1962,Z1962⟩,(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),Z4897⟩,⟨⟨Z1342,Z5930,Z1342,Z1342⟩,⟨(R u74 Z2171 74),Z7406,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3049,Z5184⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5463,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1549 96),(R Z6419 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),Z7564,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3337⟩,⟨⟨Z777,Z5608,Z777,Z777⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R Z6921 u75 75),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7761,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z3877⟩,⟨⟨Z1148,Z5775,Z1148,Z1148⟩,⟨(R u55 (R u35 Z1994 35) 55),(R Z7314 u75 75),(R u55 (R u35 Z1994 35) 55),(R u55 (R u35 Z1994 35) 55)⟩,(R u113 Z2927 113),Z5020⟩,⟨⟨Z1383,Z6078,Z1383,Z1383⟩,⟨Z2208,Z7438,Z2208,Z2208⟩,Z3104,Z5256⟩⟩⟩,⟨⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u132 132),Z5302,(R (R u4 (R Z163 u3 3) 4) u132 132),(R (R u4 (R Z163 u3 3) 4) u132 132)⟩,⟨(R u96 Z1440 96),Z6294,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z7474,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3157⟩,⟨⟨Z628,Z5521,Z628,Z628⟩,⟨(R u96 Z1605 96),Z6538,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),(R Z7609 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3464⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5692,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1899,Z6957,Z1899,Z1899⟩,Z2734,Z4767⟩,⟨⟨(R u96 Z1244 96),Z5832,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,(R Z7352 u75 75),Z2083,Z2083⟩,Z2988,Z5093⟩⟩,⟨⟨⟨Z288,Z5339,Z288,Z288⟩,⟨(R u21 Z1484 21),Z6324,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2312,Z7512,Z2312,Z2312⟩,Z3207⟩,⟨⟨Z680,Z5548,Z680,Z680⟩,⟨(R u96 Z1648 96),Z6610,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2465 48),Z7689,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3620⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z5727,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨Z1946,Z6990,Z1946,Z1946⟩,Z2775,Z4854⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5862,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2142,(R Z7381 u75 75),Z2142,Z2142⟩,Z3031,Z5152⟩⟩,⟨⟨⟨(R u4 Z372 4),Z5414,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u32 Z1520 32),Z6382,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2339,Z7540,Z2339,Z2339⟩,Z3264⟩,⟨⟨Z737,Z5577,Z737,Z737⟩,⟨(R (R Z1734 u33 33) u162 162),Z6672,(R (R Z1734 u33 33) u162 162),(R (R Z1734 u33 33) u162 162)⟩,⟨(R u112 Z2487 112),Z7717,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3829⟩,⟨⟨Z1121,Z5751,Z1121,Z1121⟩,⟨Z1968,(R Z7297 u75 75),Z1968,Z1968⟩,(R u55 Z2841 55),Z4904⟩,⟨⟨(R u74 Z1349 74),Z6042,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2178 74),(R Z7412 u83 83),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3054,Z5191⟩⟩,⟨⟨⟨Z519,Z5470,Z519,Z519⟩,⟨(R u96 Z1559 96),(R Z6424 u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),(R Z7581 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5637,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u35 Z1821 35),(R Z6929 u75 75),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2659,Z7801,Z2659,Z2659⟩,Z3881⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z5785,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z2030,(R Z7319 u75 75),Z2030,Z2030⟩,(R u113 Z2934 113),Z5053⟩,⟨⟨(R (R Z1407 u75 75) u83 83),Z6096,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R Z2236 u99 99),Z7445,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3115,Z5266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5276,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1412 u75 75) u83 83),(R Z6238 u75 75),(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨(R (R Z2241 u75 75) u99 99),Z7451,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨⟨Z565,Z5486,Z565,Z565⟩,⟨(R u32 Z1575 32),(R Z6448 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),(R Z7587 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3434⟩,⟨⟨Z883,Z5658,Z883,Z883⟩,⟨(R Z1865 u99 99),Z6936,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2673,Z7826,Z2673,Z2673⟩,Z4740⟩,⟨⟨(R u32 Z1210 32),Z5796,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),(R (R Z7326 u75 75) u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2946,Z5062⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5308,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1451 96),Z6305,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),Z7487,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3175⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z5530,(R (R Z643 u9 9) u141 141),(R (R Z643 u9 9) u141 141)⟩,⟨(R u32 Z1633 32),Z6548,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2429 112),(R Z7615 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3566⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5705,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6964 u83 83),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z4804⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5838,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7359 u75 75),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R Z2997 u114 114),Z5109⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5373,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1502,Z6338,Z1502,Z1502⟩,⟨Z2318,Z7519,Z2318,Z2318⟩,(R u55 Z3225 55)⟩,⟨⟨(R Z697 u10 10),Z5561,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1653 96),Z6626,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),Z7696,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3733⟩,⟨⟨(R u21 Z1056 21),Z5733,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1954,Z7000,Z1954,Z1954⟩,(R Z2783 u114 114),Z4867⟩,⟨⟨(R Z1328 u10 10),Z5868,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2159 u10 10),(R Z7396 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3041,Z5170⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5427,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1532 32),Z6400,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2344,Z7550,Z2344,Z2344⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z748 u7 7),Z5583,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6688,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u113 Z2603 113),Z7747,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3861⟩,⟨⟨Z1139,Z5765,Z1139,Z1139⟩,⟨Z1974,(R Z7305 u75 75),Z1974,Z1974⟩,Z2878,Z4935⟩,⟨⟨Z1360,Z6058,Z1360,Z1360⟩,⟨Z2189,(R Z7418 u83 83),Z2189,Z2189⟩,Z3077,Z5224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5290,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1420 32),(R Z6252 u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),Z7465,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3147⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5504,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1580 32),Z6507,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),(R Z7592 u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3454⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5679,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨Z1871,Z6948,Z1871,Z1871⟩,⟨(R Z2677 u114 114),Z7848,(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z4756⟩,⟨⟨(R u32 Z1219 32),Z5810,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),(R (R Z7331 u75 75) u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2965,Z5068⟩⟩,⟨⟨⟨Z257,Z5312,Z257,Z257⟩,⟨(R u96 Z1458 96),Z6310,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,(R Z7493 u83 83),Z2295,Z2295⟩,Z3181⟩,⟨⟨Z660,Z5537,Z660,Z660⟩,⟨(R u32 Z1639 32),Z6560,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2433 112),(R Z7622 u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3596⟩,⟨⟨(R u4 Z995 4),Z5712,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1925,(R Z6969 u83 83),Z1925,Z1925⟩,Z2762,Z4825⟩,⟨⟨Z1281,Z5846,Z1281,Z1281⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7371 u75 75),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3006,Z5131⟩⟩,⟨⟨⟨(R u71 (R u67 Z332 67) 71),Z5393,(R u71 (R u67 Z332 67) 71),(R u71 (R u67 Z332 67) 71)⟩,⟨Z1511,Z6346,Z1511,Z1511⟩,⟨Z2331,Z7524,Z2331,Z2331⟩,Z3249⟩,⟨⟨Z705,Z5565,Z705,Z705⟩,⟨(R u96 Z1657 96),Z6644,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),Z7709,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3760⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5744,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨Z1958,Z7016,Z1958,Z1958⟩,(R u55 Z2796 55),Z4888⟩,⟨⟨(R u74 Z1336 74),Z5872,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2167,Z7403,Z2167,Z2167⟩,Z3046,Z5179⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5453,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1546 96),(R Z6412 u83 83),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),Z7556,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3331⟩,⟨⟨Z766,Z5597,Z766,Z766⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6712,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨Z2646,Z7752,Z2646,Z2646⟩,Z3874⟩,⟨⟨(R Z1143 u85 85),Z5772,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u55 (R u35 Z1983 35) 55),(R Z7310 u75 75),(R u55 (R u35 Z1983 35) 55),(R u55 (R u35 Z1983 35) 55)⟩,Z2892,Z5001⟩,⟨⟨Z1375,Z6070,Z1375,Z1375⟩,⟨(R u35 Z2203 35),Z7434,(R u35 Z2203 35),(R u35 Z2203 35)⟩,Z3092,Z5248⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z5298,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u32 Z1430 32),(R Z6284 u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),Z7471,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3154⟩,⟨⟨Z622,Z5514,Z622,Z622⟩,⟨(R u96 Z1601 96),Z6524,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R Z7605 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3460⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5685,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z6953,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,(R u113 Z2713 113),Z4763⟩,⟨⟨(R u96 Z1238 96),Z5825,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),(R Z7347 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2979,Z5083⟩⟩,⟨⟨⟨Z267,Z5334,Z267,Z267⟩,⟨(R u21 Z1480 21),Z6321,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2306,(R Z7498 u83 83),Z2306,Z2306⟩,Z3191⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5541,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),Z6602,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2456 48),(R Z7630 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3617⟩,⟨⟨Z1030,Z5716,Z1030,Z1030⟩,⟨Z1936,Z6985,Z1936,Z1936⟩,Z2769,Z4849⟩,⟨⟨(R Z1302 u81 81),Z5857,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2136,(R Z7376 u75 75),Z2136,Z2136⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5143⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),Z5404,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R Z1516 u85 85),Z6370,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2336,Z7529,Z2336,Z2336⟩,Z3260⟩,⟨⟨Z721,Z5573,Z721,Z721⟩,⟨Z1727,Z6664,Z1727,Z1727⟩,⟨(R u112 Z2483 112),Z7713,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3764⟩,⟨⟨(R u21 Z1104 21),Z5748,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1963,(R Z7293 u75 75),Z1963,Z1963⟩,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z4900⟩,⟨⟨(R u74 Z1343 74),Z5934,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u74 Z2172 74),Z7408,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3050,Z5185⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5464,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1556 96),(R Z6420 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),Z7566,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3339⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5616,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R Z6922 u75 75),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7767,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3878⟩,⟨⟨(R u21 Z1149 21),Z5777,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u71 Z2007 71),(R Z7315 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u113 Z2928 113),Z5028⟩,⟨⟨Z1385,Z6084,Z1385,Z1385⟩,⟨(R u35 Z2209 35),Z7441,(R u35 Z2209 35),(R u35 Z2209 35)⟩,Z3105,Z5257⟩⟩⟩,⟨⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u132 132),Z5303,(R (R u4 (R Z165 u3 3) 4) u132 132),(R (R u4 (R Z165 u3 3) 4) u132 132)⟩,⟨(R u96 Z1444 96),(R Z6297 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),Z7476,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3158⟩,⟨⟨Z632,Z5524,Z632,Z632⟩,⟨(R u96 Z1606 96),Z6540,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2409 48),(R Z7610 u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3465⟩,⟨⟨Z941,Z5694,Z941,Z941⟩,⟨Z1900,Z6958,Z1900,Z1900⟩,Z2748,Z4773⟩,⟨⟨(R u96 Z1245 96),Z5833,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,(R Z7354 u75 75),Z2084,Z2084⟩,Z2991,Z5097⟩⟩,⟨⟨⟨Z289,Z5362,Z289,Z289⟩,⟨Z1485,Z6326,Z1485,Z1485⟩,⟨Z2313,Z7514,Z2313,Z2313⟩,Z3208⟩,⟨⟨(R Z692 u10 10),Z5550,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1649 96),Z6612,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z7690,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3672⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5728,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z1948,Z6991,Z1948,Z1948⟩,Z2776,Z4855⟩,⟨⟨Z1307,Z5864,Z1307,Z1307⟩,⟨Z2144,(R Z7382 u75 75),Z2144,Z2144⟩,Z3032,Z5156⟩⟩,⟨⟨⟨(R Z377 u7 7),Z5416,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨(R u32 Z1521 32),Z6384,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2340,Z7544,Z2340,Z2340⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z740,Z5579,Z740,Z740⟩,⟨(R (R (R Z1735 u33 33) u50 50) u162 162),Z6680,(R (R (R Z1735 u33 33) u50 50) u162 162),(R (R (R Z1735 u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2511 113),Z7726,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3830⟩,⟨⟨Z1133,Z5757,Z1133,Z1133⟩,⟨Z1969,(R Z7299 u75 75),Z1969,Z1969⟩,(R u55 Z2843 55),Z4910⟩,⟨⟨(R u74 Z1350 74),Z6044,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2180 74),(R Z7413 u83 83),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3055,Z5192⟩⟩,⟨⟨⟨Z522,Z5472,Z522,Z522⟩,⟨(R u96 Z1560 96),(R Z6428 u83 83),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),(R Z7582 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5646,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u35 (R u4 Z1822 4) 35),(R Z6930 u75 75),(R u35 (R u4 Z1822 4) 35),(R u35 (R u4 Z1822 4) 35)⟩,⟨Z2662,Z7807,Z2662,Z2662⟩,Z3882⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5787,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2032 48),(R (R Z7321 u75 75) u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u113 Z2936 113),Z5055⟩,⟨⟨(R Z1408 u83 83),Z6098,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R (R Z2237 u75 75) u99 99),Z7446,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,Z3121,Z5267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5280,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1414 32),(R Z6239 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),Z7452,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3132⟩,⟨⟨(R u4 Z574 4),Z5487,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u32 Z1577 32),Z6494,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2386 112),(R Z7589 u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3437⟩,⟨⟨Z897,Z5662,Z897,Z897⟩,⟨(R (R Z1866 u68 68) u99 99),Z6939,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨Z2674,Z7830,Z2674,Z2674⟩,Z4751⟩,⟨⟨(R u32 Z1215 32),Z5801,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),(R (R Z7327 u75 75) u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2958,Z5065⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5309,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1452 96),Z6306,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),Z7488,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3176⟩,⟨⟨Z647,Z5531,Z647,Z647⟩,⟨(R u32 Z1634 32),Z6550,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2430 112),(R Z7616 u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3572⟩,⟨⟨Z989,Z5706,Z989,Z989⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6965 u83 83),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z4808⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5840,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2110,(R Z7360 u75 75),Z2110,Z2110⟩,(R Z2998 u114 114),Z5110⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5374,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1504,Z6340,Z1504,Z1504⟩,⟨Z2319,Z7520,Z2319,Z2319⟩,(R u55 Z3226 55)⟩,⟨⟨(R u74 Z702 74),Z5562,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1654 96),Z6628,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),Z7705,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3741⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5737,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1955,Z7013,Z1955,Z1955⟩,(R Z2785 u114 114),Z4875⟩,⟨⟨(R Z1330 u10 10),Z5869,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2162 u10 10),(R Z7398 u83 83),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3043,Z5172⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5429,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1533 32),(R Z6407 u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2345,Z7551,Z2345,Z2345⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z749 u7 7),Z5584,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6704,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R (R (R Z2626 u83 83) u99 99) u119 119),Z7748,(R (R (R Z2626 u83 83) u99 99) u119 119),(R (R (R Z2626 u83 83) u99 99) u119 119)⟩,Z3863⟩,⟨⟨Z1140,Z5767,Z1140,Z1140⟩,⟨Z1976,(R Z7306 u75 75),Z1976,Z1976⟩,Z2879,Z4951⟩,⟨⟨Z1362,Z6060,Z1362,Z1362⟩,⟨Z2193,(R Z7420 u83 83),Z2193,Z2193⟩,Z3078,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5292,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1424 32),(R Z6254 u75 75),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),Z7466,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3150⟩,⟨⟨Z618,Z5505,Z618,Z618⟩,⟨(R u32 Z1582 32),Z6508,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R Z7594 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3455⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5681,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨Z1873,Z6949,Z1873,Z1873⟩,⟨(R Z2678 u114 114),Z7852,(R Z2678 u114 114),(R Z2678 u114 114)⟩,Z4757⟩,⟨⟨(R u32 Z1221 32),Z5813,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),(R Z7343 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5069⟩⟩,⟨⟨⟨Z261,Z5329,Z261,Z261⟩,⟨Z1466,Z6312,Z1466,Z1466⟩,⟨Z2300,(R Z7494 u83 83),Z2300,Z2300⟩,Z3182⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5538,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1642 32),Z6564,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),(R Z7624 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3614⟩,⟨⟨(R u4 Z999 4),Z5713,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1930,(R Z6970 u83 83),Z1930,Z1930⟩,Z2763,Z4827⟩,⟨⟨Z1284,Z5848,Z1284,Z1284⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7372 u75 75),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3009,Z5133⟩⟩,⟨⟨⟨(R u71 (R u67 Z333 67) 71),Z5394,(R u71 (R u67 Z333 67) 71),(R u71 (R u67 Z333 67) 71)⟩,⟨(R Z1513 u85 85),Z6348,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2332,Z7525,Z2332,Z2332⟩,Z3250⟩,⟨⟨Z706,Z5569,Z706,Z706⟩,⟨(R u96 Z1658 96),Z6648,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),Z7710,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3761⟩,⟨⟨Z1095,Z5745,Z1095,Z1095⟩,⟨Z1959,Z7017,Z1959,Z1959⟩,(R u55 Z2797 55),Z4894⟩,⟨⟨(R u74 Z1339 74),Z5879,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u74 Z2169 74),Z7404,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3047,Z5181⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5455,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),(R Z6417 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),Z7559,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3333⟩,⟨⟨(R u71 Z770 71),Z5603,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u35 Z1770 35),(R Z6918 u75 75),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2647,Z7753,Z2647,Z2647⟩,Z3875⟩,⟨⟨(R Z1145 u85 85),Z5773,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u35 Z1988 35),(R Z7312 u75 75),(R u35 Z1988 35),(R u35 Z1988 35)⟩,(R u113 Z2921 113),Z5007⟩,⟨⟨Z1376,Z6074,Z1376,Z1376⟩,⟨(R u35 Z2204 35),Z7436,(R u35 Z2204 35),(R u35 Z2204 35)⟩,Z3101,Z5250⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z5299,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u32 Z1431 32),(R Z6288 u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z7472,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3155⟩,⟨⟨Z626,Z5519,Z626,Z626⟩,⟨(R u96 Z1602 96),Z6528,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),(R Z7606 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3462⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5686,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),Z6954,(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,(R u113 Z2724 113),Z4764⟩,⟨⟨(R u96 Z1241 96),Z5827,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),(R Z7348 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2984,Z5087⟩⟩,⟨⟨⟨(R Z272 u134 134),Z5336,(R Z272 u134 134),(R Z272 u134 134)⟩,⟨(R u21 Z1481 21),Z6322,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2307,(R Z7499 u83 83),Z2307,Z2307⟩,Z3192⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5543,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),Z6604,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),(R Z7631 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3618⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5720,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z1943,Z6987,Z1943,Z1943⟩,Z2770,Z4850⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5859,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2138,(R Z7378 u75 75),Z2138,Z2138⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5146⟩⟩,⟨⟨⟨Z353,Z5410,Z353,Z353⟩,⟨(R Z1517 u85 85),Z6372,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2337,Z7530,Z2337,Z2337⟩,(R Z3261 u119 119)⟩,⟨⟨Z724,Z5574,Z724,Z724⟩,⟨Z1730,Z6668,Z1730,Z1730⟩,⟨(R u112 Z2484 112),Z7715,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3827⟩,⟨⟨(R u21 Z1105 21),Z5749,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1966,(R (R Z7294 u75 75) u83 83),Z1966,Z1966⟩,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z4902⟩,⟨⟨(R u74 Z1347 74),Z5946,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2176,Z7409,Z2176,Z2176⟩,Z3051,Z5186⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),Z5467,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1557 96),(R Z6421 u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z7578 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3341⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5624,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R Z6924 u75 75),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7768,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3879⟩,⟨⟨(R u55 Z1155 55),Z5778,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u71 Z2018 71),(R Z7317 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u113 Z2930 113),Z5036⟩,⟨⟨Z1390,Z6092,Z1390,Z1390⟩,⟨Z2218,Z7442,Z2218,Z2218⟩,Z3108,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z5304,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1445 96),(R Z6298 u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),Z7481,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3163⟩,⟨⟨Z633,Z5526,Z633,Z633⟩,⟨(R u96 Z1608 96),Z6541,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R Z7611 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3467⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5697,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1905,(R Z6960 u83 83),Z1905,Z1905⟩,Z2749,Z4779⟩,⟨⟨(R u96 Z1247 96),Z5834,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7355 u75 75),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R Z2993 u114 114),Z5100⟩⟩,⟨⟨⟨Z293,Z5368,Z293,Z293⟩,⟨(R u21 Z1486 21),Z6328,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2314,Z7515,Z2314,Z2314⟩,Z3210⟩,⟨⟨(R Z693 u10 10),Z5557,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1650 96),Z6618,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),Z7692,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3675⟩,⟨⟨(R Z1041 u68 68),Z5730,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1950,Z6993,Z1950,Z1950⟩,Z2780,Z4857⟩,⟨⟨Z1312,Z5865,Z1312,Z1312⟩,⟨Z2150,(R Z7387 u75 75),Z2150,Z2150⟩,Z3033,Z5160⟩⟩,⟨⟨⟨(R u71 Z382 71),Z5417,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u32 Z1522 32),Z6392,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2341,Z7545,Z2341,Z2341⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z743,Z5580,Z743,Z743⟩,⟨(R (R (R Z1736 u33 33) u50 50) u162 162),Z6682,(R (R (R Z1736 u33 33) u50 50) u162 162),(R (R (R Z1736 u33 33) u50 50) u162 162)⟩,⟨(R u113 Z2512 113),Z7731,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3831⟩,⟨⟨Z1134,Z5758,Z1134,Z1134⟩,⟨Z1970,(R Z7300 u75 75),Z1970,Z1970⟩,(R u55 Z2844 55),Z4916⟩,⟨⟨(R u74 Z1352 74),Z6046,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2181 74),(R Z7415 u83 83),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3056,Z5203⟩⟩,⟨⟨⟨Z531,Z5476,Z531,Z531⟩,⟨(R u96 Z1561 96),(R Z6432 u83 83),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),(R Z7583 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3395⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5648,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u35 (R u4 Z1828 4) 35),(R Z6931 u75 75),(R u35 (R u4 Z1828 4) 35),(R u35 (R u4 Z1828 4) 35)⟩,⟨Z2664,Z7811,Z2664,Z2664⟩,Z3885⟩,⟨⟨(R u32 Z1203 32),Z5788,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),(R (R Z7322 u75 75) u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u113 Z2937 113),Z5056⟩,⟨⟨(R Z1409 u75 75),Z6100,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R Z2238 u75 75),Z7447,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5271⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26202 ok26202)
