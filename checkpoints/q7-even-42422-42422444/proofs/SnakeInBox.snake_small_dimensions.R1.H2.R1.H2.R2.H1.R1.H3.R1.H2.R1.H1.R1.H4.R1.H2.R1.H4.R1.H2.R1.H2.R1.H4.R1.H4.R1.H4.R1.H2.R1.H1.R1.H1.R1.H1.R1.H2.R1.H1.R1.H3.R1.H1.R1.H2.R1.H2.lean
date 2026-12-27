import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s33559 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3506479) (lf 891803992932794406) (lf 286731)) (node (lf 99517413531813) (lf 7379517368183718068248) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286983) (lf 9372026965513663807564) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063176) (lf 7748371176069194350600) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 86321394720901) (lf 3260781) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068316686594672459788) (lf 7896161312436369653788) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 185823505580115) (lf 10805673996) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905641074869) (lf 1125977980355641358) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46731190542357) (lf 810731499300347928) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 9371729708147047514152) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 945844442500841494) (lf 5973286937) (lf 5973286937)) (node (lf 140204578660539) (lf 10066509844) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120409073885339) (lf 1144030862041055267) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341807) (lf 8855392017465150701620) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 16375513121) (lf 17114587343) (lf 17114587343)) (node (lf 3293449) (lf 127553416003606) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 134153707094086) (lf 11208417415)) (node (lf 1324087980348203042) (lf 6420178592157042720796) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8560262142083443769480) (lf 9372026971011221946454) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792233005) (lf 9076743914961557405704) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25839664226315) (lf 3277175) (lf 25839664226315) (lf 25839664226315)) (node (lf 11879702695) (lf 8043537107742221467678) (lf 11879702695) (lf 11879702695)) (node (lf 64327135158293) (lf 1157515273717448718) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684415537923154006) (lf 8559982882616152113166) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 100615582834835) (lf 963857187447529502) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639543) (lf 9371846801737359360040) (lf 8120639543) (lf 8120639543)) (node (lf 67626341195803) (lf 891801247240732698) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658419804) (lf 747687700647411732) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537050976269) (lf 6862891436130552741904) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819226783) (lf 7896134305132256542774) (lf 12819226783) (lf 12819226783)) (node (lf 1810649) (lf 1107994370789785670) (lf 1810649) (lf 1810649)) (node (lf 3178773) (lf 91269800181786) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110512261111943) (lf 3195219) (lf 137455329034356) (lf 110512261111943)) (node (lf 57727649128487) (lf 8043555121041219354652) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027448519) (lf 1157502079175065608) (lf 14027448519) (lf 14027448519)) (node (lf 139654084542638) (lf 84671790792716) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 113811198713999) (lf 3391869) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703081) (lf 7379535385880762466334) (lf 7583703081) (lf 7583703081)) (node (lf 47834326425623) (lf 1157560353694859278) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 747675610717143054) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1253401) (lf 981880382318559267) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 7822230229749414133804) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 1157540563961659428) (lf 6241869909) (lf 6241869909)) (node (lf 17114816703) (lf 13288128532) (lf 17114816703) (lf 17114816703))) (node (node (lf 52228882882575) (lf 7896026197850478526480) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548465) (lf 9372080996614564446262) (lf 1548465) (lf 1548465)) (node (lf 16443580645) (lf 1157562558757945448) (lf 16443580645) (lf 16443580645)) (node (lf 3293467) (lf 1044919783193903130) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7379454317793767399556) (lf 3514795) (lf 1108013059601694824) (lf 7379454317793767399556)) (node (lf 97318121808009) (lf 7379535384781250838556) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436416017) (lf 1157552656710696968) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 891789699281633292) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907356971112272592904) (lf 774698303698001936) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93091568025198314593222676) (lf 7896161313535881281566) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164759) (lf 141302814277652) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854496202495295672) (lf 9224263827654508593166) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50029859676187) (lf 1144016568389681187) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107765) (lf 9150485876150976970798) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 1157540564095877158) (lf 6376087639) (lf 6376087639)) (node (lf 3219847) (lf 1126027458379579412) (lf 3219847) (lf 3219847))) (node (node (lf 270367) (lf 7379400274593406222360) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 9372026955618059157562) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 675614712372822024) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 137449960325156) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 8560235097389424853030) (lf 1204359)) (node (lf 99517413499013) (lf 8043618169236979400728) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 9372026966613175435342) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579047833768) (lf 747672312182259720) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 95118293049477) (lf 3408241) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686309) (lf 8043744272225569259548) (lf 11879686309) (lf 11879686309)) (node (lf 118211795902611) (lf 1157552656979132428) (lf 118211795902611) (lf 118211795902611)) (node (lf 134705544077493) (lf 82472901722126) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1243039680132481045) (lf 711654505380560924) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 135802505322647) (lf 8855256902879259574312) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885015) (lf 88520753250326) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034555501002938) (lf 1098960780235292692) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 120409073868947) (lf 1144034160575987747) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228309023) (lf 9372026952319524274228) (lf 4228309023) (lf 4228309023)) (node (lf 778329) (lf 17248993398) (lf 778329) (lf 778329)) (node (lf 3244301) (lf 137449020801046) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541666230281) (lf 3162439) (lf 14093746258) (lf 22541666230281)) (node (lf 127005875314855) (lf 7600770212876601507868) (lf 127005875314855) (lf 127005875314855)) (node (lf 1786060) (lf 9372026973210245202010) (lf 1786060) (lf 1786060)) (node (lf 13429788191944845393964) (lf 7305550241306580729868) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 43433863553039) (lf 3424633) (lf 43433863553039) (lf 43433863553039)) (node (lf 11745419407) (lf 7379481342685233922078) (lf 11745419407) (lf 11745419407)) (node (lf 7852433429) (lf 9530515470) (lf 7852433429) (lf 7852433429)) (node (lf 140204444672243) (lf 90169483231246) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118207768879239) (lf 1144006672784883747) (lf 118207768879239) (lf 118207768879239)) (node (lf 8120639529) (lf 9150512894450206359592) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139091) (lf 1157552657918656538) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975708) (lf 1044925280483049492) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736230924) (lf 6862900443329807499280) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516153) (lf 9371900852629469298742) (lf 516153) (lf 516153)) (node (lf 1777873) (lf 1044950573076250706) (lf 1777873) (lf 1777873)) (node (lf 3162391) (lf 9076545766473557393434) (lf 3162391) (lf 3162391)))) (node (node (node (lf 92919001325701) (lf 3342675) (lf 9002956972751445442630) (lf 92919001325701)) (node (lf 57727649128457) (lf 7379481341585722294300) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695943) (lf 141296371138568) (lf 1695943) (lf 1695943)) (node (lf 13577380161132188991536) (lf 9002704739286475030540) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 927828394321764486) (lf 3539325) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879702673) (lf 7896044219945569435678) (lf 11879702673) (lf 11879702673)) (node (lf 65426780905495) (lf 88521021014036) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445145505848) (lf 108861181181966) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210760) (lf 819754091852234787) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107355) (lf 7822320301741961707564) (lf 12685107355) (lf 12685107355)) (node (lf 6241820701) (lf 1098968479837356068) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 16375513108) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550798358) (lf 7822320286348798918672) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515681) (lf 9371864826031473524794) (lf 1515681) (lf 1515681)) (node (lf 1908967) (lf 137449758998636) (lf 1908967) (lf 1908967)) (node (lf 3490077) (lf 7305658340891777351716) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 128105521160329) (lf 8043618171436002656284) (lf 128105521160329) (lf 128105521160329)) (node (lf 16174948559) (lf 1157559253780561928) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 1107962482066817036) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724190736521) (lf 837748699420712976) (lf 79724190736521) (lf 79724190736521)) (node (lf 134153036562613) (lf 8855419026968287068190) (lf 134153036562613) (lf 134153036562613)) (node (lf 9076798002144061571222) (lf 141303753916436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827377979451) (lf 9076743918260092289038) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50029859659787) (lf 1135017065582231587) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107381) (lf 9150666020136072118318) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 1107976778603741222) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 6125012669280108625942) (lf 3293443) (lf 3293443))) (node (node (lf 1319071) (lf 6420178589958019465240) (lf 1319071) (lf 1319071)) (node (lf 179226167279687) (lf 8855365006862502707272) (lf 179226167279687) (lf 179226167279687)) (node (lf 1621357445551554600) (lf 1044909887320129544) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3326247) (lf 9002956954059747770404) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 11074117765) (lf 3408193) (lf 9224317884044176670758) (lf 11074117765)) (node (lf 1026915284316102788) (lf 7896107267041817853976) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128107668906183) (lf 9150548947436481200212) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930667) (lf 115457848393736) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 774704907479523460) (lf 3506545) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12684992653) (lf 9371927859933582409756) (lf 12684992653) (lf 12684992653)) (node (lf 1089990970954121427) (lf 1107974028415385612) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9150688575524852891828) (lf 675618016679084046) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47830836387863) (lf 927827290380066844) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974287310998) (lf 8043618178033072422952) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564368537) (lf 1107974029086474262) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 10334978068) (lf 2072701) (lf 2072701))) (node (node (lf 981886983818403986) (lf 1144052852273938467) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341855) (lf 9150422830154240180278) (lf 8523341855) (lf 8523341855)) (node (lf 729169) (lf 945864784204152902) (lf 729169) (lf 729169)) (node (lf 3211535) (lf 1044917584170647574) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188989885655154697) (lf 3293511) (lf 15570141288) (lf 1188989885655154697)) (node (lf 1035923583082487942) (lf 8855148809891132719132) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7315496973) (lf 9372081028500401651824) (lf 7315496973) (lf 7315496973)) (node (lf 16174932143) (lf 9395404812) (lf 16174932143) (lf 16174932143))) (node (node (lf 43433863667727) (lf 3539321) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819226791) (lf 7822230222052832739358) (lf 12819226791) (lf 12819226791)) (node (lf 1098999269854716114) (lf 1044923633766301710) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310192311) (lf 738668411462385678) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782145171) (lf 1080958476085461027) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 8855419032465845207080) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356819) (lf 1157559254988521498) (lf 138003676356819) (lf 138003676356819)) (node (lf 2089087) (lf 1125990074983677972) (lf 2089087) (lf 2089087))) (node (node (lf 990895282853224588) (lf 8043492064049366286352) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 466993) (lf 9298122883533751631926) (lf 466993) (lf 466993)) (node (lf 1712289) (lf 1098993768604794962) (lf 1712289) (lf 1712289)) (node (lf 3408153) (lf 10335649818) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187435657) (lf 3473755) (lf 9003056051943247773766) (lf 110511187435657)) (node (lf 101716168335525) (lf 8043591149838238384156) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695887) (lf 738678858701897736) (lf 1695887) (lf 1695887)) (node (lf 16175145169) (lf 7748380185467472363532) (lf 16175145169) (lf 16175145169))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 9297996769550045495326) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748119) (lf 91270269943828) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456473) (lf 134149948997646) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119309428007049) (lf 954863182198259747) (lf 119309428007049) (lf 119309428007049)) (node (lf 16845856923) (lf 9372080991117006307372) (lf 16845856923) (lf 16845856923)) (node (lf 14832853205) (lf 1157562554194542628) (lf 14832853205) (lf 14832853205)) (node (lf 1056881) (lf 1098987168514752532) (lf 1056881) (lf 1056881))) (node (node (lf 105014031999119) (lf 9298059812248247402512) (lf 105014031999119) (lf 105014031999119)) (node (lf 2105505) (lf 8043744288718243676218) (lf 2105505) (lf 2105505)) (node (lf 2023655) (lf 76974940848136) (lf 2023655) (lf 2023655)) (node (lf 3440927) (lf 9002758795676143108132) (lf 3440927) (lf 3440927)))) (node (node (node (lf 42334217674763) (lf 3178857) (lf 42334217674763) (lf 42334217674763)) (node (lf 8560118009301034107016) (lf 9371783744745506291740) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027432081) (lf 88520081440780) (lf 14027432081) (lf 14027432081)) (node (lf 1675405039931916340) (lf 747675606019375118) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 7674638256168252850316) (lf 963849490866135056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1499191) (lf 9372026940224896368670) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 738678859641421846) (lf 1777753) (lf 1777753)) (node (lf 13946306041455445884986) (lf 1098956382189486094) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 10404368998033204142090) (lf 1117004865827602467) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685058221) (lf 7822239241346715402292) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 17248600134) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 9076491721079005593622) (lf 3416479) (lf 3416479))) (node (node (lf 303139) (lf 7822131139562495524888) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 9150548940839411433544) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803301) (lf 9076473698983914684424) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522857) (lf 115459861659686) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 13355786375) (lf 3522881) (lf 9076897053841562697766) (lf 13355786375)) (node (lf 30239724216359) (lf 9372026936926361485336) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874766045382) (lf 9372081013107238862932) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 59930564993069) (lf 135249057988616) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 918828892453707908) (lf 3309941) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1433647) (lf 6420223629252828135454) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113170) (lf 1157507577135939598) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 69827109511255) (lf 6125012664882062114830) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1252047977422454807) (lf 783713199668355102) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1515577) (lf 7822320299542938452008) (lf 1515577) (lf 1515577)) (node (lf 9150562459341049888920) (lf 1157515274522755098) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 68727732019293) (lf 84669643309076) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 33537051025429) (lf 7379382255796850196496) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325179) (lf 9150485880549023481910) (lf 17114325179) (lf 17114325179)) (node (lf 1827033) (lf 108862456561734) (lf 1827033) (lf 1827033)) (node (lf 3440913) (lf 90170288537626) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92918464454791) (lf 3539273) (lf 16375513196) (lf 92918464454791)) (node (lf 26940786663461) (lf 6862945485923151052828) (lf 26940786663461) (lf 26940786663461)) (node (lf 120960239378572) (lf 17247862817) (lf 120960239378572) (lf 120960239378572)) (node (lf 17114456239) (lf 7305586270103599759372) (lf 17114456239) (lf 17114456239))) (node (node (lf 9961593105864873598986) (lf 3244411) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7583703087) (lf 7896026205547059920926) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 78073983500302) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 91268994875406) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7896026205551489900690) (lf 819750793317302307) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16711622837) (lf 9372026945722454507560) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 747687708901818404) (lf 14698569883) (lf 14698569883)) (node (lf 115457138711704186634616894) (lf 1044926379994693652) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 34636696870927) (lf 7379481334988652527632) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 9150666024534118629430) (lf 1564849) (lf 1564849)) (node (lf 1892581) (lf 141302814310504) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 8560181047596826542106) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7379382255801213173892) (lf 3408225) (lf 9224480031222948347974) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 7896026204447548293148) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436448841) (lf 1157533965012746248) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 9396125708) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 684626310546522128) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864357) (lf 9150485867354883948574) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804653068499) (lf 2105364) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302812360920) (lf 8560181040999756775438) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972878685320454280) (lf 1135007169977434147) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124077) (lf 8043618181331607306286) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 17248337958) (lf 14832804045) (lf 14832804045)) (node (lf 2105585) (lf 1108000964973576212) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843104918) (lf 9372026932528314974224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 21743894600) (lf 9150566947541339553850) (lf 21743894600) (lf 21743894600)) (node (lf 16577781927) (lf 7305550239107557474312) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 127554355527716) (lf 3227941) (lf 3227941)))) (node (node (node (lf 42334217805837) (lf 3539307) (lf 42334217805837) (lf 42334217805837)) (node (lf 1523886) (lf 7822338307344378200092) (lf 1523886) (lf 1523886)) (node (lf 1728595) (lf 725164211797442572) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 1044913185855012878) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 1143993478645309456) (lf 14161207443) (lf 14161207443)) (node (lf 11437260579666835849238) (lf 8043564134837543878696) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973401625) (lf 10805755926) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140411) (lf 9224470993237368012814) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 102815008792731) (lf 1080977167783411747) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091053) (lf 8043618184630142189620) (lf 16980091053) (lf 16980091053)) (node (lf 14967070879) (lf 17248878696) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 7748380190965030502422) (lf 3547567) (lf 3547567))) (node (node (lf 10773132750418941878306) (lf 7379481339386699038744) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1035945575462789254) (lf 9372062992111659581512) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136905372803273) (lf 7748326140072920563720) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522861) (lf 135251071254566) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 17314365450) (lf 3391797) (lf 9002902911963730853926) (lf 17314365450)) (node (lf 95119098552453) (lf 7600878297068635340824) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047028807) (lf 9372062994310682837068) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052579048063144) (lf 91268592222216) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865974057410572) (lf 8043735265026314502172) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 185823505596499) (lf 891801246301208588) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664461525) (lf 5682272792713718054926) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801155093) (lf 918817891967852568) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 7379508369780556333096) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901657) (lf 1157540563022135318) (lf 8120901657) (lf 8120901657)) (node (lf 138005018534075) (lf 945838390622994452) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 102815008776339) (lf 1080981565829988387) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 9150539922645040398388) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 16375881844) (lf 14966972575) (lf 14966972575)) (node (lf 3326217) (lf 10067214358) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 135253218738246) (lf 13355901063)) (node (lf 100617059377319) (lf 6641539521041959993372) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044953874766045320) (lf 9298276023513268551766) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 13429788193594314408012) (lf 9076897037348888281096) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 43431850270731) (lf 3309943) (lf 43431850270731) (lf 43431850270731)) (node (lf 1450159) (lf 6862963501421172195358) (lf 1450159) (lf 1450159)) (node (lf 7852499029) (lf 747686058359308302) (lf 7852499029) (lf 7852499029)) (node (lf 1684415537923153974) (lf 9076491716680959082510) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 118207768879251) (lf 1116979577059827742) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 9371864816135868874792) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694811) (lf 945844442769276954) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658288700) (lf 11006148628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 7379400270195359711248) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325167) (lf 8855364996966898057270) (lf 17114325167) (lf 17114325167)) (node (lf 1810641) (lf 1157560357452955718) (lf 1810641) (lf 1810641)) (node (lf 3277077) (lf 7305658335394219212826) (lf 3277077) (lf 3277077)))) (node (node (node (lf 84122371432581) (lf 3227987) (lf 137455463252086) (lf 84122371432581)) (node (lf 57727112241161) (lf 9371720694350722990108) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712335) (lf 725157614459142152) (lf 1712335) (lf 1712335)) (node (lf 139653413453998) (lf 7305604284502109274124) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 113811198697607) (lf 3416479) (lf 113811198697607) (lf 113811198697607)) (node (lf 7583703057) (lf 7527109338470707314718) (lf 7583703057) (lf 7583703057)) (node (lf 65426781003799) (lf 1125988427059118094) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393817) (lf 9002758783581515202574) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 13745439023113) (lf 1116988373152940067) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624059232283) (lf 7896026213243641315372) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369947) (lf 1044925284308811812) (lf 8389369947) (lf 8389369947)) (node (lf 17114783967) (lf 14093533204) (lf 17114783967) (lf 17114783967))) (node (node (lf 52231030431767) (lf 9150404794865009737744) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548449) (lf 8043681238323460374586) (lf 1548449) (lf 1548449)) (node (lf 15638241445) (lf 134151224066156) (lf 15638241445) (lf 15638241445)) (node (lf 3391773) (lf 9003056027753991962650) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006739467) (lf 3539297) (lf 9076897090125446414440) (lf 1006739467)) (node (lf 101716168319113) (lf 7600896313666168111132) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965201) (lf 88519813726216) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 9002902897670079692812) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 783705503086960656) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 134702591025317) (lf 8043735266125826129950) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 10805411860) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 8560235084195285319694) (lf 2056315) (lf 2056315))) (node (node (lf 32437539397643) (lf 918844280247222307) (lf 32437539397643) (lf 32437539397643)) (node (lf 4094009373) (lf 8855401021365870575662) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 1044926383820439590) (lf 6376087631) (lf 6376087631)) (node (lf 3227907) (lf 134148204101652) (lf 3227907) (lf 3227907))) (node (node (lf 270365) (lf 7895909108658213191704) (lf 270365) (lf 270365)) (node (lf 1468220762757857351) (lf 9372062984415078187066) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129453998121) (lf 738665108095533064) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211559) (lf 7748524313849688014884) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 9798992004) (lf 3359035) (lf 945847188461338662) (lf 9798992004)) (node (lf 125906229502117) (lf 7527172385566955733016) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286921) (lf 9372062995410194464846) (lf 5973286921) (lf 5973286921)) (node (lf 9150666052578913616040) (lf 9002758780282980319240) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 112710479093893) (lf 3441009) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686285) (lf 8855419025868775440412) (lf 11879686285) (lf 11879686285)) (node (lf 120410819158163) (lf 141296640294924) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513108) (lf 7305586271203111387150) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1243039680132513813) (lf 774704900767768604) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 135801968320663) (lf 9150404808059149271080) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 141297311383574) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663316666) (lf 1125982378402168852) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 837756402579759250) (lf 1135039055815114787) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341879) (lf 9372080995515052818484) (lf 8523341879) (lf 8523341879)) (node (lf 778321) (lf 16778215457) (lf 778321) (lf 778321)) (node (lf 3293453) (lf 8560235088593331830806) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133852274697) (lf 3211591) (lf 134154512400466) (lf 40133852274697)) (node (lf 127004935774343) (lf 7822131141761518780444) (lf 127004935774343) (lf 127004935774343)) (node (lf 1786062) (lf 9372081016405773746266) (lf 1786062) (lf 1786062)) (node (lf 17114734823) (lf 7748272099076415275020) (lf 17114734823) (lf 17114734823))) (node (node (lf 25840603750411) (lf 3449251) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433767) (lf 8043564129339985739806) (lf 1433767) (lf 1433767)) (node (lf 134704738771155) (lf 17248141326) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672215) (lf 7305649321597894688782) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782161559) (lf 918828887084204067) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639513) (lf 9298086847040151207976) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 88521021685786) (lf 16846135515) (lf 16846135515)) (node (lf 1153060609606975676) (lf 90167201529876) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 846764701413228684) (lf 7379409277394614468624) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 516145) (lf 8043744286519220420662) (lf 516145) (lf 516145)) (node (lf 2105561) (lf 1157552661676752978) (lf 2105561) (lf 2105561)) (node (lf 3211543) (lf 108861986488346) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110511187370117) (lf 3359063) (lf 9076743949046417866822) (lf 110511187370117)) (node (lf 89464347826477860678582280) (lf 8043564128240474112028) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13893165199) (lf 725162012505718792) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132188794928) (lf 6125057699778824273932) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 927837190414786694) (lf 3359103) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16174686383) (lf 8043618172535514284062) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 141297579147284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955257345633878072) (lf 115458251046926) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107194376) (lf 1144013269854748707) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845873339) (lf 9371864818334892130348) (lf 16845873339) (lf 16845873339)) (node (lf 8389369933) (lf 1157559255659610148) (lf 8389369933) (lf 8389369933)) (node (lf 1056895) (lf 16509747220) (lf 1056895) (lf 1056895))) (node (node (lf 86441664369572614550798350) (lf 7896107262643771342864) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105529) (lf 8043708259921224646714) (lf 2105529) (lf 2105529)) (node (lf 16577798375) (lf 141304022384748) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 7748380198661611896868) (lf 3522845) (lf 3522845)))) (node (node (node (lf 15944059559947) (lf 3260771) (lf 15944059559947) (lf 15944059559947)) (node (lf 6789194545579406164104) (lf 8855274910680699322396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448465) (lf 1157560353292206088) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 675618010907705358) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 97316510998665) (lf 900799095143424016) (lf 97316510998665) (lf 97316510998665)) (node (lf 134152768102564) (lf 9150566932148176764958) (lf 134152768102564) (lf 134152768102564)) (node (lf 9076770979996205891734) (lf 137449758998548) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727731871803) (lf 9224317870850037137422) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738740763) (lf 1144024264971190307) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 9372026949020989390894) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 1157560355305472038) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 84672461881366) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 6862900447727854010392) (lf 1319069) (lf 1319069)) (node (lf 179226167328839) (lf 9150512912042392404040) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621361843598065704) (lf 1098953083653881864) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3424553) (lf 9076743930354720194596) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 9597689991) (lf 3440961) (lf 9003056034351061729318) (lf 9597689991)) (node (lf 1026919682362613892) (lf 9371864807339775852568) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128106595147913) (lf 9298122900026426048596) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722712141) (lf 127552476479496) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 918820095555379332) (lf 3539313) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390243469) (lf 9372026939125384740892) (lf 97318390243469) (lf 97318390243469)) (node (lf 981902380739747986) (lf 88520215658510) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298262528114529304756) (lf 9002686725987477143566) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832447000599) (lf 954848888546943004) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986675685179542) (lf 8855274917277769089064) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16711885001) (lf 1157560354231730198) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084845) (lf 891797393312530452) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 981886983952621714) (lf 5756068777307456864272) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325111) (lf 9371783759039157452854) (lf 12819325111) (lf 12819325111)) (node (lf 1056857) (lf 1157540566243360838) (lf 1056857) (lf 1056857)) (node (lf 3244303) (lf 9076843001849941131286) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188989886728896521) (lf 3342663) (lf 134155988795496) (lf 1188989886728896521)) (node (lf 1035927981128999046) (lf 9150296715071022415900) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12249124504285802504204) (lf 9372081032898448162936) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 17114652879) (lf 1044912086343385100) (lf 17114652879) (lf 17114652879))) (node (node (lf 9961448981879765196810) (lf 3162491) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11745419407) (lf 8043591150937750011934) (lf 11745419407) (lf 11745419407)) (node (lf 134154915848402) (lf 1157552657113350158) (lf 134154915848402) (lf 134154915848402)) (node (lf 9372063017957968363734) (lf 9002749776382260445198) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 118209782210711) (lf 1135001672419213347) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622839) (lf 9150566937645734903848) (lf 16711622839) (lf 16711622839)) (node (lf 16846151899) (lf 1107974029354909722) (lf 16846151899) (lf 16846151899)) (node (lf 69827243728959) (lf 11140382740) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 17044242358287) (lf 7379454313390888255504) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788214909369626001440) (lf 9371909859828724056118) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9445732885817342951584) (lf 1157560358258262098) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424537) (lf 134150754304026) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261177481) (lf 3539291) (lf 9076843028238220197958) (lf 110512261177481)) (node (lf 92919941079177) (lf 9371756723147742019612) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165199) (lf 747686057956655112) (lf 13893165199) (lf 13893165199)) (node (lf 16175145137) (lf 108861046964236) (lf 16175145137) (lf 16175145137))) (node (node (lf 9346855575561) (lf 3473791) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686377) (lf 9371783745845017919518) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415303) (lf 141298384551956) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456441) (lf 135249460641806) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 972865490711134344) (lf 981884780365135907) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1126004373065261210) (lf 7379508373079091216430) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853197) (lf 11140382753) (lf 14832853197) (lf 14832853197)) (node (lf 2105599) (lf 1044950569250865172) (lf 2105599) (lf 2105599))) (node (node (lf 122606218043535) (lf 9371846788543219826704) (lf 122606218043535) (lf 122606218043535)) (node (lf 9445588753034933305504) (lf 9298122885732774887482) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1892551) (lf 5534662808028219293704) (lf 1892551) (lf 1892551)) (node (lf 3490079) (lf 9076545771971115532324) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740957921293) (lf 3211625) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550791341) (lf 7822320292945868685340) (lf 12550791341) (lf 12550791341)) (node (lf 16174948553) (lf 141296639574028) (lf 16174948553) (lf 16174948553)) (node (lf 1675407238955171892) (lf 9529622542) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7674638256168252850312) (lf 1080943082922598416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424767508503) (lf 9372062969021915398174) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401685) (lf 1157515274254319638) (lf 5973401685) (lf 5973401685)) (node (lf 13946297033705294348346) (lf 1107963581578444814) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 10404369013426366930954) (lf 1135019264605519907) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685058205) (lf 7896026217641687826484) (lf 12685058205) (lf 12685058205)) (node (lf 14967070935) (lf 14094180434) (lf 14967070935) (lf 14967070935)) (node (lf 3449251) (lf 90170020102166) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 8043492068447412797464) (lf 319523) (lf 319523)) (node (lf 118211393151111) (lf 8855419050058031251528) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789388489) (lf 6125012661583527231496) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375405) (lf 127554489745446) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 10134610055) (lf 3547567) (lf 115462009143366) (lf 10134610055)) (node (lf 10846928735012546469922) (lf 9372080980121890029592) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 972891882211819656) (lf 9298140915524447191126) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 68727060930637) (lf 137448081276936) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046286980976582788) (lf 3342709) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1360121175547961382) (lf 6862945487022662680606) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1744981) (lf 725164211931660302) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 84671925010446) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1252047979033067543) (lf 810734797835231262) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825655861) (lf 7896107275837910876200) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 747686059164614682) (lf 1794139) (lf 1794139)) (node (lf 68727732019261) (lf 1098962979258581012) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51129237069845) (lf 7600743184681767469072) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819292335) (lf 9371846809433940754486) (lf 12819292335) (lf 12819292335)) (node (lf 1827025) (lf 141300532609094) (lf 1827025) (lf 1827025)) (node (lf 3457297) (lf 7748371185964799000602) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110510650499207) (lf 3391821) (lf 16509747308) (lf 110510650499207)) (node (lf 31338833174565) (lf 7379454319987958022172) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 141303753916449) (lf 1695823) (lf 1695823)) (node (lf 139654084739278) (lf 8559964867118130970636) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 96216999387271) (lf 3277179) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288702993) (lf 8043600158137004769310) (lf 3288702993) (lf 3288702993)) (node (lf 65426915254343) (lf 1098966829294845966) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372063017957162926262) (lf 7305658328797149446158) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7896026202252887867526) (lf 918829986595848227) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416524441) (lf 9298275998224501112872) (lf 12416524441) (lf 12416524441)) (node (lf 138003407855771) (lf 11007172644) (lf 138003407855771) (lf 138003407855771)) (node (lf 14093889002893577273406) (lf 91266713174036) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 52228882915343) (lf 7379508356586416799760) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 9372026953419035902006) (lf 1564833) (lf 1564833)) (node (lf 1990885) (lf 1157559260223012968) (lf 1990885) (lf 1990885)) (node (lf 3162395) (lf 8560235090792355086362) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7379454313395251101828) (lf 3440993) (lf 1044950569519480914) (lf 7379454313395251101828)) (node (lf 101716168335497) (lf 8043600157037493141532) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965261) (lf 945844441561317384) (lf 7583965261) (lf 7583965261)) (node (lf 16846332147) (lf 134149814779916) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175837705) (lf 702640709056036880) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325524299813) (lf 8043699237328807100446) (lf 64325524299813) (lf 64325524299813)) (node (lf 122609976631447) (lf 108862456250388) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854497302812360888) (lf 891790798793261070) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 1144014369366392867) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 9297996778346138517550) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 891803996489564198) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 127550597431316) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843104910) (lf 9372080975723843518480) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 21743960136) (lf 9298140900131284402234) (lf 21743960136) (lf 21743960136)) (node (lf 15503777959) (lf 7748272096877392019464) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 11006738468) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9887797112474236461066) (lf 3178861) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1417261) (lf 8043699236229295472668) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 738678858970333196) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 78072573493262) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161240211) (lf 702645107102547992) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544570728470) (lf 8855220874082240544808) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 8120901717) (lf 17248206870) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 9224480000436622770190) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120407194837147) (lf 1135020364117164067) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091037) (lf 7822320306140008218676) (lf 16980091037) (lf 16980091037)) (node (lf 14967038159) (lf 1319020) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 9076545764274534137878) (lf 3383707) (lf 3383707))) (node (node (lf 1315075283132653602) (lf 7600842268271616311320) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1035945575865442438) (lf 9372081006510169096264) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136905372803241) (lf 8559982879317617229832) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359023) (lf 137450094542886) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 1106053) (lf 3424565) (lf 9076689888258703278118) (lf 1106053)) (node (lf 125905692598437) (lf 9371765728147973521432) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528713) (lf 9372081008709192351820) (lf 4899528713) (lf 4899528713)) (node (lf 8855486620552901755048) (lf 7305658325498614562824) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112710479126669) (lf 3342701) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068532865973856010252) (lf 8855392004271011168284) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 120410953392339) (lf 945844441829752844) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461493) (lf 6051207674188580175886) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801187861) (lf 1116976278524944408) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 7379517376979811090472) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 1044923634303172630) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663513306) (lf 1044917583901540372) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 120407194820755) (lf 1144031961552699427) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341883) (lf 9298113875234985246772) (lf 8523341883) (lf 8523341883)) (node (lf 17114587295) (lf 17248977012) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 134150485868566) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 137452242026566) (lf 13356032135)) (node (lf 96218610196615) (lf 6862900449926877265948) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698537165) (lf 9372081014206750490710) (lf 14698537165) (lf 14698537165)) (node (lf 13429788193594314407980) (lf 6124958620587021942796) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 25840603766799) (lf 3375481) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702695) (lf 8043555122140730982430) (lf 11879702695) (lf 11879702695)) (node (lf 6241820693) (lf 9529729038) (lf 6241820693) (lf 6241820693)) (node (lf 1684412239320891446) (lf 9224065669270903930894) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 100615985504407) (lf 1134993975837745182) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639541) (lf 7896134297435675148328) (lf 8120639541) (lf 8120639541)) (node (lf 12765696389844770185242) (lf 1157540563290570778) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 114852675792889672121417788) (lf 891802890870751252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 8043483056850111528976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325151) (lf 9150512902146787754038) (lf 17114325151) (lf 17114325151)) (node (lf 2105565) (lf 1126008769299300422) (lf 2105565) (lf 2105565)) (node (lf 3293461) (lf 7748380193164053757978) (lf 3293461) (lf 3293461)))) (node (node (node (lf 92918464454789) (lf 3277139) (lf 8560235114981610897478) (lf 92918464454789)) (node (lf 26940786647049) (lf 6715398554930970476572) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448463) (lf 1157503178686709768) (lf 14027448463) (lf 14027448463)) (node (lf 1974385) (lf 7748326142271943819276) (lf 1974385) (lf 1974385))) (node (node (lf 113811198828687) (lf 3473789) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702701) (lf 7600896314765679738910) (lf 11879702701) (lf 11879702701)) (node (lf 65427317907527) (lf 88520752545812) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440393785) (lf 9076545759876487626766) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31337759301641) (lf 1135002771930857507) (lf 31337759301641) (lf 31337759301641)) (node (lf 67624193450011) (lf 9371765739143089799212) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869853) (lf 1157552658589745188) (lf 6241869853) (lf 6241869853)) (node (lf 17114783935) (lf 15570108436) (lf 17114783935) (lf 17114783935))) (node (node (lf 86440483642843358226989070) (lf 9371765723749927010320) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2105533) (lf 8855337977568157040698) (lf 2105533) (lf 2105533)) (node (lf 16443547813) (lf 141303619682412) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 9076843004048964386842) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1812045835) (lf 3162467) (lf 1812045835) (lf 1812045835)) (node (lf 128105521160357) (lf 7822257242551085383708) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448525) (lf 141296371859464) (lf 14027448525) (lf 14027448525)) (node (lf 1126035163149394130) (lf 8560235083095773691916) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 82209907429036952849072136) (lf 810727101253836816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103366442524836) (lf 8043744273325080887326) (lf 103366442524836) (lf 103366442524836)) (node (lf 9076798002144061571270) (lf 17247862804) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979499) (lf 945833994321805326) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 50029725442059) (lf 954873077803057187) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107757) (lf 9150548926545760272430) (lf 8389107757) (lf 8389107757)) (node (lf 8523604059) (lf 91270270517286) (lf 8523604059) (lf 8523604059)) (node (lf 3260675) (lf 1108019656671526932) (lf 3260675) (lf 3260675))) (node (node (lf 270361) (lf 8043483061248158040088) (lf 270361) (lf 270361)) (node (lf 1468220762757857351) (lf 9372080998813587701818) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66527500509225) (lf 747672307484491784) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260711) (lf 9076689887159191650340) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 9463472261) (lf 3350935) (lf 9002956955159259398182) (lf 9463472261)) (node (lf 810742502202318980) (lf 7600959361861928157208) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7047028745) (lf 9372081009808703979598) (lf 7047028745) (lf 7047028745)) (node (lf 8255283307) (lf 9076545756577952743432) (lf 8255283307) (lf 8255283307))) (node (node (lf 112711552835717) (lf 3457393) (lf 112711552835717) (lf 112711552835717)) (node (lf 12684992677) (lf 9150566931048665137180) (lf 12684992677) (lf 12684992677)) (node (lf 120410953375891) (lf 1098966829160628236) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618513076) (lf 7748308128972945932302) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237015) (lf 810733698323603484) (lf 1237015) (lf 1237015)) (node (lf 855785096552431766) (lf 9371765736944066543656) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564368585) (lf 1098966829831716886) (lf 14564368585) (lf 14564368585)) (node (lf 1135045111048782010) (lf 738675003700232212) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 981871590655615122) (lf 1144046255204073507) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228243487) (lf 7896044233139708969014) (lf 4228243487) (lf 4228243487)) (node (lf 761945) (lf 16778535034) (lf 761945) (lf 761945)) (node (lf 3326221) (lf 9002956946363166375958) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40134926016521) (lf 3227975) (lf 135254024044626) (lf 40134926016521)) (node (lf 819750800968704134) (lf 7895918118056491204636) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1679437) (lf 9298276037806919712880) (lf 1679437) (lf 1679437)) (node (lf 17114734799) (lf 8559928838321111941132) (lf 17114734799) (lf 17114734799))) (node (node (lf 43432789794827) (lf 3473785) (lf 43432789794827) (lf 43432789794827)) (node (lf 1564847) (lf 6862999530218191224862) (lf 1564847) (lf 1564847)) (node (lf 1098999269854716114) (lf 891801246435426318) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672183) (lf 7748371179367729233934) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100615985488019) (lf 927836086473162787) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 8855401018067335692328) (lf 12416639157) (lf 12416639157)) (node (lf 14832853147) (lf 141297579819034) (lf 14832853147) (lf 14832853147)) (node (lf 1153060609606779068) (lf 1098968476816801812) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 990895282853224602) (lf 7600770206279531741200) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1056831) (lf 8855401025763917086774) (lf 1056831) (lf 1056831)) (node (lf 1777825) (lf 115459526328402) (lf 1777825) (lf 1777825)) (node (lf 3277079) (lf 115459056353306) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110512261111941) (lf 3424599) (lf 9224317901636362715206) (lf 110512261111941)) (node (lf 89464347826477860678565896) (lf 6862999529118679597084) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1827023) (lf 1157507576733286408) (lf 1827023) (lf 1827023)) (node (lf 13577380161131920359472) (lf 90169349013516) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 927837191354318991) (lf 3383707) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879686313) (lf 8855274911780210950174) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 90170758299668) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 127552879132686) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101715094462601) (lf 900819985864507427) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819325083) (lf 9150548925446248644652) (lf 12819325083) (lf 12819325083)) (node (lf 6241755165) (lf 1157560355171254308) (lf 6241755165) (lf 6241755165)) (node (lf 1056893) (lf 16778215444) (lf 1056893) (lf 1056893))) (node (node (lf 86441664369572614550765582) (lf 8043681215233716191248) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1450145) (lf 7896161328929044070458) (lf 1450145) (lf 1450145)) (node (lf 15638257863) (lf 1157562559697469558) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 8560036937906308562980) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42332338626571) (lf 3309923) (lf 42332338626571) (lf 42332338626571)) (node (lf 8560118009301034123428) (lf 9150422815860589019164) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432137) (lf 1125988426656464904) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 693632409685622798) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697043081) (lf 927820693310300176) (lf 114908697043081) (lf 114908697043081)) (node (lf 134153036538020) (lf 9298140884738121613342) (lf 134153036538020) (lf 134153036538020)) (node (lf 9076798002144061472918) (lf 725164212468531222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243630683) (lf 1044913186124136462) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 50031738707979) (lf 963882476215304227) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107357) (lf 9372062977818008420398) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 1125991177113255974) (lf 8523604047) (lf 8523604047)) (node (lf 3326211) (lf 7748326147769501958166) (lf 3326211) (lf 3326211))) (node (node (lf 1319065) (lf 7379409281792660979736) (lf 1319065) (lf 1319065)) (node (lf 118211393167559) (lf 9298113886230101524552) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 1107960283042840584) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457321) (lf 9224317882944665042980) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 10134560903) (lf 3473729) (lf 9076843010646034153510) (lf 10134560903)) (node (lf 1026919682631049348) (lf 7822347312344609701912) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128107132035209) (lf 9371909876321398472788) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478797) (lf 9127690248) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891648401540) (lf 3178869) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460010125) (lf 9372062967922403770396) (lf 103915460010125) (lf 103915460010125)) (node (lf 1089988771796639890) (lf 141296773791758) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298276040562678857908) (lf 9076473702282449567758) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 47832447049751) (lf 1080949679992365084) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 9150422822457658785832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 1125988427595989014) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084829) (lf 945840589646282772) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1286173) (lf 5829855753602429288464) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 7600959378354602573878) (lf 12819325103) (lf 12819325103)) (node (lf 106390194915959185433296928) (lf 1044943976006484038) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375377) (lf 9224416954439885979670) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188989886728962057) (lf 3424585) (lf 135255500439656) (lf 1188989886728962057)) (node (lf 1035927981531652230) (lf 9297870667660967264284) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027432077) (lf 88520216551438) (lf 14027432077) (lf 14027432077)) (node (lf 17114652847) (lf 1098955282677137420) (lf 17114652847) (lf 17114652847))) (node (node (lf 9961593097067841052682) (lf 3187075) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3288719405) (lf 6863008537417445982238) (lf 3288719405) (lf 3288719405)) (node (lf 134155184283858) (lf 78072573599758) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372063017957968363702) (lf 9076536752677232869390) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 6715326495144419672198) (lf 1144008871808172067) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622761) (lf 9150666016837537234984) (lf 12416622761) (lf 12416622761)) (node (lf 14967070875) (lf 1125988427864424474) (lf 14967070875) (lf 14967070875)) (node (lf 14093889002893577470046) (lf 891803990382395412) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 34636696870935) (lf 7895963147455695224848) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564861) (lf 9150566945342316298294) (lf 1564861) (lf 1564861)) (node (lf 876579) (lf 1126015366369067090) (lf 876579) (lf 876579)) (node (lf 3473689) (lf 135250265948186) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 1098987168515063878) (lf 110512261243017)) (node (lf 128104447402149) (lf 6863008536317934354460) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965263) (lf 10805641224) (lf 7583965263) (lf 7583965263)) (node (lf 16174948529) (lf 115458116829196) (lf 16174948529) (lf 16174948529))) (node (node (lf 26939175854093) (lf 3506559) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686353) (lf 7600959365160463040542) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415255) (lf 1318932) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641238713) (lf 137448483930126) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 972878685320454294) (lf 1080963973643681827) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548349) (lf 7896026214343152943150) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 11141390374) (lf 16980353243) (lf 16980353243)) (node (lf 2105597) (lf 115455969345556) (lf 2105597) (lf 2105597))) (node (node (lf 7010483411371519295630) (lf 9371864802941729341456) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5704884297) (lf 9371909862027747311674) (lf 5704884297) (lf 5704884297)) (node (lf 1892519) (lf 6124958618387998687240) (lf 1892519) (lf 1892519)) (node (lf 3178789) (lf 108862657576996) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42333143965709) (lf 3309929) (lf 42333143965709) (lf 42333143965709)) (node (lf 1425580) (lf 8043681221830785957916) (lf 1425580) (lf 1425580)) (node (lf 14027399313) (lf 725162012774154252) (lf 14027399313) (lf 14027399313)) (node (lf 136905641320629) (lf 891790796242714638) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7674638256168252833928) (lf 1116971880478433296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638307581975) (lf 9372080983420424912926) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401673) (lf 747686058896179222) (lf 5973401673) (lf 5973401673)) (node (lf 13946306040904549089338) (lf 1125977980356362254) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 10404369013426501148682) (lf 1144026463994478627) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091061) (lf 9371765743541136310324) (lf 16980091061) (lf 16980091061)) (node (lf 14967070927) (lf 17248698450) (lf 14967070927) (lf 14967070927)) (node (lf 3482023) (lf 91269531746326) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 7379454317788934766616) (lf 1351717) (lf 1351717)) (node (lf 1035945575865450695) (lf 9298239987019668127816) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136904835899561) (lf 84671522357256) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391789) (lf 11140956198) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 11208351879) (lf 3178821) (lf 127556637229126) (lf 11208351879)) (node (lf 1324083581899038754) (lf 6198817663272125448220) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1044949476249747592) (lf 9371927891819419615318) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930605) (lf 7748524298456525225992) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3211639) (lf 1171471) (lf 1171471)) (node (lf 1360121175547961358) (lf 7379454321087469649950) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 7852433491) (lf 1157509776159227918) (lf 7852433491) (lf 7852433491)) (node (lf 66528440148023) (lf 7305604285601620901902) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252047979033116695) (lf 900806791724818462) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825655849) (lf 8043681228427855724584) (lf 3825655849) (lf 3825655849)) (node (lf 67626206978131) (lf 10805788698) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329366109) (lf 1107970178647539732) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537051025421) (lf 7895891089861657165840) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292319) (lf 7896125297933001785398) (lf 12819292319) (lf 12819292319)) (node (lf 2105567) (lf 1098987171535028294) (lf 2105567) (lf 2105567)) (node (lf 3490065) (lf 8560027925209495666714) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92919001325703) (lf 3359055) (lf 16778215532) (lf 92919001325703)) (node (lf 22542605918217) (lf 8043537106642709839900) (lf 22542605918217) (lf 22542605918217)) (node (lf 1504253957957607494) (lf 137449759055994) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 139654084739246) (lf 9002686724887965515788) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 113809185431687) (lf 3309947) (lf 113809185431687) (lf 113809185431687)) (node (lf 7583703085) (lf 9150404802561591132190) (lf 7583703085) (lf 7583703085)) (node (lf 48934106488855) (lf 1157559254183215118) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 7748380186566983991310) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7896026205551489900678) (lf 927837185984806947) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16711622825) (lf 9372062974519473537064) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 891802896977936420) (lf 16846119067) (lf 16846119067)) (node (lf 14093889002893308837950) (lf 1098969576328445972) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 52231030431771) (lf 7822230214356251344912) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 9298276005921082507318) (lf 2105535) (lf 2105535)) (node (lf 1990887) (lf 1157560359734657128) (lf 1990887) (lf 1990887)) (node (lf 3244315) (lf 9002956948562189631514) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7379454317793297612932) (lf 3473761) (lf 9003056058540317540434) (lf 7379454317793297612932)) (node (lf 128105521160359) (lf 9150404801462079504412) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436448785) (lf 1157540562082611208) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 135249326424076) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398537) (lf 711647908310794256) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987297813) (lf 9371864810638310735902) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 141301337702420) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812229816) (lf 9002902898769591320590) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 17044376608779) (lf 981886979388424227) (lf 17044376608779) (lf 17044376608779)) (node (lf 8389107771) (lf 9371783754641110941742) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 1157533967026012198) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 1099005860212703252) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843072142) (lf 5829873772398985314328) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 21743960140) (lf 9371927876426256826426) (lf 21743960140) (lf 21743960140)) (node (lf 1908841) (lf 639585921125171208) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 134151425392676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9887797121270329483274) (lf 3195245) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 59927477723173) (lf 9371864809538799108124) (lf 59927477723173) (lf 59927477723173)) (node (lf 1522266157846528083) (lf 1157515273583230988) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028021) (lf 1098956382188765198) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 115459056910483) (lf 711652306357305368) (lf 115459056910483) (lf 115459056910483)) (node (lf 93696104730989123407757334) (lf 9150368779262130241576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 891801246972297238) (lf 5973385241) (lf 5973385241)) (node (lf 140204578857179) (lf 693636807732150292) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 102814874558611) (lf 1117009263874179107) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 9371864822732938641460) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 1056876) (lf 17114587351) (lf 17114587351)) (node (lf 3178761) (lf 108861718052886) (lf 3178761) (lf 3178761))) (node (node (lf 1315079681179164706) (lf 7379508360984463310872) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1646665) (lf 9371900864724097204300) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 9076491713382424199176) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440943) (lf 7748524314949199642662) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 1204357) (lf 3359031) (lf 9224263840848648126502) (lf 1204357)) (node (lf 99517145063557) (lf 7379535382582227583000) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 9150666037728258162766) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150634525732254580904) (lf 7748380183268449107976) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307602444) (lf 9298113862040845713436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 133605092925651) (lf 1157540562351046668) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664330421) (lf 6124994650483552600078) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1243039678521868309) (lf 1134990677302861848) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 135802505322663) (lf 7896026211044618059816) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384969) (lf 1157552657650221078) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663513274) (lf 82470620020756) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 120409073901723) (lf 1135026961187029027) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309039) (lf 9371900851529957670964) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 16510099574) (lf 778333) (lf 778333)) (node (lf 3195149) (lf 135249997512726) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3342661) (lf 127557442535506) (lf 1122313)) (node (lf 127005338443943) (lf 7379409283991684235292) (lf 127005338443943) (lf 127005338443943)) (node (lf 1687756) (lf 9150666044325327929434) (lf 1687756) (lf 1687756)) (node (lf 13429734148749316948012) (lf 78074720927756) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 43432789811215) (lf 3408249) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819226791) (lf 6862972508620426952734) (lf 12819226791) (lf 12819226791)) (node (lf 64327672045589) (lf 10805690382) (lf 64327672045589) (lf 64327672045589)) (node (lf 1684415537855774774) (lf 6125057700878335901710) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 118208171548823) (lf 954855485616750627) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825541145) (lf 8855364989270316662824) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 1044923634571608090) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792886373586534460) (lf 945846087204503572) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 9371648630159615164432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516157) (lf 7896161326730020814902) (lf 516157) (lf 516157)) (node (lf 1810593) (lf 1157562556476244038) (lf 1810593) (lf 1810593)) (node (lf 3326229) (lf 9002758790178584969242) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110510650499205) (lf 3293523) (lf 945864780647383110) (lf 110510650499205)) (node (lf 57727112224777) (lf 6862972507520915324956) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 88519813005320) (lf 14966972615) (lf 14966972615)) (node (lf 62129722695729) (lf 8559982881516640485388) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 783713206245908614) (lf 3506557) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879702697) (lf 7822257243650597011486) (lf 11879702697) (lf 11879702697)) (node (lf 52232641372183) (lf 141297310679060) (lf 52232641372183) (lf 52232641372183)) (node (lf 113643749955258445950812216) (lf 9224119712466432475150) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107210772) (lf 1144009971319816227) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1414197357230645274) (lf 8043618180232095678508) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 8389369941) (lf 90170758889508) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099733975230) (lf 884756) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86441664234464075638292494) (lf 8043618164838932889616) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515697) (lf 8043699252721969889338) (lf 1515697) (lf 1515697)) (node (lf 134155989721252) (lf 141303753916524) (lf 134155989721252) (lf 134155989721252)) (node (lf 3473693) (lf 91270471270436) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1812062219) (lf 3195235) (lf 1812062219) (lf 1812062219)) (node (lf 128104447385737) (lf 7896044218846057807900) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448521) (lf 1098966828892192776) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 9002956940865608237068) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849055752) (lf 819734300642795536) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1098981675520925860) (lf 9150548917749667250206) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8191327264458147414166) (lf 141303619682324) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827377979483) (lf 9002956941965119864846) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738724379) (lf 1117002666804314147) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107741) (lf 9371909855430677545006) (lf 8389107741) (lf 8389107741)) (node (lf 6376087583) (lf 1157559255793827878) (lf 6376087583) (lf 6376087583)) (node (lf 3285391) (lf 1126034055449444372) (lf 3285391) (lf 3285391))) (node (node (lf 270353) (lf 6198817661073102192664) (lf 270353) (lf 270353)) (node (lf 179225630408775) (lf 9371864833728054919240) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621361844068098120) (lf 9126969352) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3309863) (lf 8560235096289913225252) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 11074084997) (lf 3375425) (lf 9076743931454231822374) (lf 11074084997)) (node (lf 1026919682631073957) (lf 7822320290746845429784) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99135754527527676485877768) (lf 8043744303011894837332) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 199019792793707) (lf 108860778528776) (lf 199019792793707) (lf 199019792793707))) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611185293) (lf 9298140883638609985564) (lf 11611185293) (lf 11611185293)) (node (lf 133605092909203) (lf 1157559254048997388) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618382004) (lf 8559964868217642598414) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 30238650343447) (lf 819740897712562204) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974287311014) (lf 7379535391378320605224) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885013) (lf 1157559254720086038) (lf 16711885013) (lf 16711885013)) (node (lf 1144052310303523002) (lf 747682203089190932) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 981886983952629915) (lf 1135043453861691427) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341871) (lf 8043618185729653817398) (lf 8523341871) (lf 8523341871)) (node (lf 761937) (lf 17249026170) (lf 761937) (lf 761937)) (node (lf 3162383) (lf 9076743922658138800150) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926082057) (lf 3260743) (lf 137453047332946) (lf 40134926082057)) (node (lf 1035927981531660455) (lf 8043492070646436053020) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7315628109) (lf 9372063014101892137072) (lf 7315628109) (lf 7315628109)) (node (lf 17114734767) (lf 747674506507747340) (lf 17114734767) (lf 17114734767))) (node (node (lf 43433863536651) (lf 3506553) (lf 43433863536651) (lf 43433863536651)) (node (lf 1433743) (lf 7379508364282998194206) (lf 1433743) (lf 1433743)) (node (lf 120960776315090) (lf 945844441963970574) (lf 120960776315090) (lf 120960776315090)) (node (lf 136905775308983) (lf 8560027918612425900046) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118208171532435) (lf 981879282806915107) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639145) (lf 9150548923247225389096) (lf 12416639145) (lf 12416639145)) (node (lf 14967070931) (lf 1098966830100152346) (lf 14967070931) (lf 14967070931)) (node (lf 1153060609204125884) (lf 1107975676205760532) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8117414157133615939724) (lf 7895918111459421437968) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499769) (lf 9150548930943806783542) (lf 499769) (lf 499769)) (node (lf 2105553) (lf 141301337915474) (lf 2105553) (lf 2105553)) (node (lf 3326231) (lf 127553684439066) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92919001391241) (lf 3539287) (lf 1044943972449714246) (lf 92919001391241)) (node (lf 97318121824421) (lf 7822230220953321111580) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972559) (lf 725164211529007112) (lf 14966972559) (lf 14966972559)) (node (lf 111225898279994892218925104) (lf 91268860657676) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 927837191354310790) (lf 3408255) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879686289) (lf 9150422816960100646942) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415315) (lf 141298250317844) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 9530343438) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 119307280507017) (lf 918834384642424867) (lf 119307280507017) (lf 119307280507017)) (node (lf 16845889723) (lf 9372026947921477763116) (lf 16845889723) (lf 16845889723)) (node (lf 8389369885) (lf 1125990077601628196) (lf 8389369885) (lf 8389369885)) (node (lf 1056889) (lf 1044943972181000212) (lf 1056889) (lf 1056889))) (node (node (lf 87421577519247) (lf 9150485859658302554128) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105521) (lf 8043735281518988918842) (lf 2105521) (lf 2105521)) (node (lf 15638257831) (lf 5534653800828964536328) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 747687705345048612) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42333143932939) (lf 3342691) (lf 42333143932939) (lf 42333143932939)) (node (lf 8560118009301034123400) (lf 9297996768450533867548) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16174948557) (lf 725157614727577612) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768820) (lf 738668406630416398) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 6493974569610265067656) (lf 954842291477176336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1098981675520925860) (lf 9371927861033094037534) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798001593970114710) (lf 1157509776696098838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827243499579) (lf 9076842997451894620174) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10404224882845128286218) (lf 1080976068271767587) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091067) (lf 9372080992216517935150) (lf 16980091067) (lf 16980091067)) (node (lf 6375989279) (lf 13288874054) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 9002704744784033169430) (lf 3350935) (lf 3350935))) (node (node (lf 1319057) (lf 7600770210677578252312) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 8855401035659521736776) (lf 113812943986823) (lf 113812943986823)) (node (lf 128108608430249) (lf 7748308125674411048968) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506473) (lf 108862791794726) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 11208302727) (lf 3506497) (lf 1098969576329019430) (lf 11208302727)) (node (lf 1368103) (lf 7896161310237346398232) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 9372026969911710318676) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478765) (lf 134149546344456) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828892453732493) (lf 3277173) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 846773498580074636) (lf 9372080982320913285148) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1089990970819895442) (lf 725162012908371982) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2023543) (lf 9224047654872394416142) (lf 2023543) (lf 2023543))) (node (node (lf 1252030385236410391) (lf 1134992876326117404) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1107989974220062870) (lf 7600959370658021179432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711884953) (lf 738678859909857306) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084797) (lf 1044919782924828692) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 15944730714125) (lf 6420151563962208682000) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 8855337975369133785142) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 1157552660871446598) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 6125057707475405668378) (lf 3408145) (lf 3408145)))) (node (node (node (lf 84122371432583) (lf 3490121) (lf 137454523727976) (lf 84122371432583)) (node (lf 1384489) (lf 9371657643955939688476) (lf 1384489) (lf 1384489)) (node (lf 14832738445) (lf 10805583892) (lf 14832738445) (lf 14832738445)) (node (lf 15503843503) (lf 82472767504396) (lf 15503843503) (lf 15503843503))) (node (node (lf 9961593105863934074890) (lf 3219847) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3288719377) (lf 7600878300367170224158) (lf 3288719377) (lf 3288719377)) (node (lf 134155184308437) (lf 88520216379406) (lf 134155184308437) (lf 134155184308437)) (node (lf 9372063017957968232630) (lf 9224110705267177717774) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7895918115861830975622) (lf 810743593928343587) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 9298239969427482083368) (lf 12416622745) (lf 12416622745)) (node (lf 16846119123) (lf 1157562553523453978) (lf 16846119123) (lf 16846119123)) (node (lf 14093889002893577470014) (lf 945847186716147732) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 52228882915351) (lf 9297915697060171284496) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564857) (lf 9371927874227233570870) (lf 1564857) (lf 1564857)) (node (lf 23757406242) (lf 1157562557281550418) (lf 23757406242) (lf 23757406242)) (node (lf 3490073) (lf 137449289236506) (lf 3490073) (lf 3490073)))) (node (node (node (lf 6198790635083801870468) (lf 3375457) (lf 1107994367904022598) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 7379517370382741323804) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465169) (lf 891801246032773128) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011328954544) (lf 127552744914956) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 44531361898509) (lf 3539327) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 8043681222930297585694) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1056788) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641107641) (lf 7748524301755060109326) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7969822190145161576584) (lf 1116992771199516707) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094124085) (lf 9150404811357684154414) (lf 4094124085) (lf 4094124085)) (node (lf 14832853149) (lf 11141128230) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 1098993765584617492) (lf 2105593) (lf 2105593))) (node (node (lf 8191075032088930599054) (lf 9150548910053085855760) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 178126521466952) (lf 8855419042361449857082) (lf 178126521466952) (lf 178126521466952)) (node (lf 16577781959) (lf 78074452492296) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 115459727441956) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42334217707533) (lf 3457387) (lf 42334217707533) (lf 42334217707533)) (node (lf 1523884) (lf 9371846795140289593372) (lf 1523884) (lf 1523884)) (node (lf 16174948497) (lf 1157507577001721868) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576213) (lf 945833992576466958) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10403111059) (lf 1134986279256350736) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 7379481348182792060968) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 1157516373765963798) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140443) (lf 9076897040647423164430) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 87421711769747) (lf 963883575726948387) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 7822257255745224917044) (lf 12684992669) (lf 12684992669)) (node (lf 17114587355) (lf 15570575464) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 7305658333195195957270) (lf 3514795) (lf 3514795))) (node (node (lf 29140078370853) (lf 7379472332187444281368) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177416278150) (lf 9372026963314640552008) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108474212521) (lf 7305604282303086018568) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457325) (lf 134151559610406) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 13355835527) (lf 3195205) (lf 13288439878) (lf 13355835527)) (node (lf 1324087979945549858) (lf 6346391615862070296604) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1044953874296258696) (lf 9150666042126304673878) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129722466349) (lf 8560235080896750436360) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 17043571204107) (lf 3252619) (lf 17043571204107) (lf 17043571204107)) (node (lf 11142112670088899641358) (lf 7895963155152276619294) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5704933397) (lf 738678859104550926) (lf 5704933397) (lf 5704933397)) (node (lf 69826975031351) (lf 7748326143371455447054) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421443301523) (lf 927828389891694622) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655833) (lf 9298059825442386935848) (lf 3825655833) (lf 3825655833)) (node (lf 67626206978075) (lf 17248239642) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727329366077) (lf 1125984577425457172) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237069837) (lf 5829873768000938803216) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325175) (lf 9371864823832450269238) (lf 17114325175) (lf 17114325175)) (node (lf 1826977) (lf 1157559257941311558) (lf 1826977) (lf 1826977)) (node (lf 3522833) (lf 9002749782979330211866) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110511187370119) (lf 3162451) (lf 135256305746036) (lf 110511187370119)) (node (lf 57727112241189) (lf 9371702679952213475356) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322848423588720590862) (lf 725156514947497992) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 131956832059566) (lf 6125012663782550487052) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 96217938927759) (lf 3375485) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288670225) (lf 9371765731446508404766) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003847) (lf 1107974028549603342) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 8560036925811680657422) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551422750854) (lf 963865983540641827) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711622809) (lf 9372080988917983051816) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 945846092506480676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816759) (lf 1107976775717404692) (lf 17114816759) (lf 17114816759))) (node (node (lf 34636696838159) (lf 7379517363785671557136) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548473) (lf 9372062982216054931510) (lf 1548473) (lf 1548473)) (node (lf 16242229476) (lf 1126027460996972648) (lf 16242229476) (lf 16242229476)) (node (lf 3277083) (lf 9076743924857162055706) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379454317793767399558) (lf 3490145) (lf 1098993765584830546) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 9371765730346996776988) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965257) (lf 1044923633363648520) (lf 7583965257) (lf 7583965257)) (node (lf 16846348531) (lf 137448349712396) (lf 16846348531) (lf 16846348531))) (node (node (lf 82208726765350394861289480) (lf 756683904920084496) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11363716799950966136868) (lf 8043708244528061857822) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 118211661586583) (lf 127554154201108) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302006923448) (lf 9076689875064563744782) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 32437673631771) (lf 1135009369000722467) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 8855337970971087274030) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 945847192018108454) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 1108013059601661972) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 6862891440528599253016) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 9150666026733141884986) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 9076437670186895654920) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 135250937036836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9887797121271134789642) (lf 3244397) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 59926403915789) (lf 8043708243428550230044) (lf 59926403915789) (lf 59926403915789)) (node (lf 185823237144659) (lf 747686058225090572) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641205941) (lf 1107963581577723918) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 29139004497941) (lf 783709901133471768) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 9297942731852075089960) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 1157533965952270358) (lf 8120901705) (lf 8120901705)) (node (lf 140204578857147) (lf 738672804676943892) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 120407060603027) (lf 1135023662652096547) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341815) (lf 8043735278220454035508) (lf 4228341815) (lf 4228341815)) (node (lf 14967038111) (lf 2105452) (lf 14967038111) (lf 14967038111)) (node (lf 3211529) (lf 115458787917846) (lf 3211529) (lf 3211529))) (node (node (lf 1315079681447600162) (lf 7822230218754297856024) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 5436416071) (lf 9371927886321861476428) (lf 5436416071) (lf 5436416071)) (node (lf 136904835670185) (lf 90169080578056) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457327) (lf 8560181054193896308774) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p33559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc3cc917b18c2459c63489c50b820b0c34a868b22e216f414b82010c0545ee3a98757177e2ea427d8755178219a43a486cb11521dcc3cc87591776192430d8b9f0c3a2d142d785a522ee10e48b8c069010e27140f391708c931d4c3ab8bbf0eb22eec3aa8bc10e9231948bb864911161dcc454917d22f62ea433484fb0d9545ee3a98757177e31948be8db90826366c1fe849b22f613dc8c0c3e907b645fe8408828a2fb0ca41958b0d00aa28128bdcc650ea61d645dd91770c92222c3b988a90eae2efc3a485ab0b4a1b2c8bcc667096d19263a9875917761d24324517785820b0c5868053138945d62d583d1079605628b7c15b0ea61d5c5df875917761d545e087490b5e16ac2d283d1078a12dc0d6866714be1b2c8b781971152187430d8773168a2e7c3cc8439010e27148b9c2c322e3118c073516f86ce153c365872722db229c8b5c8c3118145a60ac8a04a2cf16bc1e883cf010e03d20fccd450fbe07e28b1c7dd104b215441250c3a2c62dd23efc7df21860f728b2c66b1b09458e10082eea2c31de43dc515f84020b92674cce90d8233828aed0e5114d456e1ec881d8b6e20748acc8b510c9455e2d583d10796055400a8158a2ab16941e883c50361454e1e283bd169a0d4a29dc6630a75454611f8b38a29f174431d514d8eb21d543a9863b0b7a1c1a8a5c5d307f545262d785ab001a108a6a6c7e10efb22d43be4221a12e088229dc7550ea61c1429d8b4c8fd31fa46a683e8a28f137c1fd514580460fea8a1c2dd03fd45062dc863aa27f1d4c2c085b2a22f15142b09116a27b0b34100826aa2771d3c27b85610b29445e88b81a8a2731d4c31e4b938d3a1a6452f8b9302ce2eda89bc3bd0b3a076a89ac17d001544ce0f581aca263165439c910f10ad44be1b981eb02fe06b2894c1eb0aae44a2896c1eb06da0e4c1e949e98152029c4f4512b8cb616fa894c5750b65449e28684b08caf1d642398656a24b089413551238cbe0c42667c7590cad27ee6678ccd07a527be4f780a513f5448640883b2a22344441d9511f8cb21ad235dc3ef00151ade35b85bd0d75447632f86b2a2371de443151198ee622a288bc5950f86230c42c511583d6157c04781ae90bf1ddc42f8594a227174431e5111901e443e46688ca8f5722dc3d5510d9186200a885c26f004a10823dec89f0f7944262d08422a20f11e407e4c7d8bfe1b8263dcc7d18f60f4a6a8cd4f1aa20f4a882c1ed21ee16ac1e9510383520b843e2880591562012880c65f0b7d43fe100837105cd334e2e785be83ab07a40ea4cd199a2334c1e950fd8aba1cba87dc1e903da279a3a0c7410c7942b685687aaa1f317542df50f783da055a87ac1e9072e0752416c0b921da20b2879c5d30b7d43c61b390e6a1df17442df50ed913e1e4a875c73f0ba21af2874c74b0e79439e3a6854f076606a440890e591861f0a871c7510c9a0ecc446888f102943863a687510c49437e46188889087210c45cc89f117143761478090a1b717142df484b919a212a41ec8cd107921ee45a887aa1b3425c10e50d790ce16da86ac5d10d71434e3f287ad910e1eb2868c5af0b4a005400590cf801a10e2589c5af07a20f3c04380f0961f1d643ab8b15161e177c58950cd8cc2425285ad0b507cd432e42a88308edf1fa4241876f1091432600980c8a18f422c3f050c58ec61ef260fc7590eae307a861c76f104d43063b787e8a17f1fa41f58d4d8ede20ca5a6c2170eb21d5c3aa8753169a197c2e88705212a18ec359851b087612e42248d4c8ec31d8441583ea9a9b35d48588d708f2322dc3c84c6b846e090c11f8c6b1a9a003c108507183e641c285ec1f30eb21d5c300860307fa08dc1f390bb843a42d641888550fcd1d963b2800297731d643ab85e30bca2ee25a6c7550ea636245a6865b0e0a42ec21d851b0a6e112485a8d74a1771d543a98b4d0cb61c1428d87571b1207cc3ac85ab0b3a18ec32085d30b920a646b88d790a6e35d427284bf090621043b087e3105608741f48c1f8bc6179460f4b4d8eaa1d4c5a68d750cc642de29b8704a157100c1f34c2381f2002a5a6cd851b122d34855851b216d2d3623c8d890eb21d5c3aa87530b56167431d86410b7a174c2e487071ae213946bc8273097e1b0460f8b4d184642e630e8d7ea16f10ec22490b59ae242ce25f90b187d6120c857c82b215b22dc42050ab83e61d643aa87530e0a16f431d863d055e32ac68f8067087636242248d71097e41ca854c065214f0f743aec81d0eba1d6e3ad8002a14b1dbc3ef50a3a10220fa83bc06520ed42861e583c505d141e6001907903fd1e8645a87a082e701940cb8172a13f0054005484790aa211a84dd09b0b6d42762db8481213721ac84cc8871089425e2db87e3116e219a84ac7570ea60f2c1de86b30d6a138418650938206339a848c5ab0b4a12da847c1970215423643585b6a11722d43ea508985ca1a323c2c8b50f091d8e44f8762a10f00ec079508581d2004c0654b6d8d3e2db2605c69d1815420e3b18002a10322d440e507f8eae1d4c26e86b2a0df41bc3f1476b8b6e21b43b4c76b0ed2000a83ec01b001541ee00190798faa22d43ad5077832e01fa83ac013001541ce1f59071905641be3b0875f8ebe000a836c86720d722dc415486990d216da834c8b70fc5419e3ac8753055618f2832c1f30441) (ReplayFast.packedGroup 6 0x18742e18db88b0f0a3c30843e387c60b7e83685b6850f184403481f50ea61d5c6018755180a1d6460087490b0e2f9c27f845f0bbe0a1c5a5820116fa19ac1b083250d96229c3b8880305bd1fce3ab87550b561694346868f0cba12ba143c2bd0c3a0d94143864f21be1fd22c3c7530b0e014c5d989d48b0f1d4c3ab8c030eaa30141e583c50b0e199c33582e916f9161e308801100d207d43ab875318061d5460285ab07a20f2c5d989d50b0e29f404c854f06ce08045be83250fe603fc5db47f383c6440a2c3c5af079e0f44079809d0c2201a40fa87530eaa30143ac8c010e9216ac2d283cb078a020c5a582bd0c3a0d9461c8c65050e1fcc3fb877b0eea1f34462815919ca06b43938a130286056c2c38d0b038e073c56e4bb381a218440088bb28c2307d43ab875318061d546028759180216bc2d585a507a20f3c1e583c50c2217742ef85e117ce2c8c89789d522ce079c861820116fa0d840d88a7d221a108413785db20cd4436192802700aa284c28180ff02960b8488687b0a21716bc2d583cf0796010488550c38ea61d5c6018759180218442ef8be70bc22c8c89789d50eaa30142d283d1078a2d2c30e8c8b00e6430a8b3c7530eae300c3ac8c010c22177c5f385e1164644bc4ea8755180a16941e883c50cd62df410082071696026c861512f8b5e0f441e7805301e9430e0d88a7c97fb0d445a646119af21d4c2e187570eb216941e883c5036229f4308886b8b92180a422c8ad0d9518463a9861116fa35e43aa8c050eb230042d783d1079e08041038267169603d404d89d48ecf170c3ac87570b9e095430146119afe1d5c3a98755180a0b5c6bc85c312ea1d6460083cb077a18445fe868d0b7a196432e860304aa0c3c0e185b705ae1d543ab868f0ea6300c4358767108a126c6c490c31ae92ff63a98755180a1d5c601832506c219ac0fa874905be200c3b888a70d9613ec8488bfca1871a7423f486590ca16da62cc4f70d952efe3e188c30f612eee3ba888c976f05645094ba987960f141774b9f879e0f1400582091737003414b409b832a09ec30e80730136322a5bac7590eae180c02a8600968b1d643ab8dbb1a96099c305c60b0b721822586cc590806318234ac5df1af11a3e34a85bb0d1d294e081810114a52afe008800a817f02fc5b74a5f879e0f2c136826f140b003c83a49c583ea0bba105c7590eae082c100860a87ab16bc2d284388387070c84883d483f3099c10841c38ea61d645dd8757177e070c5cd85df09fe117c3aa8bc10e9216ac2d283d10796199c0fc85c10c0216f434689c5168a0af430e83650c9e222444587710ee6230445487270d96153c2a1854b0656297c5db8b9f140a44bc8ba49c583f217043ab87550eb2070c30085bd0d1a182c1e583c522bd07e633383d509361d4c3ac8bbb0eae2efc0e18b9b0bbe13fc4ad8755178216bc2d28db90c3a186c5a28b9f087201a4043808f138a297c8b78329064a2c345ba820103f10f563aa875317821d5c5df8ba90cd21d645dd81c31736177c2d785a507960f141ea8b9f087201a48b38abf1b8a18745a28087011e271452f917106520c948618b0ca2cf16942d787530eaa2f043ac8bbb03862e6c1ea8b9f087201a43ab8bbf0bbe0f2c1e28db90c3a2d14043808f138a297c8b88329064a2c348af8b74957f1d643ab87550b821a2c2de860083871d4c3ab8bbf0eb22eec3aa8bc10b5e16ac0e1802722ce2e7c30d8abf175219a46e284230b821a2c32e8daf093e33925d9c28f01292afe0e180270b5616bc20d8abf0ea61d645dd87551782459c5cf861b0b4a0f441e58ce502b212bc50281431a1603e426f813a957f1d4c3ac8bbb0eaa2f048b38b9f0c36070c013859d07a20f3c1e583c5077a007c01183f103ba44146858bb3157e0444502517781ee002a8b3d1671afd45a632e85bea2cf070c01387530eb22eec3aa8bc10b5e16ac2d2861d23062d148b389c50872108c034808f0bba297c8b88ba922d245e48b751698386009c3a98757177e16ac1e883cb0a0645a28b7c7550ea62f041b3854f0eb22eec23182c303ce1d5c5df874907a245ba8b8c7550ea62f041b3854f0eb22eec23182c303ce1d5c5df874907a219a427d916f8d96229c45487710ee61f0c3cc885b034e038c2ca815b0376027489b8abe8c930aac11a41c38b5e16ac32485dd08461d4c3ac8bbb0eae2efc32485e1161a1d545e0874922ee01540298a05138a079423181c3173e186c8b7806901ce1e743bb88910c9545be3a9875917761d545e0861b191601d48b741c38ea61d645dd8757177e19242f08b0d00a6271402a8a0522fa45dc2d785a5038610e28b7d15514bd070e3a987591776118c3ab8bbf0a0607943aa8bc100d2039c3cb87990f361dc43b987750f861fd43d9881510ba05240e18a5f011e2d1430e83650505070e08687550ea62f043a4859d07a20ef42a783670b2a069c1d981c302b6076455f46498ea61d5c5df875917761d545e085af0b5616941e883cb0c92187430d8b45173e460c8bd843900d2021c04789c514be079c161854f06ce45c43cb87710f86069c0d4916f095e13dc2818bb3140a12248bad17521a205528c1c7530eae2efc2d583d107960cac8be9168a2f71d4c3ab8bbf175213ec3aa8bc10cd21d645dd86490c362e7c30e8b450e920f3c1e286cb1152)) (q (ReplayFast.packedGroup 6 0x276459c809b00a602145fb8a93080e153c0d381bb0b2908ae3a987590b3a0ef41e880df03ba2bc464c8cff19ee46142d783cf01e64644115824b13b2170c14c80a70b9242f206fc2af0ea61d645b5824b013a1d4c3ab8759185e461450c832b0a060794034802701d205244ec87b3056e1dcc3cc80de849708ac14782748457313467b87590ea60f3c1e5826b19e608f459c40c38ea61d648c28a1901862f243a987570eb230bc2d7859d07a20f3c1e583bd01e6005400b803b00720774590860b15e2466468340c38ea61d648c28a190eae16ac2d283cb078a030c125822b00820fcc13385c90c02170440543f38ea61d644ec824b045601045fb8461002e009c1e783cb04da07d43a98759230a28640f280690eaa30c41478b4f06ca0aec14080e70fea230c3cb422b84961d641e783cb07e644941378225045644e2892c7590eae1d4c1e783cb0b9218042e191250c790fce3a98759230a28644ec824b07e630262d585af08351aee3ac87530c750fce00480050eb21d4c3ab859d07a20f3c1e583bd0046007c01281dd04de09ac57885cd0b860fcc3008c210d76044460480a71931092e3a9875913b200240029185143207940348b3900520afc8cb8bb304961dcc3cc80e701be115c04e8c090d76462a125c2bf00521d4c3ab8759185e0cac28181e50e9216bc2d587b30fd622a40a4810d233610842ee824b0d92085c34b918ea337002400287590ea616741e883bd0d76007c6048c4503ba029c5785197a30a030c0028019232e01828ccc10f061a070a8cbc7530eb2461450c87570b5e16ac2d283cb078a10642e486030b82170c405c2ef096e2e240818c1681871d4c3ac89d9001200143ab8c2f230a2864195850303ca1d242d785ab1016465c22b846118122fdc35d80c3167200a40a58c490f6e005400b8777198e22bc8c791990831030e00287590ea6002435d80412216462c2f780c30c79202e3a987570eb230bc8c28a190656140c0f28749079e0f2c15b82bf05762dac59c8b4f044a202c0a58c490f6e005400c8777198e22bc147918f04da466634b85dd0d91465e3a9875913b21d5c617918514320cac28180690eaa30c42d585a5079e0f2c8ca8027005600a45fb8b39221617748cc826b10162d3c8cb86670cd212dc60b51978eaa1d4c3ac8c3106ca07d43ab8c2f230a2864195850300d21d2436588a70ee21fd4140480b804e0f2c1e787530eb200a459c919904d607d40158bf7221617743ab8c2f0656140c3aa8c310e92465c89e8b890cd6202c17051998eb21d4c2ce83d1077a00740108225192a07745b580a515e1465e3aa87530eb230c42d283d107960f141b3836106ba2a4c5c48be1035a44f40bc801d044a2bc464a80a516d546560f2814b01ce464e3d988ab0f3146462d785ab079e0f2c13784211765463e3ac87530b5616741e583bd09da0c548c6cc210226070a1f9c7590ea616bc1e883cf07e600641f88c0901e62fdc4ec802b014e31128c5c7530eb216bc1e783d101e627642d5846108362fda8c2d15722f646148c4c7590ea61d5c61781230242461e61081c30d6e1a746c45185a2fa002a8c1c8cd100d45f62d583d1079600340ac517b87a20f2c2d58154a2f316bc2d287c321be45d60348438a2e30cac363814b22df22bc8b3c8610f6d44362028c68a2070e241d950df86ce06a26dcc3250d952c863ac87531642177c6dc4b218eb21d4c5908bf6a187422442b50938f6622ac42d47758eea1e6a844c8cd0f9936be0a58bbf0351227645b889c976f16ac2ce84e9176e36226cdc7570ea6175c35a4c038eae1d4c1e583bd061a0c3c32c85d709c61aca5dbc7590eae1d4c6014b0d961a10345db4be79b3636bc25f8dc696971d643aa875316962f9c6184db98bca2ce2685c5c5042531962d785ab08461d5c3aa87531766319430d8c3317f6286c5becb3f0bbe2df2632c5af0b56108c3ab87531b7231942068bf9164317845904c398eaa1d4c3ab8c330eb230c42d785ab08462fec2ef802b18c1300e600861b185e1a746104c018eae1d543a98c330d3a30925ffc7550ea616741de83d103ba2bd43ab8c330e9216bc2d584191966365c6838bfb038210042ca86cb2232216a5f3c61f16a12f2605d80bd0c812d2e3ac875316952ede2028d9697671d643ab860b0ea630bc50c8b3917ee17945bec02f18c12d2e30d8621169d2c8e3ac87570b5e16ac1e783cb04d6106c2e7860095bb0b0c3fbc4630c990a1e2de90888137026c3fb85c1050e0f141e58a7d85ca1fca509c35304f12756335909290171b2c40188c3114d1fde3a98755180a0a1c3ab8c0307960f14173916516f91de61e583c505c91a561ee916303f918463ac87570b9e097c30145878ea61d646008755180a0f141e78287052e42e45a543478ef21e7a04dc7570ea6300c3ac8c0101362c8c2f08d7881370a1c3ab875318061d64600809b079e0f2c138826d002e0d1c34a8be6868f0f141e78287052e00343a9800b00d2009c3aa8c050eb230042d283d100a6275404981e70586118c07387950ef6202c0d6815b226a05fc5e48bff06ba1bac1a3409b850e1d4c3ab8c030eaa30143ac8c01079e0f2c5a5861d1b72177c2f08be7164609c4029804d13aa026c53e809522a90a1e3a9875718061d546028759180218440088287164617842c38b4b0422) (ReplayFast.packedGroup 6 0x1d54618866b0e92229c36386cb0f62037c50c85ab07a20f2c0ac815502f204b4120c1230242308434e81c282f3012c0248b20825b455c00540df864a078c28180ff028d030e3aa87530eb230c43ab8c2f00d2461450c81e50a060cac06f8b8904820fcc12081790ea61d640968af10186461450c81e50b4a0f441e281ad02b644d4243800b17c222fc0bf83830ef630a43e685670391121e3aa87530eb230c43ab8c2f01be2e24335836102f2030c3a4913500162f840bf8c290a861bac39142418eaa1d4c3ac8c310eae30bc06f8b890cd605e40968af10186461450c832b0a0601a43a483cb077a043408781c306221a5c36388a70ee21f0c3848a93090e002c07d82408e1307942a780ff21bd121e2d283d1078a06b217ecce919cd0ad644787ec81bf037c0bc83cb078a428417285c5051e0842098c1e51b5d037e06f83cb078a0b94174876704a60804333813084971d5c3a9911e82631d543a9875918622d3c1b28179025a2bc406f80c30eae30bc8c28a190656140c0f287490b5e16ac1e583bd08462fdc58685db07ee0fe4125822316d60e3415a83b310261dcc45486c70d2e0c44098800a84971d543a9875918620d940968af101be030c3ab8c2f230a2864195850303ca1d240e18235021e0e2412589d9057600ac1d9814910260a1645587b2849716bc1e883cf018203ca0bcc7530eb2461450c83cf07960f14008800d049605e413885c114f9092e3aa87530eb230c43ab8c2f0b5616941e583c5050905e600691850eb21d5c2d785ab1766452420d85cd0b82180a096c0c3230a1d643a9875518621d5c61783cf07960f141de817904960c44096800b002200341728b890cd636143f985c1229209c45d9424b81be030c3a98759230a28643aa8c310eae30bc2d785ab07960f142ec824b0016004400682e5171219ac120866120fe106c5fb8bb3161a2c8c2e0910d1b3d09063ab87550b56169412084af0d1d092e3a98759077a16741e8817901be0c2c0ec815b0d2e1d5c617918514320cac28181e500d21d54618874902ee03ec54982410a9e0d9c33381a722ba1b1a0bcc0df0ea61d648c28a190eae05e42ec86b50cb21984120c7550ea61d646188757185e16ac2d283cb078a0ba4258824a82f3070c06f80c30ea61d5c3ac8c2f230a2864195850303ca01a43aa8c310b4a0f441e583c50482002c008800d1b120b9434e8b89184219ac17e810d02f206b41f9ca930a9e03fc86f8bbf028d05e60bc8cd882f7204c1d941798eb21d4c3ab8c2f018609040058d890d3a30841e283cb00220b945c4918514321d5461885ab0b4a03fc0818a93182e0224045817902f612bc243809b17c230a43848b4b0dd640f217ec5ab0b3a0f441e783cb077a077427685db046608d413880c507ee17dc3f98d0f18d2050c67342418ea61d5c3ac8c2f0b5616741e883bd04821a74610812f09d203ec0ec42418ea61d648c28a190b56167412080f701f6344c2748796848316741e883bd048207620bbc5a507a20f140bb81ac8483043406f82170ea61d5c3ac8c2f230a286419585030eaa30c43a485a507a20f141de8241035a199c54986c70a9e0d9c45288a70ef61dc440388c105fa1c8c1bf86e304930d4c5f040df81861d643a98757185e0fcc06f800b04922bc4096812f230d09263aa87530eb230c41e280df07e6030c00580f70b4a0f440d68a9306ce461450c82410cce04343ab8c2f0656140c0f28749079e0f2c1de87770ee21ec440888a702921b2c36380270bba1a5c137830f1672070c12491028eef1d543a9875918620f1406f83f30186002c07b85a507a206b454983670a9e461450c82410cce03e40f280690e9216743e188c1034e1c8c0b086e30a7e30a2120c7550ea61d646188757185e16ac2d283d107960f1407c80f705d212c40d68b89182e294c3358ce681bf0fcc06187530eb2461450c83cb078a037c00582410eee0ba43ac87570eaa1d4c2d5859d07960ef42e2880b061a1a2c0e18113184212242738d9b09d11dde3ac87570eaa1d4c5c487770b8a202c34647778eaa1d4c3ac8c310eae459461742418ea61d643aa8c310eae30bc3bc8b890cd636148c280df0ea61d6450c824101860fcc00587790eee1d5c61787550b5616941e883cf07960f141de868f10161a342dc85c104da12bc02b848b01f6122484a80e90e0a06b41a98c21061a32745c98cc08eef1d543a9875918621d5c6178b890cd628642d785ab079e0f2c1358b3917661ddc405868d0b82108a405c7590ea616ac2ce83cb077a196432e831509d246323cbc11318411dde6b38d4b047a31a21f9c7530eb2461450c875518621d5c61785af0b5616941e783cb078a0044006826b1766452420d85cd0c061704142c4b705de092e60b89d51711090606f87530eb2461450c859d07a20f2c1de809d03ba466457840df81be08ae3ac87530ba6112431d40df8ea61d5c3ac8c2f230a2864195850303ca1d54618874907960f14115802702921edc3bb88af01be177436586670cd60ba45c440df8ea61d5c3ac8c2f230a2864195850303ca08ac01381490f661dcc42d87b10ee21fd43e1859d077a0f4406f81dd15e2326467f8cf7079e0f2c683824104da454467942418ea61d5c3ac8c2f230a286428181e500d21d54618874903ea0a3c5a7836505020a1415d82411696))) (q (q (ReplayFast.packedGroup 6 0x71c569816117b913de30d8dca890f43cc1f9c3cf078a171414b4129849210940944281991234a40cb8ce0849311242134241889610aa105cd2d1916065c67241c782ce057c57741a58cb2366a096c3cf078a0a5a094c7590ea6036e2e9863a81ab01d403b8a4281871d643a985a507a20f1406180d503622a4a06bcb4b1915035606a810d0eaa1d4c3ac8c3106ce153c3ab8c2f0b560f441e580db02b604b401380d7182e04a40bcc4fb03c60cac080814b177e0692096c7590ea604b406b8c16825b1d4c3ab8759185e0f3c1de83c507960354086910514320cac28185af07a2030c07a89d90eaa30c40f187490b5619a4080812d0ee21ec4453814b0d9600ac2ee842317ed035e3a9875901b6035c61485390b56169425740d78a36035c214412786420e1c1d940db81aa04343ac87550ea616741e883cb077a076457880db185205840bc8a19021e070c0938d3722461c12093c7550ea61d6461883c5077a1b8c375824881b7035408687530eb216ac1e883cb02521d4c3ac80db024e305c0808cca82f30354086917a8253055450c41278ea61d641de859d01aa04341e881d915e21d546188757185e1d242d585a50a060cac0888c21090a13a429f86970dc6049c33384ac824f0d9c2a7872322da1b1a06dc7530eb20ef42ce80d5021a0f440ec8af1036a078c3aa8c310eae30bc3a485ab0796049c60b866909f6055406d8a19004e043c080917103861a5c18841278ea61d641de859d021a0f440ec8af10b5616941e58155143204446108125890a12ba06dc7530eae1d6461783d10796035408685ab02aa286419585af079e030c07a89d90eaa30c41b381e30e9204b4093877118e6312440880db0765035606a80d781860f5206ac0d501861d643a983cf078a026c14b8b4f169601e464540d5818616bc2d28439024a035c00780d50ee216ac2d2809b0252071c0bc84af01f203ec663819719dd071e06a877101ae04a400780c30b56169463b8015038b308c25741798eb21d4c03a89d90076002a094c09b001e23043aa87530eb230c41b3854f0eae30bc3a48c170cd21c9c09487c30a9e078c21890de82531d643a981010389049606b800f0ea61d64092817902522e2407f81c59432455c00583d1079616ac8c4815482f3035c00780c30eb21d4c3ab8c2f1642182c6838c89002a065c8bb8d288253035c00781f501aa1dc446087f50eaa1d4c3ac8c3106ce153c3a485ab07a20f2c1e283bd04022d3c09480132142199c39186e3001609d413b835301ee06240aa842b01820162094c7550ea61d646188367018616bc1e883cf01e2276403982bb050104960fa80d50ee2200c3aa87530eb230c41b38757185e04945c481290cce4282094c7530eb21d5461880d50ee21d5c6178367100607d40928b890252082c1008b2119c104a63aa87530eb230c41b380d50ee223042a787490e4e078c0618b4b22f2161a092c66b064a0b8206bc7590ea603543b8812d182e16bc3e185ab024a04a406b842282531d4c3ac83d1079616ac0ac8a1901fe2e242d783cf018603d44ec8bf7176604a41008073169d04963a987590b5e0f3c1e880c301ea27643aa8c310a9e078c2d28124825b1d4c3ac85af079e0f4406180f513b21f0c3aa8c310a9e078c2d28127024b049486f41278eb21d4c2d583d10796040409341298ea61d642d783cf07a2030c07a89d90b560f2c620802b024f056450c40d78ece1d4c3ac85af079e0f4406180f513b216ac2d2841b01ae049603a80d98872161a06bc5ab0b4a0f441e58c770046056425784b701f2137c601813a81ab1d4c3ac81e301861d5c61787490b5e16ac2d283d1079e1ec445380d51432140c1958149028e009c08080f5182e27640158bf7084612dc33385dd0d9503562d583d10796055445380c30ea61d5c3ac8c2f0e9216bc1e883cf01b2308427b80d513b203d4092804f00a22ce4305832919123384364819701ad03563a987570eb230bc06c8c2101aa0ca40938b3881ab1d4c3ac80d51712036461087530eb21d244538757185e13dc2d583d107960f140ac8129001e05e417786670d9504a68ab83cb0ea61d5c3ac8c2f09ee1d241e2800b04820ba433386c6824f0f441e585ab02b2455c3a987570eb230bc27b88590eaa30c42a781e30e9201540248bf708c216542b58af1023e002a06cc7530eb220443aa8c3106ce078c3ab8c2f0e92049c091812b02522bc40e1832107120ecc3a987590f9e078c0618757185e16bc2d583d1079e0f2c0ac80d9025a276402780f1024a182c04e8ce11912065c0e2412d8eb21d4c15f8b3901bf012400540d98eb21d4c028805513b20afc59c40d590221f3c3d887550ea61d64618836703c6030c3ab8c2f0e9216bc1e883cf064a037c50c812d0b1213dc27f8c2117ee45ec093812b15e2070c1c483b3039a027407889d901b21d643a985ab07960eac15f80d51672073402a8af1024e43da06cc7530eb21d5c617812d09fe2fdc27b8c210b121ec406f8a19064a20443e7875518620d9c0f180c30e9231dc093812b15e2070c1c483b3039a0afc06c8b3900aa3102092c04f00a22c8206bc8590f9e1d543a987591862153c0f180c30eae30bc3a485af07a20f3c34e81c3024a2bc42b58595038e027406b80f113b109063a987570eb20904617412d8ea61d5c3ac8c2f064a) (ReplayFast.packedGroup 6 0xf14003800d0fe606c454b81e3008e2fec305845f09fe01240228a1b13b60cac16186cb115222ac3cc80e700e62e7c5a840478eaa1d4c1e285a507a200340d88a9703c6003c013804d0bba199c3ab8c3301861d241e7804b008e286c4ed832b0a060b0c23186cb115222ac3cc80bf81ce01cc14b8b50810301342ee809b0cce1d543a9875718661d241e885af0b560f2c1e281591436020405f810d034a1fcc20d80d501b2004417240d98ea61d5450d83d10b5616941e29177035a2a5c08081c5183102fe026809b01be03642e680bf01361fcc02685ab0b3a0f2c1e283bd05ca0954186824b22d213a205fc04d01be17343a9875507a20f2c2d5815914361d5c05f40df9812020205fc0bf0cb21aca05fc7550ea60f2c1de87b081031d543a987571866199c1e883cb0b56056450d832b009a17743a485030d9622bc43087b7115222ac409809b0eb216741e783bd17f6182c30085bd0b9617342e7868d04d644f41038b51061e35fc5e08b4b180a0204276812881031d543a98bc101860af43ab8c331436140c19581e50e920f442d785ab0b3a0f3c08681490056276c07a80f3010a002c54b80f906c6139409380bf027901363aa87530eae30cc06183d10b5616941e583c5009a06b40d880df0346056450d820b17f6177c6708c610056050c4ed8d07010245da105c5ab034616bc21141a381be0f142d283d1009a06c40d6809b0eaa1d4c3ab85ab001a002c07d817701ee2bd41058659095e1a2a06fc3d10eaa1d4c3ab8c33018616741e583bd22ae286c0d18017002a004c0ee8af501be2fec2ef8d07021e0c345e040df83460064104404d81be1d543a98757186601348ab8a1b00122a5c06183d10b3a0ef400c80150026077457a820917f6177c6708d071966040408881b30ee230646128d29090a0632104c5af0b56106206fc7530eaa037c02641a38ea61d5406fd15714361d543a983d10b5e16ac1e7842318722fec4ed8b0d003e03ca026c7530eaa08245c587571866030c1e885af0b560f3c1e5804d02b2108c50d8bfb0bbe33843b88c61005e050c59f8d0704e203e4103800a809b1d4c3aa820917161d5c61980c30b5e16ac06f85df0bc22fec59f8419009a014c06a83cb078a457c04840df8eaa1d4c3ab8c3301be140c1958027152e078c333874907a216741de8ce10ee21b2c08088af183221843db8149021a068c006800b01f6122c0ec8d291856058457a41a389be1d543a987571866037c281832b004e2a5c0f186670e921b2c45788610f6e0524086877119c208245c585af0b560f2c1e280d50502322420c8d9701f6068c5fd83ff17fe297c12982e489bf1d543a987571866199c06f832b0a061d2436588ad111e1fb401382091716030c1e583c5167e0b0412681f505c9037e01387550ea62a5c0f186670eae30cc061874907a216bc2d583cb1436055406f841900a2015406a89db167e01a416184630bc20ca407387710f3a137c4308c25115e316206fc3d1079616ac3a98755143605541048b8b0cce1d5c61980c30e922fec22f85df09fe1dc407c80df167e0b0419486cb115222ac445864f173e2d2c8688c0481bf1d4c3aa80df14351dc63aa87530b561694257877118310fce194832b167e015450d420981360b5c3f9409b8eaa1d4c3ab83d10b560f2c1de85b90b7617142e0877301361ddc104868917160fcc5a8877b152e1e5c00580f9091205543598a1b0f630c443b347978eaa1d4c3ab8c33018616bc2d59157143603fc67085df0bc22fec59f804108451dee1e885a5078a023c0d687798a7210a21f9c7530eaa08243448b8b0b8a170404d87770ee61d5c61983d10b5e16ac2d283cf07960f143bd8779035a03ec0058019002e106413683f28ef71d543a98757186616bc2d583cf079609c421183f3967e2c841f94779813617142e0877704f602443aa8753152e08243448b8b0eae30cc061877917f6177c6a28ce103ee03fc59f804f14351de62e285c10eaa1d4c3ab8c330186014c1048b3f0d1217845c583f383ee35121eac27b0131026e3aa875307a216941e283f307aa06c45a88c05013601e454b47778eaa1d4c3ab8c3301860f3c1e5914922fa00345fd8a1b04e22df2104c3c5079617143aa875704111dce2e287550eae16ac2d283cb078a12bc104477199c2127c6d5476782522f02393c6590b82121e2e585be84171d543a98757186616ac2ce83cb077a13a41888c2503861a7408a8d1281af137c09b409b81ae026a104c2e50d1d035606a83d501362d2c6bf41298eaa1d4c6008129184906960f2832b0a06051c8b786ca825b21843e440d98eb21d5c39340d587e603542d785a5025a082c60181c3034a35fc104800b090e0362393c5cd0c05082610487f2890f03dc07d8bb68417035409683f30bb61d9c1ea809b090e002c07b80fb04161c8632c85be890f16ac1e883cb001e080c0ac8c648417030c3aa87530b5616741e883cb077a13a46bf81550622186c0e18c01184a286c094c1131a2503561e283bd02520d4c1ea865b0dc6199c24380c30136116c2d283c507a206bc3ab87550ea61d245a5820b19162a5454b8a4301aa152c39082bd134e23043b888890c9e17842ef8a3f225e29da094c5a5078a0f440d7875302521c9c68f81c7838e2a44538816b146d1c9e1e88241226d161e224842a838f)) (q (ReplayFast.packedGroup 6 0x1143aa875307a216ac2d283cb078a05640d68a1b001603ec89382e91832040c5c5403f8eaa1d4c3ab8c33018616bc2d5803f0bba177c20c8bfa807f1d543a98757186600fc1f9803f01aa04a40d187530eaa01444ed81e7004e020c430879d01ce0694449881b0fe2223444788ad0eae30cc3a480df167e01541338a1b0a0602f436541a581861d2432640df80d21d543a985af0b4a0f3c1e2824d03ea10e414b8c0500ee2d42041c03f03460354061874911221932028c03f01aa009c02287550ea61d5c61983d10b5e0f3c078805300a201a459f8a1b0652079428180df034a30640e08b5101062a5c080813102960d7c3db8b8b10c22ea43f781f5049907063a98755180a0114061861f1b8a011c67241a5808a424206fc7550ea61d5c619850300d201142d585a5010e02145a88a9706c6037c098c1010a9204c20d1c027008a1d543a987571866030c1e885af0b5616941e785910b1e118c22d89db180a03c40298051010e02140348b3f14362d4454b832906c604c4097c10101bd04a6104803e824f338417782dd1715035606187550ea60b041618b3f00a6276a01fc045007e36ec6708047808a1d543a985ab0b4a12a406f403f8ea61d5401f8a1b0eae30cc5fd84ff0186117c02287590e920f2c1e2860b04ce013c17789db17160b0c192864d111a223c05e8844807f00fc08687550ea61d5c6198bfb09fe009c3ac874903ca0cac0a487b710c222bc36580470c16099c05ec0450eaa1d4c3ab8c330b5616941e583c505de12dc5c5866d1831011e3aa87530eae30cc3a4832b17f613fc013803f021a07940a487b710c222bc36486970186117c3dc881b1072103c43183d10b5616741de80470b2a02f42628af5184a04bc0ed84e50a72434421440bd99661d543a985ab0b3a15ac2b381bb184a30ac694853909c9011e3aa875317f6009c3ab8c3309fe04340f2832b02921d243db8861115e1b2c02285ab0b4a128c06f403f8eaa1d4c5fd8027008a0f442ce83bd03ba2bd48bd8a1b008e36ec659803f1a0d011e3a9875522f6286c5fd80270eb21d5c3058267017a1d543a980450b5616941e583c505de2e2c0238ce70206037a05ec7530eaa45ec50d859d077a0f440ee8af517f6009c0228b4519e600fc65040478eaa1d4c2ce83bd07a2077457a82dd198e325401fc1c1024d00de02287550ea61d5c61980c30e920f442d5859d077a00fc5fd845f0bbe13fc0238027003200540ee8af5017a36ec6598d971a0e07040938a1b006e00f44ed8b3f05860ca4326888d111e22b406a86c8824f07843aa87530eae30cc27f80c30bbe117c02287490b5616942ce832b0222309427686970d9222a445788ab10c2216c3db85950296129c06fc4b7183102f63aa87530b3a0ef41e88047002a077457a81e10032009c0618757186600fc5fd85df08be1d643a480bd0c16276c01e82c3143619343aa87530eae30cc19584ff0186177c22f87490b5616744468891111e218445687b5106e1b240a4840f01ab1a5c26480d4808f030c3aa87530eae30cc01f8bfb0bbe0f442d785ab079e0f2c07989db01be008c0ab8a1b0056011c63040df81be00fc02340df8ea61d5401f8b0d17f5011e3ac8757224a182a01fc12707de302409383ef01861d4c3aa804713b6118c16181e70eae30cc3a483d10b5616741de8027002a010401f81dd167e286c57a85e10652140c326888d111e22b43da86c902921a5c06f41278ea61d543ac85af0b5630340938129004610842e4863a82531d543a98c0d024e011c4ed83d10b5616741e583bd02ae077450d8af5014e31140148b3f221617bc35d4127818611543a98755008e276c16181e70eae30cc3a483d10b3a0ef401380150082077459f8af50bc2029c32680e5017f2244026c8610f39011e1e885af079e421a022c7550ea61d5c61980c30e92199c02685dd008a455c50d832b0a061b2c45488ab1116011c05e8add13b502f63ac875707a216bc1e780f3007600e43054047808e01a43aa87530eae30cc333804522ae286c195804d0bba1d2428186cb115222ac445879903ca030c04e808113b602ec05e8b6f181a0ae422a864c81030b0c23180e2808f030c3a98755008a011c4ed82c30e921d5c61986670101026e0ee81c115e902068ab8a1b065601342ee85030d9622a4455888b0fed011e1e885af079e03d400980f0808b01342ee809b0cce1d543a9875718661d643a483d10b5616942ce83cb078a0ef404080270c2201140238413024e06c454b81e30252286c19585030d9622a445788ab10c21e643db8149021a02fc89786030b9613b418a8766817f078c01380c30eaa1d4c1e783c513b6015c161846304ce02fa094c7550b4a0f440268081008a026c3ab85ab079604a2093c04d0102011404d87550ea61d5c1e885ab0b4a0f2c0938a1b025305545ba85bd038a1a2a093c0690102009c02685dd0cce1d543a987571866030c3a481e50656140c36588a911561e64093917313b5049e3aa87530eae30cc281832b0102009c0f28667009a17743a486cb115e21843db8149021a011c209809b0eb20f442d5859d077a03a402981dd0c062bd42e580df822203562768c24808f0f141e5804d01021d643ab860b04ce026c3aa82870c0101160408027009a177404d86670eaa1d4c3ab8c3301861d643a483d10b4a) (ReplayFast.packedGroup 6 0xa3c13687631af11dee0e584ff15fa177c57b477783e61d643ab8b6316ca0fac2f090ba844308843b9cb330bbe2c7235dcd5d097e358220fc757083e1aea3b8d0b31ac100de38980368ecf27040528ab88ec7178458347258dd22cea23dc4bf1b6d107e3ab847b183e107a376cad916c202944e740438baa010a35dc47b17e2178458d469583fe16dc8ac87d48d0707c434a40438ba6010c3a985bd0eaa1c1c33bc351169a356227dc75709f613fc0e5464fa17e419220ed0b520c90ca63aa8753083a0ca45ea86e717a519360cb8a588c2341a440f46018dda16da20ec7550ea610745e840438ba2010a2c8c60d2135137e21d842a84431d643ab8bf3184e179459841cb8eb21d5c26f418383e60882021c3bd07960c3c65587590b5616741e285c9055e09e41a9815b008603dc0c4818301f613b425381c303960ae615c86111b450ae6300859083972d545d68ab917560e3c15c81e10ace072c14e87d310c22002021c3bd07960c3c52f82090086129c2528d788c23364c2618cfe8c0312fc2648d0288f71d6423d44a7894e35622f7c0c31af10fbe06187590eae0fbc3748b0f17be17945e243ef8eb21d5c3aa83ee8b2336cc2608d1288f72cb460f8bee81871d5c3a980c3164211ec2f18bf88b1f1bd4421848289ff17842f18b6089f71d543a98b0115fe1b9c57c44df96d22bec2f28b5e896316f40e7c5390931010e0e7801b0086026a252c7590eae12945dc8b970bc22e62253cd8905ee33ea252c7590eae2c2458585df1609056684b821e8087002c1e885ab079604d4021815889472c9c59485df162d11ee3ab875316422cf20abc7570ea6055c23d869b0d322d5223dc7530eae055c0e1869d16cd116e00d81cf019d107e2ef8b2e883b306c3748c1c87e721bc2db43ef985a2cdc2f28bf486531bbc3758036850f07cc86c424b814e02a455540b98b6e41b41f34061836602e400187630f25017e030800500bd082e0f18101064e052a0e2c6770d0616fa0e0c2cf01e1055e5ab8b6d16c900f601e8156836311dc16a80f2834b10742d4841e83470dec396417788da154c2d9412f8ea21932095c47501e104a63aa83390cfa1b72093c1eb0361037e1b3872481b3197c24340d582560cc402240bd8a0e15ec23385b28137006c063408b8b2a430c0e6408983ce01d42a681a881070b747a04055800643140b740478656140c2ca9093028d01162858154806f1d4c3aa8055010600dc04e87550ea6030c1e885a5078a0114013801301d2002c4ed804703ce0b0c23180e5152e1e540d6913502ee05fc466815b17ca2bd461587cd0706159c0e54045808a0f2c1e287530eaa16ac2d284b718321d5c61980d50ea61d541e883cb0b56056450d80450b4a12dc60c8083006e0f146348ce70202050c54b8d0f035a006c8bb4083801a00440414055a2aa2a5c023c0450eaa1d4c2d585a507960f1425b8c19008e041404540478eaa1d4c02285ab0b4a12dc60c875718660f2c1e280d519cd00fe1548278806f00dc01f804700aa104c041c0450eaa1d4c1e885ab0b4a0f2c1e282ef02b202f425b8b8b1436020c6734055808e00dc02287550ea61d5c61980c30b5616941e783cb078a0bbc0448b8b0bc22cfc138805519b212dc50d808382063062023c047010502260228dbb1a8a1d543a983cb078a049a041c0c30eaa1d4c5fd845f0eae30cc27f803f07be177c207883710c222bc01b80450e920f2c1e282ef017a36e45c540478eaa1d4c5fd83d10b5e0f3c01380f3008e276a028c329049900de0fa803f008a1d543a987571866030c1e885af079e00dc4ed80f300a22fec2ef80891689014602287550ea61d5c61980c30826014c0448b3f0bc236ea01bc03f008a1d543a987571866030c1e885ab0b4a0f14028800f010606c454b8037082612dc0448c191b76339c64781050bc201cc5c58b3f04022d4201bc7550ea60f142d283d100a2003c04181b1152e030c06880370eae30cc2d583cb17f6016402d85df02aa099c8bb82808107009c06184630586079c01f83df0eaa1d4c3ab8c3300d2039c3cf879b1036223c43188390f6a020c5fd85df09fe103a041c027007e00dc02287550ea61d5c61980c30e920f442d585a50b3a0ef420984b7183213ec0418089197a36ec2f084a5167e165402a8a1b01b20cac04d814881131d543a98757186601142d585a5096e30641e583c501a9020e67382fd093a175c0418cdc80a301143aa87530eae30cc2d585a507960f14044801100a2339c25b8c1901ab19b404540838cc241fa028c7550ea6011c5fd83d1079616ac0ac8a1b006e01142d280510105011e3a9875507a20f2c2d58159143601140158c69008e3122044c7530eaa0f441e585ab02b2286c02285a5078a06c40448083825e2a5a01fc0450eaa1d4c1e885af0b5616941e783cb078a00fc07989db010605640d88a1b152e022407f808b85d22e2a044cc731892034c64a40838eaa1d4c0418a970b5e0f3c1e8803f01e6276c3a9875507a20f2c2d58159143601142d785a5083612dc5fd8c19005604046244083806e1d543a980830016022c04481c116a1020e3aa875301062fec2d783cf07a200fc07989db006e001c02287550ea60f442d585a50b3a0f2c1e28159035a286c8bb80fb02fe00ac25884e71856317460c847b1849020e01f8c0880a3)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c01e87590c7618f414c843b20ce030c0d68d591ae200f485e85bb035d06b601e90671ab2030c01e87530eb218f414c863b087635c485e85bb007a419c3a987590c7618f415783bd07960c3c1e89137053210ec2d283c50652193c6c481ad07dd0ca601e906701861d4c3ac859d0c7a0abc2df85c304120f3c8a98277078a0a5c0068b4d077a0f2c18783d1226e16ac2d284a7002a002c07c84e50a7e06b46c7832907de3622061c03d20ce35646b8803d0ea61d6431e80c30c760a6421d8757083e12e435b82f1083a100c6bc441f8ea600f43ac863b087618f414c80c320ce43345a681f307d620ac41888b710aa21043f3821d083e36ac6e080431a51107e2ce85a5169a14fc214915304ee0f3c1e583c5077a08fc3bd8d511a82010c68c41af807a1d5c3a986b50d660bc425c864e818700f48338d591ae2362401e90670ea61d6431e8b4d1af216bc157915304ee0ef41e5830f07a244dc2d585a5079e0f1417e84b907de06bc14780c287df454c5a687570eaa0fbc0e1869917222af45de8a5d0dd2057c69b43efa2a61d5c3a9869f0d3a347c54a8be302be2bca140c1f3050220aa061c26d0832030a17ec1f3007a1d4c3ac863b08760fac4158d8f050322dc43382218b6e18346bf4209807a1d643ab85af0b560f3c1e5826b083618220aac3cf07960554868826a839707c434a415789920faa0aac03d0eb21d5c2d785ab0c12434420d40c38442030a021c523090500f62e985d502ae0fbc3ca85c90ba20fbc0aa803d079e072c1e5826d04de003c1de830f008616f42dc87570eaa16ac2ce82810ec6002c25384ed00721d9c13b828f04021a3410442818b9217441f78155007a0ef41e5830f079e072c1368157008602742de85b90eae1d542d5859d078a03e425384ed084e10ac3b8848b06a61a2c13b828f162608266c487570e92070c1e283d10b4a06b417e8699050229620aac1cb008602741e8859d077a07742518762807b0f3c0e583cb04da09bc00783bd061e1d643ab83d10b5616740aa87630016129c276803d00822e945d18ab714062e845ca81110bbe341a0aac3bd07960c3c0ab83d10b56167407c84a709da055455b8a03174204441048d1287df17442e481cb02ae16ac2ce83c5077a18dc3b8827906a603ec258876309d90bf61e283d10b4a06b43ab83ef0e921b0434c82fd1a62193464743ef8d361a7c57380a713ad0186033806084131d5c3a982091816070a104c6990d3e2e920e5c5d51ab217440e58d88840731ac27d8dc6839717246bc8043013a0ef410185d107960c3c0ab853b0b9218dc3ab875507a20f1410485ef0396129434d8d8f084e1e541a9913704ee0fbc589841f0bc61c9458a42098ba617241044749957a029c4e144ff8d821a9220fcad9014e273a0e5c7590396107c2f285e117d1107e3ac8757180e178c5f5422189fe107a101c5d304421d24101460189720bc435b42038b9217446de8209040508863a482210ba235aa110c74904f2055c8a980fb0b9214ec0f987590ea60f2c1de85d10c8236f46d18dcd061e10ec3b3853909720fac104882b0bde129445b821910ce1804110479387ce183416f47498ba61d242e487928f2b14e421547938412080c6bc47498b921d223bdc5af0b4a1dde14784388e93174c3a4413f81f204fa3a4c2790e9235623b9c08f024d1dc60ab85bd0eaa1d4c85b476782ae16f41e283bd093212c429b83528e931a5c1de83cb061e055c29d91530a7208242f78d790eb21d5c3aa84a504321a6c59d8b350ee61b9c6c7473d87d61a9441786bb910e22820ffc1f103fd19de44388ba89ff1a7c25244a387a216741de81db01ee0772203c53d1699055e2e985d50ba2055a101c7570ef5072e3ac87570945055e2e483bd07960c3c20381570a3a072c13c863709fe03dc10487630bde080c25244ff8ea616f43aa87070b4a167429f842a88f7369c23d8dcc84071a7c6c441cb82ae080c5fe81ca84071aec6b541cb8b92055c28e8407021a080c1de83cb061e16e43a483c506a6056c07b82090ec617bc252869f0ad20e2c61d8d6b1b9a1cf40f988d510c21f4c0e481cb04e631ac5f384fb843a183484b41cb8eae072c27d84ff030e2a620abc5ab0b3a13941de83cb061e080c0ab86370b92101c33b914d0ece16942ce853f0652363a33bc677078a0ef41a9876781ee08243b38763879e0f2c136826f09ef003c84f41578b921d643a981570c82368c6b58dbd08761dda203c203077a0f2c18785ab0b3a1394021809d07a2129c0ee82b90386010c04e87590eaa2d545d68bb1157218dc5d080a71382101c13b914d171a2c4c37484f71739101e5aa875517621d645d6827321722d0a101c5c9077a0f2c18787590ea60f1414c864104ea09e421d8763021a1dc41a9879301ee082410185ef0a3a1294203869f1ad514766cb8dbd097e36aa203c569071e056c3a484a504321a7c61d8da31b661cf46e688cb11aa233443088570fa607242038221030e100c54e42218eae0882203c7570eaa1b9c28e8b1f1676101c89d47718b7a1d543a9870506a2146c8a98d5d0ee235aa3c9c3c5077a0d4c07b82090ece080e1e783cb04da09bc101909e8ecf16ac2ce84e5083e35e23b1c2b9008602742ce83d1077a0774253829904ea0f2c18785ab09ca1d643ab85af079e1d9c5d68baf01e2) (ReplayFast.packedGroup 6 0x5c0054add95922ad408989ea95b3002c24683fa8bef015c2fb805895a71c7c15c4abd89720f921f1c69907c52ae601283f8956f0a3c00882109533198c2df4a978972120a422c8450c512a5611f821c95270b740fe4a91847e07ec863821c94fb1fdc1f5480b901610aa53bc23714e309ec0fd4a5f80ce1da252ec49d08f9294e8b5859c948720941ec47b180c61ec251fd06f043d28de00b82309437100c5014a19a2fe0f9a501c3e7106e20a24f7c40322b50ec60f385ab0b4a1dd414280e50762052a4f4c0250469276e286850507e927660a0805c93af341c68283d293ab065c4e1c07f0d2a420a4d3c2f7043d233625c88cb89361252461c5c90b7d230625c849b092122fe25483dc91770dc416283d2916f174c1fb485d8e1e1c1c2aa885c916b321c64283d28e83349469183d285630ac43a048ab8d8217aa454c49d0ce5229e2378cce9143127479e47e58d761f92445c5cf1115227e2028dd6912f10146fd489588063e0240bc4c3102d223e25f83e8911b11a41fb488b84aa08c2443d1110e7521fe132887985c6342a43bc51b090121ce23881c090e311fc1fe84b907f121be012801f1d4d21b625c83ea90cf009400f8ebc90c70a6403048618e1e1c141b7847a90bb0dd423d485b846218c430548598666101a42bc5d5046217f431f485587b20c5e8b181fa86270c5c1db8312909b100c1ec44bb880212ec1f447d585ee419435382990fa914c6121821e8a5314a429885b2908b21ec432483ba116204a41cc663093120de84083d8906b1d741ec483185ae1a3a152d0cb07d109662e782a504b208c2415c4a108fd206e32d88198b8216fa40bc2f7023920563ac8826902708f40fd481185ee41923b6c76d0765203e88c88d085bf0b7c1f4480d8a12101a405c51b090520263dc8706900f08f4143480388060fa23ffc40d1bed1fee36086708f3b1e742d747f987d21fde857847e8feb0cbc18847f385c6094468547f188e203ca3f6c8a722d61c8a3f5d08107ad1f8e20283e88fab1cc432147d3893e3cb2169c2d3199d1f3624f83dc8f97091c0fd47c9846e07ea3e1c8470fb91f0615982308f7f0ff41ec47b986f211ea3dbc2990c8a18fa3d9c49f0f2d1ec606990830d2a01f23d7c8210db218a23d3c2d704f608523d2c89d0d491e8e42f88d48e5b1cb40f0479f8c8a18ea3cec84708fd1e6e83583e88f2f11fc3c6d0a307b91e2e32d90da8f13191431341e383c6445a023c1e5008d1e0e3a791708f03078c873413189fa04c20bcc54902f11dfe4f489ee8ef7078c878420b89fa082a06fc74d01bd1d5e3ab8c7c8d971d3c36546c98e9e1b220d3c1e3034d06a60f181a88e731d2c39c473b8e961cea39ac74b0e691cde3a5873681c3079c07046c78e9e1b1a0fdc1f103f507f60f881fc81cf079c07340e383ce038a0a5c1e50295051e0f28146829307940a447238e9a1c8a325c7510c951dce40d87f88ee3206c3e5476d90c21f4a001c80d00051d9e40687ae8ec720343d34759901a1e323aac80d0f051d4e42a87c08e9321543d2474790aa1e2a397c8550f0116de44785b68e5b223c3ff472b91562132394c8ab10691c9645588088dc3230c41d46df910e225a36ec8870f7d1b6e44387a28db3227c43f4695913e1e22326c8b710e5183e45b877e8c1322d444a4601916a21c22f7c8790c1d16de43b860e8b5f21b42db459590c616522d5c85d0b29169642d85948b3b21642ca453b90ae16521d9c8170765078640a83b280071db400141c983c20722072c1e701c9087e0f9821e843707cc10d421d83e608720e6c1e10399068e3aa81a2838307bc0e0412b83de04aa022c1ed008902060f380808a3b07c48a144fb8046451a258c3352279129e00890dc894b1d5487e44a3866a43fa07ac1ef01e903be0f780ee81e707bc07940f183de03c20d5c1eb035507760f481dc83b307a40ec415383da054a23dc7550e5d107e3ab86e0883b1d5c36f44078eae1b721f7c7570db50f463ab86d883af07a40eb41db83d2076a1e7c7530e8d0f2e3aa872c878b1d5439543bd8eaa1ca20d8c1ef036103560f680d486530ddc88a42fd91561faa15cc3b30b2a446c40c4281901e0eca110c3b310362062104c5d308a6007c1fd420381d202520e1c0e9019106be14c8278835b23343fd4155868209ec13b40c385520074067404b8856061c06740498552007411a403d86a209e201bc037007a419c6ac40379ae2030c1408d8f007a00dc3a987590c7610ec31e8299009222dc43381f3044101263ab875310561f8c1f5860120c900de01e90671ab2030c3a9803d0eb218ec31e82990876419c01b8d71007a16ac2ce90bd0b76170c02480fb0a7210a424c815509d9012601e90bd0b8608241de83cb061e1d643ab85ab0b3a13940d680f7002a002c09d80490096182201bcd7101860a0401b85bb05fa12e40d780fb039d06be6c480c305020ae417e4037878a169401b8753007a1d6431e80c3050206bc29c842901f609cc3b98190806f00f40618281035e14e42df865d1b1e1d6401e81f30ea618f414c906705fa00dc1018dbc806f0ef41e5830f0eae1d5401b81c30d322ed43738bbc806f35fc34f80371b090a063aa875306a2101c38541af807a1d4c3ac863b087606bc17e851d050242aa15cc4bf1ae906be23d82fc835b129c15c864e8187)) (q (ReplayFast.packedGroup 6 0x24fe0f88bef03e63f1c155893e97df07c40f98fc7055607c45df8fd509722fbc1f5882f0d762fc43d682f103e63f1c47d85d50c7a09e413a839306d60b44176832f05fe28dc7b98dff02362fde0a18f2297eb097c51b4bf38baa190a5f8c4b905e207c439886b10d4e3f7a5f7c1f103e63f1c21d82ab0baa10ac13c86430e0215f25f5c5d517d32edc1184be78a4e0f4a5f2c50702ed2f8e155823097c30d44385870f04ee196c3dc4bdf855600f25eec34b04ed2f5622483fa97a7127c7914bc991be178447a4bc786da06048994bbd8bb600945de4bc584622f0613a8393065e2ed25dfc1f103e63f1c01285db11f60aac5dec231065e09e41c98bb7976e09e2099c39d026615fc0ee4baf83e223ec0f98fc7175e2eca5dcc2ff05d92ece15585d517662e241cb81dd04ea008411a823105fe2ed25d9c5830b0a190a5d7c1f111f607cc7e38baf17652ede13a8bb5859a0dac1764bb383e207cc7e382a9003a2ec62ea8230975f0aa42ea803f04ea01241b58397059a0cbc1764bad89520f6a5d5c5cf0c0d245648a807312612ea61168b93872609e247ec28904e923ee0f981eb03d207bc6aa8b93094e23f46408c5511f6034c6538ba3803a2e7247dc8fb03e635545c988fd18aa33542d681ef03d207ac2d381ed11b62364080814311de33e401080f7026e04940c648fb83e635545c988fd18aa07ac0f784a71902335468e88fb032e2e9446d80d3194d23f60f781ed002e003c5d448fb83de07ac00e8021002e23ec64b8cc519da31d4625819701a6236a47dc1ef03da23ec6648c4f193631e40a180d311b123ee0f581ed11fa31bc6218c93032e050c47d48fd83d207ac0d9890911fa30fc0cb8c4691fb07a40f681b311fa2e8c0a18c709753094c02b4ba583de07a45ce4ba383de07a45d0c1b301a623725cfcb9707b92e7615480c689c7175c27149e783de07ac4f38097085a1f3466a49e793ce2e3624f8cd493cf07bc0f589e700222e325c8c42d07b9279e03481e903da2e4c5c88005000e04dc25c847f1092000c036c1e903d601b4653806300ce34744f382730316063c00380fb0a3633546b9849f17222e5e851848093cf35ec03180671a3a000401e8d8d0c1a279c00380fb19aa35cc24f881d1721279e30681eb00ce34740f4818d0a3614e46b9800119aa026e24f909c80db07bc0f481eb00da031c066809b13ce002400f843b19f2129c6b78c8100ca34740c6851b0a72139c6b9406d83de07a40f5827300da03242138009085a062c5cb8d1d094e20ee0328c8080db09cc0f781e903d610ec0368b97094e32040328d1d0316063c29c844b01ee146c6b98d6f19f2139e26090b080db0aa46aa8273053216b42cf83c903de07a40f583bb03da10b42258d6f10763204032806f00da34744c9899f0ef2062c6b980f719f20c3427384c1021e296241dc27b03de07ac14780931a76003441d49e784f607bc0f480cd0876279a5cbc27b1a7607bc0f48b970876030c06680c91aaa0a64009883b98aa08f410e883b0fc12e5e13d8d3b03de07b44f38299055235545cb87d720d641a410e8a95046e08f46bb8c5500be0ff420983e71add2e5e13d81ef03d22e5c6b78b99803e112c0644b979aaa07bc0f681fb046e08f462a805f172b0ff450149e79a760f240f781e9079a031c04d801f0026007467c8d6f18aa09ac6aa823d13ce1f5c40949e783d207b4835906907d6087c089811513cd2e4e0f88d3a972307bc0f58c81171b0f7421680929717176c1fb4b89855609e25c0c57f03ad2df608e83eb16eb1d9c4194b6f8a0a2db62bd83d296d7174439f86b296d301f4019860f0f0d061e1cb8579030e076234ed06920d60fa434e821e96cf03a4006820301260ddc8994b6581ea2d8e164827496c31abc42c42bd8c3a0af25afc50908392d76282848509d12d6e2e4881a8eaf0cf43ab4325864a19ac36342bd857a192a2bec57d073e1ac41e74b5784f209d41b582cf052d2d561bc83ca8bdb333c1e585ed16a3206c23d44e38046138c1fd4b4f977e051a33cc5c3041d04f633c85be827304e4004813c969b14dc2144b4b8cbe43ba5a2c275072a09da5a1c5a30b42165c0028009003a009427684e70cc22d0459f85570ab6125a5a0c5530ab2125a59fc09901260b3c0794b3d886e109a59dc25d060208ca45dc49d1efd00de01b88ba8a5300dc2944177806e05da05ec03701792ce601b91288b6700dc89643d3806e16ca176c03707a50bae17683bf05d52cde006801b029e2c3a59ac75d07b5137e28d84de966710b4115c43b084d00de115803696630d0413c4b2f96022bb2596c16114dd2ca60318768964f2d6c5ae86e716b12c961ee8b23904a2262590c67309022c7e423889896370f6c58bd16303f92c5621d83e6962709ec13a4b0b8ae20e448984adb846e0ff442a4aa5893a1e5a551cb0b07b9278e516810f13c529ee53d8adb02be2f1a50fca1f154a059c5514b0f81d20162586c35104ed2bf657e8b808f8f1dd43e34b0b83e220720acc1f302b12a7e121821c936b2a7c59280a713692c2683d8812960f138c1874b0197b6057c5474aff8f2202da57ec61d1681080e006820295f744642d24af9893a0f6a57bc481107e4264840908d0c320f7257ac5e303f50c5e18b83da95e709dc21483410a361bca578c29904e92bbe84581fe95cf) (ReplayFast.packedGroup 6 0x3fbc7ba84c902ae261441784ed0d76141c12e86a085e707cc7fa8e4f1aa6355c00085b506aa3dd40ab88290f0a21ec03f862906ce1c4421287051ff61b9c399894112a60a6c179872c86ab07cc7fa8e4f06aa12e425f8ff101f2109424c4355827e00040f985b507d620a43c2887b00fa18a43888451084a3ae438280d31ff6380c373800f002a42c400580f91fe10aee0f9893b12de253c4ba83870c8e1a6c34f829b12e225b43fe85090af62d7c39284ed0632043417c405383e63fd4218805282e707cc09f82751fea0a2413d82790876109c215842d00f6190c029864080f7146c1a081f30b6a1cc41cc85770e023fec1e786f50ba222cc31f887b0f11014e0f985c90ba63fcc32b8ccf1fde11bc2018962809f07cc4bc8d531aae04fc1468053009e10ec1aa80010b6a09dc213842b06820db41a4836906de0d2c216851b1f4208547fd8011001e393c7998e03032e05cc487890b121a245c3dd875306361e1484088bd00f60f641ee86f508ae0aec2058547175d238647088f70c3a23ca5c5c02517152f160698032976f00742ea82b304692ebe2b6838b0571262e21880d307b21d54019405392f2014a499c40520390896499891700e623da029c13f051a08942e185c5009e10ec1df83c103e63fd47fb8ff304ee014c1b6834906d20dbc1a5826f1f423fec10687130022245c7278973832e3cca029c13f001e07cc7fa828d04ee0db41b4836f069608347fd87131266245c0298e4f086201cc4b988f708e210ac4bdc5530871014e09f81f3094e014c45b839f92d2100c7f74225827e170c2e283bf078207cc002828d121209dc1b6836906de0d2c10682251fea3fec1378ff70e2600e44998917094e0e7c47b492b84220dc4109491184aa173c10881cf800a08ca098c02507f5013e09f828d06aa0f0400081f3122225e47fa81cf00d20044484827705320abc1b6836906de0d2c75c809101320854106891d1ff6034423885c5016e03cc7fb878f004e013c3899081120e256448b83dd063e04c20e7c1f3027e25e47fa8911051a073c495893186de09da0e7c13f03e63fd449882af1c9e0a341e0842d04ee0db41b7834b125a073c7fd8639084a24d4499892f8dce24ba4bcc2ab1211244609f828d078225e448882150b86333c2378469084d244609f828d03e600444848277055618c41b683491c9e24447994979827e0a344a6c36904ed244648881971f4124c61468274925b24b44bc861d12f524ae48e896f125618744b9491d923a187c30d8932923b24c4310898a873f01cc72741cf80d2073c30e8973122e25ec039846501e223da0e7c06912f225bc48a846501e223ca09fc1f103e63f1c0e7813f0bb20e7c32447558eaa209a1cfc1f103e63f1c01280171faa37fc20281f103e63f1c0e7813f0bb225340128fd5123a0e7c1f588290efa08bc11b80171bfe00845e28f72975310141ec494d923a073c0f881f31f8e04fc2ec822f004a3f540108f7311f612e42608fd70cc21af435c833d04f20e645db491d83e207cc1558fc6827f07c40f98fc7055604fa12ec5df12d61a6c4a6413f83e23f7c0f98fc7039e27a47ea813f175e23ec12e839f07d620bc3d68ba9003a008400b8ea91ee637fc2ea8b8904ea08bc5da82cd07320d34138863d1f3206c42fe81b311ba24740158118975307c40f98fc7039e2ea21cfc1f103e63f1c0e7839f002e2ea62ea823484bb07c47ef81f31f8e073c4f48fd5027e2ea41cf825c827f073c5d781f103e63f1c25c84c9097e3dcc7eb8021027d0e7e0f881f31f8e2ebc21d80c31d520e7c48c80a90baa18fc0d888dc84bb07c40f98fc7039e27a47ea83eb0baa09725d4c01704b608b212ec8290efa07c40f98fc7039e27a47ea8235045e008400b823704ba3dcc5d48dfe978b2fdc01a49e98bb627a25d4cfd91e461024114c1430069073e0f888fb03e63f1c0e782a9177a08a2183c5ff04e108a647d81f103e63f1c0e782a9003a08a418385d906022fa2114c1f11faa23ec0f98fc7039e2ebc154801d173a3f7c5e2822904622edc1c9803e845308a413a890917520b3c1764bc5975e07c40f98fc7039e0aa400e80cf08760bc4197832d05fe0ccc1188f730b7216f42e7815709923f64414873d0d8242047ee869109362efe20183da860b0aa400e85d5178a00fa0e7c1f103e63f1c47d81cf1ee6008418282ff05562faa4c1c5cf1035248629b8838921309e41b58274839f2fbc0f88bbf1faa3aa45d781f31f8e23ec0e7892109923f7c18385d90602242417682a104ea2edc167828b146e237472680d31bfd24fe15082d104e924265d781f11faa24842608fd703e63f1c49f8f9912120dac4bbc2ab04e924265d781f104ee0a441bb8e4d1212065c791493f975e03ec273c34911e2062a0e7c1f1177e3f5475481b31f320e7c27381ce91e30ddc13b44e783e20d245d7827706ee063c28d853909ce3f5a1cfc1f11d5207cc7e3843b014e02c415585d50c7e109c471846f17e9073e0f88ea903663e645f78bbf1faa0bc41cf88f1098213247eb8fdf01f619840e748f187d62dd408d439f83e23aa45f78bbf1faa0bc40f98fc711f604444bb83eb105e1aec49f8299014a23c42358bf513062fc44c286a7073e3f7c18082ed059e09d25fac1b105aa333c2ea8bf497e31cc414c81f103e63f1c32285d50c79))) (q (q (ReplayFast.packedGroup 6 0x154c14d813f11f60aec3bb8275072a10e403d85c30596453a376c1f31ff609d41ca83410856146c2da871106de1bcc1a988bd0f2a3ccc41287cd1fe1191e0f9813f0aa61ddc13a83950a3623ec29b84391fe201ec2e28ff70bcb12745cf42bb88de453a0c0c1f31ff604fc47d835305da060432382250b8a1c4c7fb429b827e179414d83b90f120aec1ca82750dda10942a9864108de1dda376c42b08ca04fc02785b90b860e7e667863c85770a6c15682788537179409f88fb053609dc13c828d05120bb415d863108de10ac2a98776857707cc13c82af027e09dc1478289073e0f44212863b0b7217240278ff3065a0ccc19782f905750f460f98277027e10ac23287770aba1c2c7fd83d112be1b9c4ae43d18dd21bbc4c3439f83e609dc09f8961073e10ac19484651ff61ddc2ae870a873f07cc09f84250aa618ec3bb85d30b9211b47f78ff3080625aa194c42b1312119437587770aba264214dc5e505360ca4237864104e6450437643298856154c09f87770dda04fc21585530eee09d42f285b90b860b2c31d429b83e63fe409f83291ff611341cf85a10ab215747fa829b0b8a170c7fb8ff307a21c4c360898e853707cc7fa8ffb027e23ec3df827512120a24176885d1fee1c4c14d897e90bb04fc171868f0666013a3dfc2730dd90e7e232813f11f60f4c3bb839f0b8a1bb6323830f009d0e7e0f9813f06523fec7fc8ff70dda170c7fa872d1fe61c4c360898f0892144c1cf47bb880625a2376c13f08ca1ddc13a88fb00f610e2194c5e506a20ca41a58465084a179409f88fb04ea1bb421c807b0b76171425287048ddb07cc7fc85a10ab2157438285bb0cc6196c3238ff11fee101c187849d12fa254434d8980865307cc7d08465084a04fc14783291c9e10e42ac855d0e0a198c32d8ff11fee12744b989128bcb07cc7fc813f0f1e17943cd842b08ca160431c83cf04ea00f4319844908a21bfc147878b1fde3ae40e081db0b7e10e47fb85c30b423fcc1e884190d82100c376479b8aee1c041e745e583e61e3c09f827704f20a3c31c842b0aa615dc21c83cf0c6a16a423685370dfa1e2c7f884ad0b7e3fdc2e18205093a3fcc1e8892712fa17944b2478f87460e6413c478987362e4a3c3c6390eb31c2c399c70f0cb611ea396cb5512620f2a392c4511d711bc61cc83ce8d6f18ec350c64305970b2c667469f884e19d621583f707f619be2b98be48c8f04fc027832d065e083a2adc8e30162237222ac0a9014e2462205c6271486220a093c2ad04ee01ee008828f156e01ec0938214870f0da4176435586a20cee31c870a8633294c39142f38b6a19a42ef8622853712a4799412786d2049a103c351032105e613b8275072a049e16382ec80a7157c093404f809e04fc47d81f300a60a8c15682af05da3ae403d8e4f053605e40d08e0301de034c47388f905e63ccc103820f06720cdc17188f511b23fdc34d814309523fe47ba88ef0ba21ad435b84d50cc212ca103c2070676239446c80ff0206236c477855b024d0bce10a8335042106860078263042105e614d81f3027e014c15188fb009e0ab4176807b1c9e00042da827b04e63fd4179802704c60be416b8339066e0b8c7998ff7063210c41aa8629110622043a386df00fe19bc33981a1032e05e448184a5120d0d560f98ff705ae3fd438887131ff61c2c42e865f0cc6146c2de8ff91fe2180c2508ff30637120458f87fa863307cc7fa85b50c8a18c412e86270636220c06888250f7e017a179c1f3027e3fd413d829b00a60a8c47d804f055a0bb403d8e4f055e3ae414c8e0301de034c47388f906320bcc322825d063700042da807d0c4e1d644424319800210ec21880b700fa1e143c742f3800207cc31d825d0b92174c2e8807d1fe63fbc7fc878708121a7c3cd429b83e604fc02982a311f6013c15682ed00f6393c18c82af1d72000431c86350c5e097414d827b04e60bcc17c8e0301de034c47688e711d223cc472807d06fe0d5c22a869510420c6c11b833d04ca2da447a85df1fe50c6e0f98d5311be0b040b990e285f3003c131821285e707cc09f8ff500f609741008339066e0b8c3018ff71fe60aec17980d100be109c215846d12f50bce13d81f31c9e00042da807d0e8e220c31487131ff61cfc7fc86c112e221cc47a42bb83e6393c75c8e0301de034c5e488f2853707cc09f807b1c9e3ae413b8ff505360cd41718211001e16fc70180ef0dfe034c1e288e0853704fc0f98215041e003c11b82651c063fcc206898a82e710341ec407b851e004455b83350429014e09f827504f209ec147805302e601ec12ec42d084d01ee0f98ff500f610aa0b9c1f31fea393c21885810c6616fc1cc8731068207cc2da86ff1ff60f3c32c8ff70e2618a437886771101014e0b981f3027e09d47fa828f1c9e0a2413d8279009e23ec00085b500a6190c31e84310c8a11a43138ccf10fa220c440906b0e8e1b7c03e80d108a211242df8eb91fde034c1f38e0307fa003c133860700be084c35f8675067e0b5c7fb82ed0cde0d3c3898ffa80a707cc7fa8e4f04f616f42e485d30ba23fcc7f78ff900a6190421882bb0536113412e429b8b6a2554313898d0d3e1d8443e425d83e63fe47f78ff504f604fc32382f3128e256c1c3829b0ffa1c9412e810d05f20c7418d89290402252a12ec1f31ff2) (ReplayFast.packedGroup 6 0x441e483c30f7e0f6c40f88270c1e1d8c01a8109057e0d7c0fb89f7011a282c2a6845d034e1f1c07147bb802207b40f589e111f61eec0828b348f770f241e181ed0f7520662e7881890eb23ec3ad908b03de07ac41a81ff085a21ce13d809690bb07b40f589e1079207a41e18137024a1f3650787bf820a1eee17289fc8ea700140038c81002200343a9802918a91d4e3a988fb079207a40f583cd03da1cf43a38a27147609ac13885cf0f76088c09a8a57021e1d6c04f8049192d1eee0f581e9144e07bc0638a49014a329a3a9c3c903de07a40f583cd03da31440a1802919e204d43a98a27147609ac11180c70f7629223a9c1ed03d231440a18cf1026a00a41e481ef079a03fc3a98b03155e09ac11180c716a61eee0528c9e8ea70f241e182e48e8f420484583db020607f239ec10101fe2c6a390c1e903da2a7408789f4824b16b42d381248df710342018c568ddb103436083db07de17aa349c41300320fda33cc05700ba11d40e046579cde06cc7864647935e043c4ce460380ba015c283847507a5175e1618463025d13be19585030292464c07244eb89de166427545b5814a0e340e642c7865e0b1c111826e8b0b16140ee455ba1ae227435342958a1a14141fc429385260a54176446988fe115685183da87df209443a43c58896109a1cfc657111a333a1c3c5db004a2e2c1fd850708450cce2ec91008663114421343298efa00ca165c4c108fd0a6e3b1882684a711d407940ef84660e6c1968036809f013c15580ee839f0a3c13b40ef81de09e20d2c555079503be02782ab01dd068e2369109087104fe2028a0281df068c027813f04a60f1c1288275051e0e7c002801d0042009400b80ef034a3e0472b8ecd039e0cdc19882130b7208ba0e7ce1301a623640a18f44834b013c09f8251039e0f1c077813f009e1fcc12881a311f60bc41998331060206945d9829b1ba2375c165838685370a6c7648ed31da21024360896685370a6c194843b1c6e394c72e8e5b09921b0439e439f827e013c129825117610e1e0d283291c2a383c709843114350ca606988d911d600bc46f425384ea013c09f88fb051a0a241768393039e013c2ea813f11f60a3414482ed0732068c1c3825285370a6c48f845511b90a6e14d88e3016223b214dc0a508aa24f2129c04f11f604fc146828905da0e4c11a8021051e094c02480ef040208141a78397069a0e6414d90f706520f141cf83ef0ab616d433588f7124a256423489068b6b246c48088e508d225222adc8f51246255c4828469814a043c74443ef9c2e396c7688f8517423eca1cfc9451272246449b88ff1286043c3358f84865316fc0d1865d073e0ca4257439f83461a3c1e583298b460e7a14dc04f027e0a340d1829b040a080419485bf07de107432c841e87df04fc14481a3070f16a41cf43298b7a176420e83ef0b42143c1e586928537013c0e7c5d5045d068e027813f11f6170c12a85cf0536180c0e782f3034609d4112c2890449068e150827303450bce13b8279051a0a24153c2a705d90b2e22a855a853704fc02788fb127e068c1128b88839f173c12a85c306720ccc0e78212844b0a342e782550b8609cc445822f000a0e4c109832d05d9068e12a85c304ea09dc4888679054e0cb41c3404f827e23ec0f9804f085a109c0d1807b0b863fd42188e4f024f0a3c09341a383e604fc027842d08523fd42188e4f051e004413b891d0132155437d81a280f711a4194404f83e601ec213843b027e23ec2248fef14060ff420184051fe6380c2e185c9001e099c02786050c0e24ac3c4865303030ccc176407b83e604fc14d807b030211942e886390e7e112413a8ffb0e5a3fbc3bb8ff5044a16842e285c308323fdc3dd8ff28577170c06c418180f60a6c39f81f305963fd421a8e4f08da11c403d82bb0f1e1cc414d813f11f616d47fd872d0ba218fc15182af1d72060413d828d05da1efc7f982f3110618a43898ff707a3171439042f383e623ec0008747104a01f41ec80d30806380c7f780190d3d06060f98ffb0856146c00085b504ee238449683410302029c37a8349117a3e843a98174859701ec0f9842b0aa6146c398829b027e16d43bb82770682191c7fd86ed0dea174411288bd11663fd42e285c3104a21ec7fb8ff307b20f74179871307fa100c4c78fef0d560fd215dc07b027e11bc316842b0aa61ddc317827480f70a6c15d842508ca0b2c03d81f308ca17447fd813f0e5a08942e183298c6223f4667422583e63fd409f88fb0b7e21742ac87770872049e093827480f707cc212846505963fec7fa872d00f6168421b855f0ab2393c112832904e61f3442e85bf0bae172c20c83d11fe521760f986590cc23fdc7f88713093a25fa3e6c5b90c7901ee0f98465027e23ec3bb843904ea09dc5a2807b0b7216ec2e18ff308920f4420c80bd0a261aca396c55d0e590f460f9842508ca0b2c7fd87cd086e157c2ae8e4f1fea0894194827322250ca609f83d106522582112c27510ba238411289150c3a24bc49a485d8592030407847cd83e63fec232813f11f61ddc13a8277072a1cb47fa843900f617142248ff71fde1eee38987ba86df196487742cb827e23ec32f87050e1e15741b7834f0eee09d421c847b0b8a01ea15dc29b027e10ac2a982cb04ee0aec3bb47bf84ca1b4c30542cb8856)) (q (ReplayFast.packedGroup 6 0x1f461dd83c9062a07bc3e78483108241ac3d59069043a31fc67a8c530c8e0fa44e0802b02351f3e25f84c11a211f3639387bf8a360724213842d0bca360a323c1ef03d207ac0f68646814307bc0f480ab015e02844d6479f9902018c653464793c601ac323477b8b62169c21c438783de07a486441c983921dec3df80630e420e1a3bdc1c910751c860f781e9055e1144066462983de07a45cc4605938201ac52c4387995e14e464d42458b82230a092c0190b5a07bc2d881ed0832049402f41c983d607bc0e4800d048907260e481ef03d6129c3028629195e019c691853d070d138e38984a905ba19ca1c3cdad1b6a18341e185a7079634fc62d85b10892174c3bd84e31abe0094155838710ae2e2a271c4e31a02174c62d8dad1a7e16b41e481ef0b620f3410b823d04d6028c3898db10e4e333c2118da90c760fd420686b10e422c12051cb2b014626da3bdc59f07760f3c32182990556201c6af46298c0a07240f781eb094e167c1dd85370c52019c64f8cb71886330c30684490ba6109c216877b09ba0f3c32182990556201c651477b8ba607bc0f5914b07ea001401283fd0122328c13d87c48c5314e429b86051a5618a42248d1b03de07ac2538d350c1a313c68b83c30776109c216877b04f60d4c13b477b8ba6167c1dd87c510260ff43ec83f50db2137431383cf0f3d18a6302824912ee176c0128425011a2b62302c1c90f9a16b40f781eb0b62106c25380690ef632bc69f8dad18b6019c2028d23022214f404980911b6a10b413d860d07b21f1442a88211abe08dc12386d91b52189c31485cf0c8a1c4c30285c11b611dee0e487cd0b5a07bc0f585b10836129c03485370ef6019c64f8cb71886330c202860d0222024c048842d04f60f643e288551042328c11b82470db232c431386290b9e191438986050b8232ea3bdc5390a6e16b40f781eb0b62106c0348d171a5634d43bd8c4f0c1a04440498091085a09ec1ec87c510aa208468d8237048e1b6469386270c52173c32287130c0a170469747cd995a364403385391a41072615781c88f8b08f442a47bf87920f0c1e683bb116a14e463c477b8e7a14e46c8840518b51cf66908405189d1a262028110875f312c11e8cf081af07a40f680f901ad0c3615782788567174433085be848b01b404841f78e2621120e4c1ef03d207ac06380cd000a109404941bf893e32ba0a2c3c907860f341dd849f116904961e483cd04e2005c13641118b5a07bc0f481eb0b4e07b400280071902004400681f7134626644d58145020203fc4e489bb096e1a0434386890cce273c4e8832b0a060d9c2a78111024a06344e68161034e313c68b87c50e7a446412386ca822307bc0f489ab03da26640f589a307920f0c1e683bb026e272c0888cf118961cf411b8247047a275c5d58cf4828b07bc0f481f7135607b44cc81eb134632040068011000e00141e483c3079a0eec6238c3713f60c340df8125028a2724662854909fa04d415983af048a0724664857103161dec4e9424583de07a44d581ed133207ac4d181df02ba217443a8327048a0d7c0a387bb850a05ea1d7c7cf0fa2439414281a9075e051a3bdc6b10f350ace1d383a9169e06a20dfc1ef03d226ac0f589a3031a27340b08cc8828b00141e48c8107860eec1e6801113f6003462381f70f7608f4668824503de07a44d581ed13320514003830d186e07ac4d181df024a27242a482b310ea0d7c0d4812d076606fc43e42b383ee320400283c907860eec1e6801113f6003462387bb047a334411b824719be173c118877b0566324a3bdc00703d607a464081ef03ee26ac4d1815d1992062c0068c4707860f2400883cd077627ec00287bb048a07b44cc81450b4e06fc3bd8351079627423ddc1ef03d226ac0f68999021e26fc1e183c9079a0eec4fd89b310ba09ac11180c7137202ac649430d83de07a44d581ed133204dc4e58111198907de00280071902004400681f7061a1efc623802907860f241e683bb13f607a40f587cd0f76063456b8cc902ca21723e6c005000e3204008800d03ee0c343df8c4700520f0c1e483cd077627ec0f481eb0f76063442e815d19911efe6238029079207a40f583cd03da289c51d826b0f7e088c09a8a57021e33123dfc1eb03d2289c0f780c70f9a29223ddcc81001a07dc623830d00520f0c1e48011079a0eec4fd8007000a07a43dd8a9d04d621740f781e910e61efc43ecb9d19251efe0f781e903d6019c0518cc915aa1efc0c5487383de07a40638aa90142324a3ddc3c307920f341dd89fb03de07a40f5885d013e05746498cc90192031c0c5887310aa09ec3dd487383de07ac2168273012d217647d81ef03d61d6c41a908b085a21cc0fd430d990207dc0f681eb13c207a44f6830d02ba057c503800510ba23ec0f78273012e10b441a485d83da07a44f681ef018e27e43e6c0a519251f1e0f481eb0a720632186c00703d607a464081f71992062c0c681ed13da07bc18680a5014e27e450687bf84e61eee21280968ea70d9c391430d83d207dc00281ef1926114406441f783da07a43a989ed03d6278464087bb02ba027c0088007000a0f241e181f71a2e327c0c6885d0f9a33c40f481eb031a07b44f683c907760494508811514022e9418641f79902003462a81ed03d21d4c4f681eb13c232043dd815d013e) (q (ReplayFast.packedGroup 6 0x2040cb81468dcf07bc0f481df06860d14279815f15d62bb44d886e715d11bbe0f781df03d607b45348a8f151a26944f28a8b06860d14373c74d0656140c161846304420ec645888930d8e1c4c32542fb8dc6167c1dd80e1079e1a5c2d383c3079607a40f585dd07620d0c1a286e705f62a340af8aea85f713cc34b81ef03be07ac3a7832b0a061b2445288ad1162460c5dd82210dde0f8c38a815f0ade15ac0db89a514fe2a2417d82b70c721ac4522471583de07a44d885d7056e2ba43178aaa8ddf07bc0f486ef02be26c42eb845715d218b456f46ef83de07ac4d285d708ae2a2c3168a7e8dcf169c1e186e3079607a40f58699151e1c5438c87271b851a660af854f15d913ce0f481eb03da27cc0af89e487c71d3c195850315f61b221d8c1ef03d2077c0f581ed1596271c5ed8a6914122f643a6854f0656140c36488ad115e2eec2eb8bd70c5a2f2c2b7845710bd03862d383c30dc60f2c0f781e903be07ac2d883cd03da071c3a586ef0dce2b2c4e38bdb14d228242b8854f07c60b0c15f82b717ae2c445938ccf0bf617f43188bd917862f2c281802b08c2029c2d583b10eea065c07043e383d629a42d383c30dc60f2c5ed854f06ce07a45658571072207b450481ef138e1d2c0ef85b1079a13cc1d9822111ae22c4874869711c22f5c66785dd07c62f642fc8bc308c2140415c43e383d629a42d383c30dc60f2c5ed854f0dca07a4565857103da28240f789c70e9623ec0ef86990a062f4442f86cb08c2115c3898bc307c62f2c1f68d9891c3077c110889303da28240f789c70b5a0f2423185d705721774281841d17b113ce0f48acb0ae20e440f68a0903de271c3a585ad0792077c193831f06560c8c5888b8f17b22de43b68bd708c6238420e82cf0d2e1abc5e790e917a213cc3d148e18bba17fc0978bc31122140442f476d8b620f342fd8cce83c303943ba81e0839b043c18f876d03991bbe0f481eb0dde1ba459746e783d207ac37388df965a2b4246ec6630a6e10ac46dc6390e1d236625f882a917b21d441983e6852b0a541e948b5820a0f72459c3d708d3207c411906b21320f9c26f8480858b0b1414b43fb80120fdc1fd83fd097211a232bc6571dfd1f4e24e87d2911b1ef40b842df88060b7a442cb5b079d15fe2bf81d89107023c02942cf86721a0420f40f5859e03d2440c067000521f68a5866f116d21d60f9800290e707c428e82dd0b5e185e30b867290bb142c288849090af0dc417248438cbe1c3a41dc42908ca10aa41cc49f07b6208c84c87d0900f001c0be80988fb311943318b410cc620e45b784968fa3127c24047cf8db61f6a3e6c00d20e91e7e24088430de51d861da834f0f1e1d62050c7611081025e3e680a1084a07bc0f5879f00da025a3e6c45101411efe0f781eb0022024a3b7c1ef03d22e8a302c44919590c561e481e9077607b40118135160e04da0e4c1c900c6019c63c41c998de019464d40a18e420282051c73f229d0286213842d062a07240508cb100ce028c1ee849f19bd051614c8b308143109c21681c90a3602843028063084e10b40e4851b028a1794646414583de07ac25381448c0b179465d40a1884e10b418a81ef03d616c42d381ed0142171421c81450ede327c3df809104f6215411b823f048e328c621801700ad051621385a70b6210e42168315039205141ec83dd07fa103424f8387188d051603380a39046426441281c90002146c2d78481093e3324671853d0c1a33aa050c427085a0c540e484790a36028405180630c0a0f644119099090205146384605879207bc1e681ed07fa100c2068c83187e2e2c00c805f00b2003c13640a3884e10b423c860501460f72302c4791046426405184808143109c2168315039207bc0f581ed0a36129c0508cb7193e18143b787bf10aa08dc1238c43024a015a3dfc3fd081a0e1c621476f8b6216b4034800d0846310c20681108c0b11e40008af7014706fc64940a1814207bc0f584a7062a16c41e68ccf084e10b40518d470c0a0f6440f9069152a191c6b2460587fa10341c38c628147019c0f781eb094e0c542d883cd199e109c21681c90a36191c302860d014635b429e8d1a81470c541e483cd0b62333c323826d00ce07243b780a28c0b0004432908d2102426454b86048edf11e42d6859f03de07a429e865b0b7e2d2c6998d170ba6139411f8d21097e26d2051c60d014207bc1e185a70796353c54a823f0fc2028c845861703f5191e2ea82ab0c7d18161ec83fd070e1bec2e983f4870f07bc0f6800d024a016218ac5c90f9a1efc18a81c90a36361c40d8cf90986120c42380011b1a35ec30685ae862b1efc3e681c908f216b42cf81e90b4e07b418a8139070e139407b85cd103614fa18ac7cd062a1efc1dd85a70792167c0e484790c0a07a40f6851b061e008409b84b9090620fc84089e6861f0f241dd830e8c0b03dc29f8983061d0e1e09a81390046139218ac1c903de07a428d879f174618a41c380cd01920a6400d86050f9e0eec1e4831508f216b42cf84e50ede120c420906b20d21f446b48c911a22191c83247d183de07b41f487d1189600b4017899c8fa307bc4088c7f18a6191c01689c08c0b0eec1e4831508f216b42cf84e503de07ac6418da119fa356c26182f70c091dbe23c85ad0b3e13943e88da119fa356c261876f0439) (ReplayFast.packedGroup 6 0x235442f8699070719f423d412983d2057c0f789b106b616b41e48129083a216434c8aed0bba199c39188c51776175a0a4c5ad0b3e0f241dd86ad083a221442c412d81c2057c0f481eb025a0e041c28aab038e18e4215412d81c2057c0d481ef03d226c406e81df03d60f0c2d3812d056e0b0c5558ae906b218c43178ad715be071c3ac84610ada0f2c39d86990f4504b6070815f035207bc0f489b106b613cc06e85ad03be08840bd83b311920a14026830715ae0524559812d15d61d5c333867d0d32058e3918aec825b03840af81e902922acc27981ef1362077c0d4835b02f60a141d9804d060e2b5c1ac8ae9025a0884464816311f60f0c2d3838308f61a1c0448ae28293077c070815f03520d6c0bd828509e603fc0a4814a811304040448834870703841ad815f01ba07a40f5869915da037c391866b0c3a199c55984a3143d0d662d883cd0bfa333a183c02b08c20b860a58227832e039a0d4c1e90ea21d3c574876d15d505260f480e102be07bc4d884f3078616c42d383cd00562b5c0a487510e9a2ba42f68aec829303840f4815f11f613cc0f789b102c6000c413802b01fe0d6c0ef81eb076604b40448a7b07ae16c42d3854922ea06a2070c4f3079207bc0f481df03d60f0c2d383cd145e26941c180e1151e11ec33381490cfa19ec5288a8306ae0c8c08184fd186e073451e876d15160b0c0bd8285100a052c1708027005607d41838a74839b00a415f87bb029505262d383c303d6038454783cb08f6196c0f48a2f070613cc2d883cd151a05246678a8b07c607341ac83571482294434285bf044e28f42f08d76844f0f241e6820104da089c13c41cd83d607bc4d284630586140c195874f0cce07a451781df04420a041d988b1035a013436585df0bc229d451e851f039a02940538a4b0c7229fa0e6c1e903d628bc0ef81cd053a296c2658a4a8a3f07ac0f789a503d228bc2d685b10ade15ac0dd8a7f151203941f680270841132e1e483cd0c6a088c3c5826c87c707ac0708a8f0b4e0f0c39983ca875b196c38741498b4e0f0c1e5847b0cb61c3c08ac59f07761c9c44240e183d207ac517838303de2694279871106ba0384546832b0a06045438581490bba0eb415b82c3149618bc54543ad8a060cac3a681eb0792077c1e1822111621b2c333866b05d229420a4c32b03d607bc4d281df0b620f346678a8b0586118c0a490e285f7197c386414983d60f342d88ccf1516177c53a85ad0b62161c20c41158e9a07ac0f789a503d228bc06e859f03be16c41e683bb1b9204541e781c70ae205242ee8ccf15160b0c443414983d207ac51785710e9a07bc4d281df02922a2c161846304420ae4458871d0d9505260f481eb145e15c43a681ef134a077c39d88d111aa235c88c82210d960adc38e8a4b10be18c422b8a7e822b1d340f581ef134a03740f481df0d2e04542ee86c9114a22c48878221056e0b0c5258a8b0c5e1cdc0e341158d2e03746e4874d03d607bc4d281df0b620f346678dbf15160b0c2f0861d044228f452088b10d8e0c9433384a314a103861ae874d0e2207a40f58a2f070607bc4d284f301ba16b41e481df0b620f34070870b038e0454667841d083e2a2c34b866705861cdc46788d722d6088439183230a8e29443408a82822b03746e481eb03de26940f48a2f022a2a2c30d861d14f629040a48c6d005600a453a85ff147905260f785b10b4e07b40a482fb0bfe433c02b42fb83de0f0c1e681ed00be01641338b9a8293004c00a8cc30366345208ac1eb03de26940f6876d0bf228f4089c05f005231b2070c7110b5a167c1e483bb01c20f3c203865b0e19038638881e903d628bc27980dd03da1aa435686ab14b604e4087870d1a2903762cf81e903d60eec0f686e301c20f3c17d86ad0d5604e406e814909e6044c0af8a8914b6045467c411383d207b409c8abb15ca044c67c414983d207b409c85a707861b8c1e581ef03be07ac2d883cd1596271c5ed8a6914122f445c7874d0a9e0d9c08a84f90ad60c7c1c48d090e2634343668ccf17ae0b0c23182b881bb1b8c2cf83bb079e1a5c2d383c3079607a40ef81ed0a3e148c29083ad07621c643a680dd02c21b9c56e8ac909f2169439584ca81bb1d340f481ed027207bc0ef81eb144a268452a8a67021e0c7c1c484f909963424427884b0e364584140853b01ba05221d6c1e903d60f8a17dc0e10b4e0f0c37183cb03d207ac17d83ad07c705ac0b386eb14690eb6371859f07760f3c34b81ef03d6224c1d683e30dce05844d0846308ae29ac3168a6287c70ec4281832b0b4e0f0c37183cb0e321d34290851f03de077c0f585b1079a0f8c42f85dd115e333c363871705721bbc0b089a1058629aa377c1ef03d226a41618acc875b169c1e186e307961c641d8859f07760f3c34b86ef0759224e0f481eb159e0584536471983d207ac46f46ef83de07ac3738161071a268452384630c5e29aa373c1ef03d226a42318457159a18b456243b183d207ac0f689df02c227aa1d6c3ab07520eb4290851f03d2077c0f585b1079a140c1f1885f0bba22bc4488ccf0d8e1c4c3258acd02c229aa17dc6e30b3e0eec07083cf0d2e169c1e183cb03de07a40ef85b1079a07b417d8ccf0dde1b9c56589c717b628245ec8bd70e9a0d9c19585030586118c1d8834722c208840dc81b50e2b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26a42d883cd08c611845668ac1014f17e46674089808e07a40f5808b144a15140f789a90762077c2d883cd10be16742ca88c721ca0d1c8b08089159a333c3b685f915362b0415f8327060d022602381e903d6022c51281650a8a07bc4d483b101ba0f0c2d885a705860224333847b0e32037c30d861d1586287c0528aad22ea1c22052c1e903de26a41e483c30ef601a4073802905de080454d408983d207bc4d481eb144a23ec1e185a70ea62b4423d867b0cfa2b1c556832306be0c1c044408b83de07ac0238161134202945358463058607a404581c70e9603842b383b101ba16b41e481df0786169c39d88d311aa2eec09785dd01ca0f2c38c854310be140c44980a7083d03961e185a70eb1029e33388cf22d623540ef81eb0a861c8c42f836109fa29343408a64814b07a40f5808b038e1d2c07081ef008e05844d08567076203742d883cd03da333c2ee80810e761c6438588d111aa235c2a18dc922320294449876d0bf2044c51c40a583de07ac4d081df0656140c365885f0e3e115c1108a63056e18c4523408b81c207bc0f5804702c226842b380dd0b5a0f240f481df0b620f340458a6b199e18bc315862d0102291c53180cd025a1c6415b80a508ae32dc661874d0e7e2d6c65f84071976224c36186c515a5022e07081eb008e05841d880dd0b5a167c1e481e9077607b404580a7112605240e68a550272043c68a873f0351029e0f781eb02c2268452380a508c60b0c3a881690ace0ec447d81df0a06029c42f853b10022244844829f025e16d42f0810f147d029e0f585ad03de07a42d8854314de020409685d30c66033465885df08322982045c0e1008e07bc0f581611342118c3a885670762077c31a863914c6029c09680e5112605240e68a5514ce043c27c808a81cb140c072412d83d60f0c2d385430a8229bc5328129838a11ea072c1ef03d6268423182c30ea216b40ef85b110be14ec2ca8891107a0d1c097843f01ca17742ef83df004e108453040e183de07ac0238161134205a41d880dd11f607a41d58391037206d41c68389038e291c52a862f029229ac449846309de00a43b48a390fce088c10d8d6d0e7e0c3a023c1e903d60384565804717ae04a41c8838d038e18bc5ac412983d6038453481e9159616c41e6804717ae333c0408b0106ce153c0f68a0902522f64281832b025a07bc4e380dd03be058c0e385710e76235446b885f0442115c15b8bcb0c622d620b1c1ef138e07a456581df0c5e18b45ac8bcb056e15bc22b82b8828f1fb436540818786169c1e58b5b08f5011e0f680e1141204a45ec8503065604b40f58a6903de271c0f48acb0792077c1e185a7079a0b0c231804716020f2c23d865b028e02041af8363033206745bc8b47232a1a140138029162208042588cd304e1051e0f68a0903de271c0f48acb03d60e440dc81b5071a0e240e384ef16b22e3c08a802700520b1c588408182c6118c16182b90766066c0cf804d22ce02040d9814682c70b0c0b140478586140c1958367008e058e0de81bb036e0ecc02691670e29011e1b3854f08c60b0c281832b057216540dc81b5068e02040cb8046825304b407081ed141207ac53481ef138e07a456580dd0b5a0f240ef83c30b4e089c0948327063e0c8c5888b8f16f21db40a48bd7038e118c2b8816308f6101c3ab8b010d2e2f0c2a785011615058e0f68a0903d629a40f48acb03be199c340867d179e2c042a484fd063104b607081e9159603740f583c30b62169c1e687510e961d3461e8bd7038e2c04667862b16a104a6070824b044e04a40f68a0903d629a40f789c703d22b2c06e85ad0792077c1e185a7079a0ecc890817b009a459c0b1916b05fa2f0c0f08b110052082c5e7812d08f6107c58085dd0bf2153c06f824d17ae07d4231861d01ce2d1c034829683c303841258227025207bc4e380dd0eda07842318bd6849707a456581eb07220e240e38149171d089e0f580e114d207a456583c30b4e0d7c1b38b7907062c020f0c1ed141207ac53481ef138e07a456585ad03be0ecc890916722d6058c5e18757025a2f3c2a484fd02020ae40db814682c7459c0268501060d04b6333867b1602153c391412983de271c15f82c316221db45eb40e181ba07bc0f481df03d613cc070815f06b626c409485890b26163427e84f90a02140c5718ae515ae2bac09681cd038e058c0f08221057e0b0c550835915d107862d681e9064e0c8c5508ab30d021d5a0b1c5ad079207a446b88c90e721a5c20386670cf6058a0e6c5ad0b3e0f241dd86ab035310744428406825b07a40f5837f070a2aec0a481c6825307a4070815f03de26c41ad84f301ba0f240ef81eb078604a45508029057e0c9c09681c703522ba43a88463039a0dfc55d814915d617840f0919501ce03fc3cc8ab322320bf436580510cce27120f0c327057e00a40f481eb07860f340348073032e287c0a582970f6a07d415a8050839b0c9c15f8029076607340268226835307bc0f489b103be18b43178adf019a2aac22b824b070230d40f0412d89e60c9c0f781e902be26c415f802906b6077c3a58385039a08841d9819711ae0134073858b0e7504a60f480e102be07bc4d884f301ba077c0f583c30b4e06a409683a9063e0cac1918abb15d62acc3b68ae908c605240e381290d2e1abc57285690e72) (ReplayFast.packedGroup 6 0x146c14fc42d08510a1625482dd211a0fcc55186db214a10b4127c10b0a3a06541ea424d893a127c73e424b8982089e24e820a84430a2c151827484371304105c47f108220fc835908103ef0f7459983ea83cf11240f2c42b084e146c21685e480eb079c03a40e38ab2038a0f0c8dd04f1077e0f88768839b07943c14089858602220e3c0f516c907165de89e8837b0a8447e41bb80422d0a0dcc00d161d039628180e4836f00743e041b5860a2eda0d4c57316b9067e2e58b3a833b07a45d9419b8cbe43aa0ccc65f16d505ee1558bf282db17541584111804204420b5c3771105035e01180d68263176c09841698b9a1a4a0b3c3a50b09058e2ed8ab8829714245b0414987321e6a0a3c55d16a904f634e85ea82731274097c88f097e1fda096c40d07b504a6119823504a2093c15340e3895e02fe2d484388113118c07180bf01110456250909c822713241f441118bb20c2c11a40e78786169c37c83ca81cb0cac36440e186de0f3a03ac45d00ea037e2ce86e10865037684787a10eb502a63048672814f106402c40a58e7e210a045c45108550226161864a810316b42d8873d00a3106c088404d897e29f2023c60d03ed010602081e903d6063c68e40418b5a0f240f781e903be07ac1e185a703da0374023804d02d6059c4ee899f00a228c43a882c308c6010404081c701ca0e141e5873b146a233c469910f0a860d748b58bbb0a761c8c09785030cce177420f8a32810301040f58047009a05ac0f781e902ce267c0288a3108c61d440b681df0786169c044808b0102175c44880a710bd0206023804d02d6059c044804103d607bc0f4899f00a228c4231875102da03742d683c903be0f0c2d385dd01021a5c39f83cb1b9228d42a1835d0c3a16742d28a1f22d644643918667083e28cc2f08325143a128c51140818bba022c0f581e903da27742d683c90786169c20e8a330656177c51380a50102029e2a18541146a04a45154081811602240f581ef03d2267c23182c30ea207b44ee88fb03be0f0c2d385a50b560a143ba8bbb0296039c32590830d2a029c51a847b0102071451181031455029e15e861b00fd02962d685b1004e108a045c1eb03de07a44cf88fb0b5a0f242e485d30baa174431a8633083a28840668a29146602a465f8cad1962328c2ef85e10d3a1d7a044c1eb03d207b44ee84f90a0628b40e68a32808307ac023804d02ce05ac0f48563145215940e383c30b4e18cc020835d06ae28d4511847b01031a1409e4041809a011c0b5816703d207ac2b281c70ac628a431c8a21070218cc0f689dd0ac228b40e68a33065607bc4cf80511462118c161816d01ba16b40ef85b121c617742ef85e1144e28741f68421014a01042be8da5046a0f948388d6c80a3011c026816702d607a40f580510aca158c0e3862d14510146023804d02d6059c045808903d207ac2d883cd199e020451a835d0a861d340f7899f03da277406e85ad0792077c42f88c70fde1c8c3338051144e00ac0538a330eda101c02f82fb18d9029e33381e903d616b42d38669096e28aa028c66703d207ac2d883cd199e020451a85dd03de267c0f689dd07920f0c0538359146628743358029057e01444e28a22811707a40f681eb13ba14042818a27014e28ca044c04d03d2011c0b5816703d616c41e68ccf010228d41ae874d03de267c0f689dd01ba077c2c5845708c228a4513862d0c62029c0e38a2114660e1415b832b110d013602380dd03de07a40ef81eb078616c42d383cd0762022c51289a9022a0224449832b009a162c231845708c22b345628ac10c5a18c42f681c7154e1c641c782b706ce221a026c047076202244498503065604540f481eb011628942a281ef135203740ef804d038e159442f859511aa0d1c8b080df0e760eac18380e1158200a41ac8a9a81bf011c1d880891126140c0ef81e903d6022c5128545022a01340e3856510be224446388d503de26a406e83c30b4e2b342eb80e50e761cd41e583a70d821c8c38c404d822a011c1d880891126140c0f481eb011628942a281df01be16541a381ef135204b4562804d0c5e2a9c15b80a90226038a026c1e9011604b45628115008e0ec404488930a0607ac512854503be037c2ca9161068e14ec41e832b03de26a42d685b10dde013418380e11582009c21083df087904b608a804707620224449850303d207ac0458a250a8a077c06f859522c20d1c19581ef135216b42d8862d0dde01341838ac101c2009c224842081c345841a382e081bf011c0f4808b0ac62b1431c8278814b1cfc2d6859f0786169c27284ed0cc603e43868129092d01362ee808b0dde07a45668047076202244498503065607ac512854503de26a406e80810bae1c64448888906ce01348b5814701be199c335861b0c3a2ab456180a5143d022608a81e90116011c0f580e1025a02242b08565159207340e3411583d2022c0f583c30b62169c1e687510e961d3456681c715a2333c08a847a825b07a404581eb144a011c1d885ad079213f427c8501158e2b2456081cd038e029c3778113025a107420f82cf0d5e19ec5568ab50e320d8407f832307161e02096c0a70dde07a456680e103de26a42ee85ff153600a4073804d112204ba089c1e903de26a40f58a250b62169c034807508722b0a053c5b1079a029a070c1e903de)) (q (ReplayFast.packedGroup 6 0xe4440790e887570eac7684389846e08ba1bdc4cf07a50c2e2dd837b0b661c1a124c5550779079e06f81e70492009465d831e8493092418542bf85560712124c0250492209c4118825214a1b7c15f88731d9d0afe649831e84930f74216824883cf037c18581e71dce39dc15f82dd1dca0d7c1ee8827214a0e22207c403060b2e5c1ed41e79da23b2406f830b03ce0c121f6c825108e0ebe1ee8357854212020f3c1f11ce604541ab8307097e079c76943898a3a0e0e13d897686ff10b4214851b09022c8441f862115dd0d5e3d9847f107e0dfc767433da1020dfc1ee430b8616327c10b886f063d097e12f805c863f1124215887d084d04562d7882502290c2e7568eab04363a141858eb502230aac088430b87123aaa0f3c0210b7616e4185873f033608cc35a84d50bea0cf420f411583ce0452187c1f107e6429411e8813074a0a1a15fc2dd06ba3b9214ec5af104a42740f3c51b061d05a62a885590851037e06f85bb0b7210fc0b4849b03ce112459e842b084e171c163829d07ea15cc15f824c853b16e414e42c7997612a464942bf90fa0f4c00484cd0929093615f824d1dcd0afe24e82be83cf3b742548e7482d3037c75481e7063e05a425c82c71d9216e4224842b084e45141fa85c7085a10442f9841307ba18fc31d881f053215dc834821d02ee20441d742c7887e16e465f8edf08922cf421583f50b8e0a7620885f307a615dc31d4169863e05a4163829d1dba112421584271de214dc2168ef90c1a2a8a14ec4790b720a741ab844909f610ac213842d07ba207c834889d07063a4430683b2870716e43ea4357995a0e0c74580f906ad0e0e656810d05ee0e0c207835787da10a421587d906ad103e244831301062dca1f6c53706ad0e0e189808316e10a7621f81f1211a16bc1f98aa30d762094852842d07b610a421384590a4e14bc2248cad07a613c414e8e8b03ee376411e8382853b43040f882f71022156c10f84ff071e08f411c829c858f10fc2dc8cbf1dee3b7c2248b3d08563bcc297853707a60b1c77d416987da103c76b8caf089210ac21385c7085a21f40b483dd0046376c40f8e8d047a41a44d3440f88fe20fc84083dd085a109c2248ec8853b0a7420787290ff910ce28d842887db3b7c77484490856109c28d842d068f1e3423e431f887e16e47628ca31d76112459e842b084e171c216887d07ba008c4118e8721320c7c25c84c307ea3af4208852f07a50c7e28d8ec11d86328c23e8ebd0a5e14dc1e98ec7058f0ef426689db0e26304a06fcea903ce037c18f8ed1049a0fb424d84a9058e12e426485bb08650b1e24d824d07da12a41638c93087e16ec73b8347105220bc419908b0d76430421e8e6b01f2125424b857309a22f9a21fc443086a109a21ec2f70d4a20443368299162607fa1a3c3eb087610ac29b8346858f07c42dd85af21960b1c25c84c9086739dc24a842181f239aa163cc930b760b1c1f5843b167a10ac21384351cee14bc1e98e6b01f2134424a43ed9dee12a473f43d58a3642c20d6c2f70fce228c408821f0d4a1a9c11c823b0d960e3c45281ad05390ea61f583998876202a1c6c403025d0c5e201828194320f6a06fc0df1da107de07c83e281bf0e341d4839901be0f5477281f709923a4407c83e31bba101411e83db062e207c13d906904ea0a6410e41f783ee1f9c44c88a305023a4407c83e31bba10148c043e3801a427a140ccb5197216ec17b88110d4a1a9c10f838f0d8a1cc411c82bd1dea1b9414e8673035a0b6c14043d587aa12e426483e3104a0f7473982dd06bd0f8e30687dd113221cc7358e7701f2248474043d583ee1f7444c88731ce50ece74685371d2d037e0f8908d0b5e2a8c36f90cb104a07dc25d83db098a0ffc1d5835d0ce632e465a854b01bd0eae16e8e7287333bcc77483ab0c1a3bec5a6842d07ba209c4118825073239fa1d5c3ab06b90ea61c483a887630f7440f882320d642641f584df08f90ea677982a7075220941ee835f07570b7473f43a98fba22644398e7e874f08f4409821d074b09ec578438d9d8a3b0c76083891d7a0e343068ec7169a10b41ee8827104620947388399a14a1b7c439438d86ba0b747384389897e082a153c1f1054d0e1629b8b4d0fb210aa163c2f703e616e42d783f30ab6432c860873107d60b1c40841f7a19620940fb431f863e3b0a1c1ca931ce906060cd82cf030206621c0c4b50b4212ca1bfc2dd2116182428e862111510d8e1ae835f07ba209c41190a50dbe185c0ff435f8c3218540ff83590ce50d760f8908d07e62a8c36f90a50ce618840ff435b90ea0fca1acc6df0fb50d5e770860d1db50c8e11f84031635079e0f38322868f3a043068e7a86573bac3068ee4864f3b442548e72864716ec19182e11d950c8e1918ea8864b18b43054323809e3b4476a8ecf060e423436f84e31ce50c7e2548e7085c31cfc15e41e785c23b440f38ec88633146c412830f972210a2170c30f049a1cfc15b852b05c20d3c2e382cf0442329c17686d3041612e40cc42b78b760adc214430f849a3aa402782a7060f3b543068ece860b082c2608e8885fb101417dc46907b50b862dd880904ed0b3e1488bdc858f10ec14c8642858710dc1e942bf895239da15ec537169a0ade21b8860856b142c1fa42b1884e10ac216851b173d0a9e84e8aa30543) (ReplayFast.packedGroup 6 0x12fc21d84b309aa183478c80f71e0d135621584d509cb3bf429e8f0a89ab03dc78f84e51e3906de78280f71e2d061620783e509aa0612024cba50b720aa402481b7178200fa26ac43509a9061620783e5030a171c216804f08a20794277840507b2207c412906b07d212e425f84b30b5e3d8c30685419eca3d9c05185f1033113be22881e5096637aa26ac45109a911ae07b8f7288cf0c341578461830e033a22ac231046a0cbc13844199fba12a4791440f86620f92182c49d06090f9605c8ec886ef103412388548523016456d805682ff16bc4348865104a1b6484584ef07b102e62a180b9010a10b414885c106ee103c7664085800e10a4213812308d603cc59f83c102fe02120a8c81f085641ac58a40b9830a02e41488435086e10b402783e506ee0544207cecb0a6e06b6215843b143505462e086670012001c2dd8ee3196203e429b8e8f085610ec2268761059e08841e982ed09e212ac0a88491097208cc30183eb1dde096c86581ad1d7d0dde216804f070e0ddc42643e58b823ab47588eaf01f2100c74283d9103e209483585af02260f9c3068eb50876139475b4291886a10b4148842b0876286c1c3c5c11d990dde41283070b5d0a4621684250a360a442e084b31cf221344119099090612fc2728e7e8523013c2e084b31cf239ec74080ed87ca213205cc0ed030a1704213843b0171048620187928173013c7658ecd169a100c18380b881db10a428d81850b8211e420780ed02421684003814f0a22054428b80fd0a7a05fc04c885716aa1a3a090c5a108f2109c21485750246001c090827b013205fc04282cf0a7d048628d804f0012001c2dc8121046e01741fe8305093e39e411f8be31ce104860fd87d70fba422c3268825108e21943e88e791cf6100c42686130bd103b60c285c10852109c091812101d9048e0038547012a024c1bb8460824307b423c8427085215d40c285c1000e16ec2dc846b01d62ce41e9809902d214b42aa80fd0246053409088570d1e107435e874505220bb2076c51b081e15d40278009000e03b459c841901320e1c02e827b07a608dc29581fb0fba422c42387d11cf61154740440f9cde3abc24f840e81db002400380ed08ce01620c2c5410a8603a42a3808b001210940c280c88a8f001c214817f012515062a1853b8b7603a425285410b8e03f429d81ed037210ac227885d04b106e621281b88a8701a40224541801203a425285c70a7607b408f814f0192113c12c453b8012001c2fb44a581d2001c21484a516cd14863e18a92821304243e78a928a3f1e8484590811722093a283c405175914068528a9289fb1014246c49d091913ee202849f091913e616e84a902120a6e14d83dc837300240dc44f3880a0a02252c55701250e86252870c837303a41d08579019102f605e81b8874300241d044ef95ea189a272c5c109c316e439f86a10145137e123822889b713041f544d988a2109c21a84d58b8216e41578221199e18fa265c4a10852146c240883f0f42422c127c00705ba093a1eac4c107a90b2e157827482cb059408540a18982028416544bb88760a0225ac75d02590e86074908501920e840ec42c38982100c23482c3105210b441b44b3893e0ac2258c4510561097621d825d1069128e24f8403091b0f6c8bf84688913100c84590810c0207ec426861f0bd111a626083e888c344cc047846088c7127c10d4085a2660214230c5570851117628284ae88b3024404a855f2265115e12c83d30882109a22ac60d10c910f65918670850b001400c8284884310ac21385730aa614fa20fc44704b10ef604887f101310dce19c841e86e307ac0f78090850b0dcc1b882850779104e59184e287cb183440e43bd87820dcc1b880f301210ece1b8894c87570b2c202845487231c4c379404585d60c9c022435f90660fa21aec40510690b0e21484270a3610ec24190af07c90a1604c84710121097e00485b912f20aac110823504f20e4c1764259886a0b0a119c48d099e10a421b81e681bf0db4899404581be011465382be83cf10ac41d8b6c8377168c2d484b682a71cfc38240e58af2075a022c0df03ce171c02280e51d5104ce306835c81cb03940a989210265054e00483ab0b72054c245850d0a1e10ac214842d0d0608dc42d41538b76124429b81339d9e0eac768830706b903961d5814b0b761244293852f0465011602285050a16134475483ab13fe141c2d485c70b7604cc5b880e5092e11e429b853904922e045c28ab1021e3a4c7488713076504ce02285050a16133c2688ea90756141c2d485a10b8e03942dd8497075604cc55885370a7215f41248b87170a1e2418883bf06a644cc5bb8a4f0dd2057c75240e593fe2dec003800904be096407989bd0056375a022c0451d5216ec07280f909b6054c5a081bb090a10a20ddc527092d054e1d585bb0509039627685730af610aa06ac15313fd011602284d90b8e17742dd8ea907560354072801703760a1625b8497046714dc21f824907a62e1465d8cb70e26330a0cfc3a103b903962dc864881ab0eac09980d501ca052e0b484b681cb1ac455889ff170e15c4072404589c2171c004819f008a03ec5c08489091a001c02785dd0b723aa41d58b7f156227fc2b380e504662dc411b810f0d063a4c2108e9106be0a12072c69702961ac45c18b8701ca))) (q (q (ReplayFast.packedGroup 6 0x3ec1ef800704ea09dc2a48299055e037c05c809101a23ecc7c2806703661d7c3c880b2810b13540be80a1051e09d415781cf0a92021400380df01323b2c216804f0b8602147d6902700ce1152050c4d50ae902760d9875f214e02743c8842d07c2028208bc9d9022d05f62ba82210012001c14781cf06e209d45a28189100e0d240be82af05da10ac21683bd04c610ec1068337172a01722bac0851fad1356076857509a9172e25485b585ba0d8a26ac1f509aa07c4042902b1f5a3d0c2d9c4a90b57019c52f90a70eca1f7421686db049d15d607680850aea04ce814902b1e8640bc091c4a905ba04ca050c0a10245169653882748b3b14f4215459580ce16520dcc5bb0b721b3c35940bd886e03e42dd8009037210ac22782590956124428580bc8b2b41e41d2806089b3019c3b540ed8b8a0f7c07684d907c911562018834814f08842e085c50b720024003825f055607b40f785ad014e11522c9c009000e08740598489846e06b6068805a81db013c2e280ed035a12247cc8591880616360338881106a20cc2c5c42d04560f9a244c5c10b8a3f620d6c0ed009e170404281ad09121614440817f1f59122602780850b76409c7d78b4d0a6e019c216842b214e10ec24d9073097212420d6c04f024206b42c288811f6e3e8411f8fb10c1a12244324585880620cc413857987ce2ccc42641ad8b8240c40278faf206e019c219417f969a14dc21681ac8243097c15589790776284a076c08501f615d4090843b0856109c0c4842d04ee09ec814804f0b8217140bf8fe701da3fb20bfc04f204e40bc306817e8243048481445758a7a15bc21541218b8204822b7c5bb0a8f14f42a34121809e409c090902e8aaf297c1854549800e10dc2148557013115060a4873f06a513be004804889ab0f7c1f284d507be00241f2840f08a20abc21b842b019e15e429f44d58b72119e228830d055e10ac3808642886718343b543d5847e07f21abc60d062f013c2d7430b847e1f743f3830983f60e9454a4303894221ca17dc78f06a5097e2dc800904be0aac149c235065e08c2105c4c12196211c1cc84da830b002422884670855028606880b4813b429c5999072810b021424f84b308760c5c04284b30876127c05085c3013a03dc0278185080a082c25f84b905f6045470990311aee40d4149860d206d027617d809d010a127c05085c31f22082c25c84bf0606013c08a43038c1a15ba17dc085096610ec24f8317014217142e19032853f429c424842d08661f4204ec463010b027421d808501420a7c20182fb093a061217dc5c508a239f214fc0850142170c2288e78836f100c24e82fa830b0f9c41788b321320d5a042c085013b109c21a8437085a10ac1818403036e028404e849d116502762e2857502b6170c23c84ef0aee14fc38081ce810b11e405085c5036e013c181840308760f9c14f80fd20d6435c201843b07ce20bc84c88292102027405085c5030a146c212848121621efc042849d097212fc7b18f650c1a0a4c7b341858b8a10a421683d7093a3d8c30681851ecd0a7e414908120d6056c07b8575093a435c1eb84d5053d0c0e05085c31e890a4e2e280070e7e066c15b8303061210942958293012a0264075830b226506de16181b68763043407e41b7814217142e1824b1eb9061614782b70c7209d2050c3d507be06141d88429036e146c050804f0fa221242a48002836f3c8c050c0a107be06141d88541036e07c4214851b0fa2132c42480031f0a019c2adc0f71f6502861d884270a82127c21d80a08a830ec41ef818503e206dc1ea857d00ce000c42484290a361204272c49d1e9106de1d881b70b820f7c0c284290a3620e420183d503e23e0407b8faf00ce000c42487d0836f17040f883b1084e10ec1ef8185036e019c3af906b07ce100c7a241b78762109c21481f1087617041ea81b708060f9c4198003012e432c414851b216216bc25f84d501ee3c6478e84890ab608fc78744d59e0e183427243d58762109c21d83d508510ec626a85c7085a0f7c0c2804f0762150424f87b3214e13042a4c06708d515061ef818509aa013c2e383b10a821f4c21685490b091626291860d2139161677f80f71e191506260810d07be061426a85c70762013c23c8f2d093a1e74050843b085603f4795853d0c1a3cc21d8c04f085a0ec42a0849f07ba209c4118825214a000c36f80670b0a03dc7d988731f6116167c288731f0515061d8804f085a15f40338003104e0f7424e804f00ce000c42488330ed60ea425c84bf1ec63d943068f670a821cfc21282b68afb3c0407b8f108aeb3c2407b8f1a876310b426083b1093e127408684c1009e11e407e8f630aea10ec215851b0a7a120c2c88f668aeb42c41f5851b20d610ac86b860d1ece0adc31c803c8ae3100c2b6c49f05f5156e2dc800904be0aac180823489ab13542e0842d07be06142b6855a8adf3e4c6828f950442066c3c481808ab7100c027889501ee3d142ad8fae8adb100c027842d09821ecc2b58f5b0ada136c21d842b0a3614f424185911ec115b62dd882f20d6426486b84830c1a146c7b08547085515ae08691068acf000c2b1c83310920ea22adc49f0a93019c853446b88d63e622a3c03d06a2236a277c5b90d6d13561ef8185009e10d421683d9106a207c412806720d616bc23483e907ce) (ReplayFast.packedGroup 6 0x3ec07c8f6a88d33d0c07c8f0088333d0c07d8f10881f3d142e08f4887430e842e0859485370d3c13c425f82b603f2124c15b0ad505f607290f502ce1c3a0a8c25f03c504ae0a885c3025505460a88f9c82e312743ce41518b823e7a095c5c51f85038e0ba851b09210216201846880df10c414d908e80d7432c1854001810a000407d806b00de3ec40328e5880df01ac000806f010a04ac0328e4d1c62170c2e28e571cb6100c2548281087610ac21385270a6e122c124843901c6397a095c00101f601bc0428f991e22170c2e28faf1f66100c2548281087610ac21385270a6e122c12484391f6e038e236817c80d7038c2e285c3009e021400185df104e395c8188f4500d640ca071c04f00de021472685df1fb217047ed84190ab501ae21888be8003176c07185e10b8616cc042840f00ca3d0c25480011f7606ac2018281087610ac213855300d5000620780e30bc2176c81484310002170c2d9812b204e40bc0a88046817306cc3b280550dba0d040b882790a3602e22edc5ed02b617842e185b30cce038c042840f0bb6416c2ef8f55070206ac2f845db8bda103c0ad85e10b66199c07180850862176c0f98381035617c41028f368be3065c25489128bb717842e185b301c6177c2ed45ed8b66038c04284011e8612a481484310bcb013c85345e180de038c7eb41178366045a2efc0030b09176e7a984a9214d16d60338e448b6701bc071902b0b8a3f5a0c4c8750b090546201827b00e209dc426818902a116362c68fe90b8641722c6c5c50b823f9a2c1cf570b8a3c9a2bcc81500fd135681885c1207112267bf80f71f59076672a80f91c6d0306060830a835b160c0ec407d887621b2037c1f1035a15e42c680fb00fa1d24412876900ca01bc788407d8fba135403285911e8e07c43ad908121061a540048007086209fc41a8ba900fa07ec1fe84891bcd13563ee858d01f63c4426a8fb08b1b038c2d987dd0b1916ce0f88749104a1da47a1806f85ba01ba2c8c4a901b916367a184d5205101be254810b00de0f722bcc085035a39642e58e30881f02140718e548803390407d8e54835b07c420781ad01821614001806500c615e418584008af3038c00480fb00963b2a0d6c1ad081d0b86218827f00fd06b60f880e3035a40ac07d8fb31e9240e40328197086209fc4e141ad83e2038c04285c1204e40c407d843104fe06b47d7806513a906b62e081f10012001c78b8f5b05c20194218827f0fba420c41a81fb0d2a0ff420281ac881f021420785790b82396a207c0e3010a030472a840f01f639022bcc0851cad0c0e44c87dd0605159e03285668aeb0b7481c446b893e1392207c085009e0c2c2c8857481c7038c2e185c1081e15e4235858c8b2b3b442778ff681bb01940f882dd01b9156e21890a688d7127c027846b00ca1d6c85387a10862423c81c82dd1fb511ae24f846b0ab60b741b185939f6203dc7c1455b8ab63e122c6c04f1e9212747a38f01086203dc2c990a68af3118c272821a881f02142078e311c9a39642da8e5a88033e842778e9a81c715e42c68595093e10042d9406b81c610e4236847114e601ac4e445b3809e16ca1d0c3a11d99175e21890a88b6740c47c0843101ee429c0328fae8b2b3d1402785948b57019400145959e02161407b80030b270194788458d88c60b0c7a24579810a38c424f8e570803100c20045759c9e13bc71344d584fe14721d0c4ef1fe506ae0d5836d11e108162dc8009040904ae2e285bb0a7a2c341a88429051a0e8202bc057025601720f1c5b90012078a025c30d055e114402544bb9e4213bc737425d84ba22f222ac2d1199d103e24f849d1c69100625d84b287cb429c0018327885a212443b8428840b0aac13a820504610b861668e3285b712745df42cd80ca1da20d6c2371bd206b403e4233846e2f8a0f1c2ab12f209d411882cd052d05f63898bec824320b41f340ed8a6e10aa060c403219620942bc40b988560a6421d80608123165403381b30876420c83c842b0f7a09ec28d8277068205d2042c08501da0244147854901f6073c06f80a1000e026421685c3009e02e47668327080621341408825087616bc2158537060d02e6147854901f6073c06f82750172001c04c842d05320dc42e1804f01f216ec2dc80c1024205f425483dd214e207c03390691ed608748328811046e0bc47da820d04661ae41d9833905d105f602780fb1e8a16447884121809e03ec7f985911f41030602780fb206616447d940a1851e09d42a480fb039e037c25382c9168a170c00384ef01d20304215853706a60efc1d9809d84de0832048c08501da024405c80a1024203ec02780f900d205f425481e31f323dcc033809d0b19078e254804f01f60b742d583631f6105f60278f2319ae3c44780806714be06cc2c6875f21061f743f383fd080210141ff87910f561ef46f38593053209d413c827b068207fc0fd805502ea0b6c10c81e30239048602780fb1e663e842d98fc6822f132408e40a187be0f9405082ca817303e407d85bb0b72002412f82ab02420eec1e4823505c20c42048c04f01f203ec0048007012209ec0508fdd1b063ecc7c2825f0b1a019c52f81b31fee0ff4202875f0fba1f9c70b87910f5607ec2c982370432045a059c7e720c902861ef800907ca103c22882af010e032a048c04f01f2)) (q (ReplayFast.packedGroup 6 0xf92127c34904ed0576754824f1c4d041e0ae8106896b42b423f448f8286046a06ac10d004e050c06a444180ca019c71541cd8a06073221ac49d21390c162918304883343048528308856f127c14e40fd8ba603f430b8009063e112415b8d72881f127c1d7440180ce06cc1c3876487f7019c0d985ff0ec902fe6c380be878b3ed407b8f868007205c40880ab00050e7e29e84c3085210b43d943878f5a04721bfd1011fbd0cf63938fa880df0114003806500dd097e23c825e85c3013c31642b7893e0fea14acf8901ee3eda037c06f0f4e15e2114c40d048604b43aa822884ab16fc880865b207d03f602280fc81df222c12a821301de0842104c55d08710816093828f06e1079619c8b5e82eb07cc26c40fd8b7e00242478bd4817f049c72e40a7817e13a2022c00101fa3d0400080fd014e011407b8faa808b000402280fd1ef9029e07e804500023df46b780f92036127c053866f203a199c2e1838105d6407c7ea82dd067a01bc41f81e50c420fb472987d108fe40943ee889909960dfc28d84b90a3a19cc3388435086e13e415b827b0d7e050489f8afd0be61462053c00101fa407c00080fd008a3df407c901b0bba05d42e386671faa013c25980a708a23fbc2ab8ec882eb000407e80451efa03e480d84b303c6019c0ba41e388a23b220bac5dd000203f40228f7d01f2406c2e284b300f60e0424f815b02ea394c0d58197086215e45428a790c3a119421c855d150d05d600080fd008a3df407c901b093e013c00381cf051e152406f8099085a429a084cfe30b86411207ec0fd0c2d041613d8b0c81fb19a407e81090209054624f84b481fb127c2bf80fc8257065c1704105808a33e42ef40fd8c2e041407e410981f2192a082c49f0b7211241fd40fd808a17d42d940a1a10202460278864808b02440f980450b8a042407e810d000204147a09021095202840ba81851dad028604881f3000203f40848105008a407c7a085c5204212a42eb8e5302ea02847644045821201143174109808a17d40048d3b063d038e17b8f4a817b3b2c07d8e9a8173103441a4091812202f42fa8630812302f4048804f01f6011400085bb0b7200247e48f971e4234e430d869f1d4e10ec223844102ea019c0d98061052a420c3af80b905321ef43d5810104f204641a084b901c502f610280bd01220114084812b09de3aa2095c12b0952013c07d804502ea3e62095c39f009e03ec02285dd0b8217840954109817a024402780fb008a16e40048ccd1e1a17c425d40bd840a01140008d3d02a1027e4de809f15610246048804501fa02f42fa8fca817b081402280fd1fad024607e80011ffa03f40008045040a3f8a022c1f5017a078c0848091041212a406e861b00890826048810903c6056c08682091ce5011633380448123078c08480910c2d04260f1815b017a199c0fa800101063d0425480dd070e394c0338ec909de14ec7f78e0f047a050c0844387895207c400080dd214e1da43ad8e53085a1f743d0824e83c702f407e841903c60004334810483c712a416e81f10ed21d6c83c90a70fba1e84216810b049e01e420041059f5603ec80d40bd8c6a04340f18105017a0e1c0f8830b0cd21da21c3c15b04120e1c76840bd820a078c10b855b0c6a056c0f881f5000240842b78f411ade19bc764872f0ed208fc0328e53017a383c1d0c40d045102f605e84a4820b078c31a81f100ce1da4185810483c70e8420781e30bba07d41cf83c483c7103c31a81f101223ccc66a81e2881f07d40008fef1ade05421d0c63507420416207809180ce07c40488175020a02e2337d0210b82407226fc40d09bd19b61728857129919a6004831f0892025c215455b8ab618d20f1c1e3026118d631a80011f5634742ef463581fa18d407d864b801235cc18f463581f6000480d463180023fba2bfc1f10afd18be0008fd48c1307c43b545ed809e000a2a6c53d08510c2611f8308874b0e940fd40fd8bda03f422482b081fb127c2f680fd0012338c18f40758a9a01d22f6c0fd0002407a2b7c0011fde40847ea85c10616407208ac27f00ca15e207ec609093e0454158860d021a112424f82b108f2000407e856f204915e621881970af20f7208ac115001217b447d831e8c5b10c403190a68bdb182408a85ed0b5d045608a860882eb019c0d98765214e1b742168429084e146c21d8175028a0182315c3790e0d0a9e24f8326822b127c0278115054d188624f83ed1132138a153c001204217141538fd48c3716e400485f6864f019c4408327214d0f162dc80091aaa0f1475c46098c12185e0048cd5063d15fe001857e808b0114713461580ce20d2309c0671d9118260008f408bff1b740ba45fd87fa20da2bfc5b9001215fa20fc42b083e10a22fbc44b0c521a7a2fac00908920c7c21385a70b6207ac0f784a7087117c60f1869e8aff2124413857e8bdb127c2dc8009104a211c2bfc87107b504c62158131084d0e7e2dc800902a211241e6839f0c8d08260048453061a082415780cf072e15fa2f0c5b90012352434f844b1d66078e21d88630389029e000815103c616c40538d9c852b16e400482948bbf002418f4131884a2e2c33781308bb709fc3d8429582d20a521e2c3c5089619d22d9cfd701f23dca2cac4a1090115ae7c280f92055156e0ad83b0891716ec0be44898912) (q (ReplayFast.packedGroup 6 0x2e8c64087b1194d035669d827b009e025c0a9408d8106109404b85b10b4e1ddc13d842d011a035462a804f0016009469d8153a0f6204c6aa40d581aa013c04b827b18aa054c0278b0882a70d7469e40d598aa013c04b80d50a7a20d40278097080a36642198da481ab025c06a815282bb013c1fd40d5855603520a9cd5b01cf101429640d5878616c41e683bb04f2150422b4083809e07a40f58041031a09cc2d885a70eee09ec216842b0876151c046808b010631446218c4f00ce112429d855118ce41e416e8c46810710b40f481eb031a002c045842b089210ec02083c90b620f341dd815d01061544667827102c200842ea863d045e039c0a980d50621054e1e184d8810710ec09f808281ab197c0a940838b5a169c25b83c907860b9c6ad8d3d1b3a336c01080830952035467e415d809e04fc69e8d2102ba32b22a8c3c307762d6c1a945478b62169c3bb83c3079a0a5a0b0c3cd079209ac2d885ad083607a40f585150aa2151c42a8a9d14762c740b08d168aa3350c3e28d628a8f091c1218d388a77317c50d8c568a63013c3d8452d809e20d2291c04f0ed1145637d8c5f080a3652285c51b06820102148c1ef03da0a42094c5c30251132e2019180873b142c288849486e714241b941f98b8607e20ebc39d0276075a130d0d5079d04d600a813484230a241308210874314c41218d4d074112962e685be84bb0ab412e41e782d2079a242c5d10c7d11ae011831e88bb11744508f3688bb12a424f900c88af190c320841f8b92333a0d6c0c7035a032a116c01d045910463be823d0e8e00d21f6c65d092d0f162de8429092e12642ac81e78a0a079a1d7c551090a11721cfc3390c0d0dfe58b83d88667018c73941f38a8e16720f8c1f10bb505460f98150850b007c14242bd8cc60af2193c5d50c9106d63b781b486070034074801300b50ade44c8872854f0a9c29a841e856b145415a4177882205da153c41f0a5a115a101ca7704050a761558bb0852b1134215407b80f618f212ec2a305d9095614789768137174c04d42498b720abc22882750c7e109c16888a684670044102421b8a1a1a3a024c01d009105b659983d881df170c077415d80ce2c22094c267001e084a05fc7eb107d026e00f85f68007000c04d8295078a03f426584bf0afa127c05f4127897e02fe12e84b280df432c2c5404d882e2cda001c04f000605b40ae84b30876127c094806f017e011409383330099057609480bf008a000c0938333000e3d2c25f8205075d04a6094812708c622042ea8045000602fc0b684630ec6127c1f687dd024e16fc895821b097e1ecc216843108520574381803e84370dfc18182548253011400181271e4604a4291846a825302fc0228003024e0ccc7a584bf02da00241f6829d0f2e1f7430c81fb0baa08ca05fc0fd01363d0424f812702da011400380bf00de04a425240bf82da03f47a08003093e0fb402281271faa0c0c2919020809b013405f4127809e0a9c10d8127043612cc24f83270e49049e001849f096610ec022812714fa019c25f8b4b0a75086e00182a71e660adc235821b008a001c12482051c6109260f9824908060e7a10dc003056e11ac79181f304362d6c73985571e890ade0f9816d008a001c2eb8e31040a07cc21a8881043639ca153c0fd1e82127c0b68045054e07d403782b6854f03f47a08fef054e086c764453b88a23b4a1cfcb5b1e8905b61cf816c88c72124413840e875f159c718439f852a0e7a0afcbcd1502057c570439f9e8e127c259843b009a40ea0b6c0fd203d04a600184b3008a03f40048007040a06f464180ef00f617544bc816d177204a2161cb5b1ec9097621d8a7c8493019412e421b80120abc2288275084e032c0438b5684172124413849d075d026e04d84630136092400180450416086c16187e7093a3d1406c8f4b073e3ccc2e7881b1e910e7e4088299007a2d6c7d9409b8006026c07e82491e82000c7d5839f2045148e32d90f889df013c2d542b79ade13ba14ac003013701145a540038136000c14a80031e9a127c07e821b204908d635f86068007026c11a8003009e0adc306859289973eac07b8f7c894b081471c42df8a0a1ae211ac003093e086c24f804f01fa0fb42d781718c1a407a001c09b009e15f47a3810d0c1a05c47a583f3046a061479980031ce505c604d804f0a7615f4260860d05be3d1439381711e9108d62ea8009046a1924155827904620d343fa40038ece430400143498e4e3d2214fc4bf08fd049e24f8875053d026e2b781270136056c02782491b1a3fec7c48f4d093e0a9c25983491daa10ec72f828107fa101470d8b370ab510d64138849075d049e04d80fd2049026e2b7809b0c1a132c291815b009e049c24f87d1107e2124840888107b60f74202842d0b563b3c70a84a51cb1049e3068f468137132c291804f013610d4027804519aa3c8c2d782cd024e38c221ac523009e026c2918f33086a423486b83f31e92426483490a5008612fc1848f4b0e4e3d122b7c15b0469156e00480e9094a096422781d301911526027843481df173c07744ef9ca6049c7ea43918c1a0e4211ac00912f20aac2ea827909de08d2265c4cb0a7703f47a044ef87260d4a26cc3bb06a5132e24f804f01fa162480f43e5893e0f92153c1f3054d12ee184903482bb0574768434980ca) (ReplayFast.packedGroup 6 0x1564236808080ab11c402a42c78a2e0cfc20342bf8d562032153c369072a01a2137c59d007a14f41aa425d85ee132408d425b9e42090c79442598806383a12bc23f1bc90896206893283f33ddc7bd84bf1ef107be202841083af075c0ed41ed8fa63fa42548f2683d715d47a341e9893a391201bc39b006d000600085be83cf4194869811c83bf095c12d80688393385c16e8de6838b10fc29580808383090c3764029805209720dfc02903cd060601483c482f300a42354177805205da0b7c029054d03be01480ee82c700a415f4131805204c20a2c029070904d60148258820300a40c040ff80520c7a07ac02905e503c60148602817300a41124097805205e2049c0291769023601481c4806f00a401b4087805214a2040c02907a501a601482ec80c300a4330842b10761264226837a80ab021c07a405181420f72020c0f103822d8a016c663092100ae1af84da805300ac01481e903d60634020842500520b946b984b319a900ae046802980520204020842d0b62169c21c80930bca00ac6648c4f05de127c05c8d2f1a46349c2e0865d094900ae2d385b1008210e402a80290c520204216852d07fa10cc3d583f321da17941b88007000a03fc02880b900c2337c64985cd03660fdc016843b005602d2030c3fd0c5203fc0a1802d03660184163402d87fa03fc0f781e903da04644ca84b9005a0fe40b190fb0b9a04d2030c49b0c5201040df8cb107da173421283f680a30104216808100aa16c42d38439012600a431485e5093610cc3d58371000e03fc6238c4305de127c0d9806118ce316c080865d023212e424a40298102010402a842d005216b42cf85b10b4e10e4034809306e209bc00380510a2a05140ef85e5188e126c24f84a918b6025c6334145800e010421680290b5a167c66d8c571a7a05bc2f2849b093e025c6c840c9801e07e204bc7270cba13b424a4081812e020404581c88103032404b804100aa01a404983710b0e0202064c097008201540328067028a024c1b880c9188610ac0ef8604819305140208055019105be020842d01fe050c0ef84f91b39051639081c881931144064406181fe0d7436e816e808301042a68429084e1c8428d80970a6e10ec65380ff00c217b442483bb07860f241e687410fa23322030c15d028a01820b7c1b302de142c100421d89860a42100c1b3111a0fca020c04105ca10a404b851b1ae6109c10080ff052213042248cda8403031c3e8408d81f60232020c3bb07860d4c02082790532109c21d809701fe07bc0f481ed1a3a01846538ba30c5235546b788bd043a0ff4202823704010c5620188bc8127003418a8092819307bc0f480c9000a0dc218ac05506e10b9607d87c684df07ac0f784a684db0b74558422b881a088e03184310a59080602f8c54826b0f240f783cd03da09bc1368019001e0162092c49f0af1040e291830a81ff00a467c40d78982158a04fc77d07f5014603485ad0b620142014c589026a315406b8d6f0b5a169c2028029013e126c25b865d07b6207c413906b0bda025c215849908762af204fc02901ae35bc09a8c55080a335408185ed104e027c28384b91b06197424a402981ae16c409a85ad083635bc62a840519aa0f240f781eb0786169c0f68d73095e127c53989c9141e03fc0148b7b16320b9410084a7169201cc64040d7824a035c6b981ed03d2008c2c48137097217b44248b8d08fd04962c48629194e025c03381251a3904d609a859312ed04d60f781ed0446017c1fe81e9002a162409b84b9026a0bc42c982750532355418a8d6f0fd24192111c1ed03d200542c48137097204d4178800b001a164c13a82990446355418a8d6f0ef608ac327421d8aa208722c9c0150b2634ec00785890015164e1e183cd03ea015404982968b1303e4046409383de07ac00680928aff127c2f2457d80ce0bba27fc82f0d7613fa2a8c5230fcd02ce29180b286bf41ac0a941df8b5a16c41ef81de8523031c24141df88361a22092c1e903d60632081c1e903d60f0c1dd80970082063424b866306a5031e2f68848813f17b41af408389920352036c3e70bda20ca02ac42d0b62169c3bb805504f6020c036408d800635ca036cd3b03de09ec0f581ed00da31540ef87dd0bda14b42ad85e519aa07ec41388b5020600b44c940838012001c1488d3a80ab16c42d3877704f610b40f481eb07860f34041808d008206341398055002a2e6c0054055868207bc0f4809f000a003406381c90afa07241e483c3079a0eec64f8d1719e2333463d81b3032e015204fc00b20ea04942a8809f193e345c6a48067199a0bbe25485e4813f16b41e481ef03d20f0c2d3857d096e0bbc2bf8067199234bc16e84a9013d15fe6498cbb0a3a12a43ef408d810609ec2168097011a15f60f781ed0a5a0fec1fe908b0f92017a027c04f16510f9602783e4859b013c166435b809e0d6a05cc04f0171100602784008af3013c2eb456f809e18522b3c04f13dd156e02790788aaf013c52f4547809e2202023c04f008d150602788448a77013c3b544d9809e4272219c04f0ebd0fee027875a87e7013c841435d809e1d92173c04f07e509c6027908c82c3013c4344153809e435a030c04f00c10356027907280ab013c02a408d8b62169c3bb8d3a8107013c2d885a70eee09ec21681ef03d2020c0468c5501aa))))) (q (q (q (ReplayFast.packedGroup 6 0x3ba41e18f8e8237174c197873f09a61b4488e401f8176112407f8427085a03f40a280190046167404d801f09663db47468def00ce14b42f2840d08ea2d6c7c5401f8176174c22480ff085614cc01180fd028a109c2b1801f0cce2d6c32d86b70b7e1cc407e80ff028a006401284490b3a026c259811b1c0e0bdc0d8411b804a046c43383c31f49046e17b8199074208f42c6401f8176174c22480ff085614ac299802301fa0514213856301020ad4216859d01360394259801902360bdc0d8848f003e17f43d441b19bb610046fc411b804a4034433857d1f49007e0a185d305ee123c08d87a90532420431f83dd003e1394126419985ee269c3f286a68177112407f842b0a5614cc01180fd028a109c2b18081085a146c1ca8019004a16742e9809b017606641fa84b909a614240ee8b5b0cb606c42df41dd83ba07b40fe8f090a9e3c0a0fec1fd1e6e39dc17b840083fb0d1c10e8067049907b678a854f1e3507767ac854f1ec906c60fa86b704ae171c37b868f05ae07f41bd84b50fae1f748348825134e0f646f2840d1e7106660fa842d0ba60ff40bb851307b21adc12b88270dfa1bdc85285bf03fa20c42e340bb889203fc215852b084e008c07e81450a66158c21c8081003200942ce845b0ba6026c0f683f102ee144c0cc86b70dfa16fc05d81dd036218fa05dc4550c7e0a6405d86670f160b242c18eff09863cba0f6c44901fe10ac2958427004603f40a285330ac610e400c859d08b6174c1fa83c9003e115440d84490b3a03f407f84270046051421585330ac614ac21c85d307ea006404084d3004a026c05dc0bb03d911564538455078211621e4c44901fe10ac2958533004603f40a284270ac6020426984b9004a16742e9809b0c7e036c14c81490592073c0f6ceff0cae3cbc7938f2103da0f22164c78b1dfe195c79782c91e41158e2e985a908de11b405184e907e9157625480508aa3019c148454f893a1e3452e44ad848617a21cac5d30892276c01181450856109c0b48533095a0e542748b5b065d116e00280fe83a711242bb842a819f0cc404584510aa6116c06781d30a7d14a60338e2489ff0bdc26484ff1005131626282b88a4301140078ae68a2f044c17b8b75022d010e25f8317108e010a063c4bf0942031a28ac0fb0289121625f856287af101457c43738fba1f9c1d34077a19620942c583d68067091c2068a9f15221f9c3f0872f104a180401983d900ee17a2067c01b019d079e1bc82c4819b12140a4405581160cc4228830d055e061c13a80550199077e0ef8a36816717148b440b1881a2f12057c27512120b4422a843f052d02ae05581e7023a2df43d680af06b902ae055883307d602c405680b28157430443a80ab20c9066e39f819b16960dcc35a450d8b923f621e1c1b300ce050c1e1409f889a020201ac09f0069142e031835c88e714842ca445381f2061220dc41905cd030e06f85a301e500fe21580c3030e00fa1e3c3c7077e0a5c19f827687a7149c040401f803e06c209ec4090486193409e411b8236434c83243bb8c0e11cc20d43738cfe0dca100c067040102263338088872b11241e9432f8ba20e52188c32d06210b9614683ba8177004405d4259881a0962080c2210201071629981c48277005409d42d38bf60b4a108c00f0421024e1978092803f114c00f425381f6094a15bc50d05c906760da819c85271f7415b4031828600c2118c5d500120c9c155897704620a4c0498278805f41a43d5811b005e087a044c4a9083d01de03b861f0111140681184c1205907e60fc8501200a13048074501898613247fe447785ee40fa12dc013019d095e12b847704b513e62a98573010113963bf899b132a02c44cb437b9dfe3c141bd8de0896b37b47af837b1e5d0a961528316895f198424c406f8806159c0378316894b0abc13a80550195007e00f88b688d7166c235447f84ee1c2c2ae87b888ef08f41238f3888eb22ec784849f1f1911ae22686b686bf0d7c08942579bd2095c6f1438f8e960e3c2b482b8887b3f342018fc8883f13947a142d588ee0b5420f44258b860ed2208c2dd0ff608fc280889a87f3100c5d643f7886209fc3d783dc87a7174c1fa82e5084d0f362dc85bd0d210dfe201837f100504ee07c84d1029e04ea018c09f00610f2626184b5102d0f162ac8080878710cc3d58118860317641288301045d0816201888e81770a3c1028275008a02ec00542c985ee079a05dcb0d059e116405d82c9077a03cc2d19132876b198c461431186220ed417443bb85121e3c03442df8a1e0b7a063c0c708fd0e4630682710cee0e421d1c5b9084e10ac45385530c7605243a187010a7d0e6e3308497092a149c267808080a7064c0c6836d00a50e5e2188ba8806f0cb413c803704ed0e5639f80a30d6e195445343938726100c44b43938ffe3ee2176c7e322fe2ea20c8c18d05da06421c5c63f063e036a1c2c43d07b90dfe25c88cb07b50dee206824706fd05b6865882502da0f9a103c53d040d094e2dd853904a612621b8c443084d094e2dd8539037e125a030c429001219845a0806083bb0b2412941db83ba076c1b4c01522ed0c762f1831d21c500ee23a803b01e50d9e2b2838b0d361ce440786c886ab153c1b381a6867f0d4c1ca8274863f0e8c1e740938726024a179c34f00d10bb61cb81dc85cb) (ReplayFast.packedGroup 6 0x884228808b061a0abc66780cd0c81080e2e481eda03a07c4764402383da174c80d81ed0ba614dc0118203085210ac2de808b089a18dc09a84ab092214241e682d704ea09ec309855a8413019c2f240238a6e080c01182bc840714dc21585bd028718cc0a18704826f03e40a24087826e13b404340dd9caa40ac04480dd1e8507b60f681fd8032406a0f8c067020507b654c80450289077e2ea8fa083bb04f421941d78a460d5a0e9c34b03bd06c63d2815283530f6c0d2c5ed104d068e1018302833308dc11a418ba1320a7a0c3caf907de22aa0c0c43100a105de202813882e719840b94141828209720b9c5c3090d05be32e881882d71054328860a82d317048b4412d825a184454f41678b8a08ca0a1c4291076082209bc465078902ae17b80aa81c7038c7804107a17e087a07fc1d7026d03963308497037e12ba070c379034a10a206fc661073614bc24b409f8886027a06dc3b906a502fe2138429088602ea043c0870059029e2de83cd014e1a2a058c5530ab2124a056c1870855029e1ba83ca8137157c06f40338f1e038200fc0fb003d00c604081690735008e319842a803f14e40c0401982f2002e01784490856109c2a9845b01fa002c00c81630ba6026c01880b10046007c0538033178e05ac13b40a788f211741584033884e10b41e884b31ce23cec6f28f391e4207c41bb8e2f04f608841de401f889210ac2e980310162007c2138553005e11e429f80230e5a146c21680fd013600cc21f8221026a1adc4ed84d302ce1e3c1fa84e700d20ff428980bf093e107c32c8261065a1a3a019c02f089210ac2e980310162007c213855308f214fc011851b085a116c07e800b0032026c21c81a308de0fd431f80db09720a640cf8731154a139c05383d1058a09dc1a080330522018c72c8e5f0c1a163a019cecd1bae00cc75440a79da2062c72d4031805e112421580a70ba6109c0bb83f5097210b4552802f0ba611242158427014e05dc1fa84b90a36007c241909900621c9c81c8143208100c600f802f089210ac05385d3084e05dc1fa855308f21cb422d80fd001600640b180e509d206a423786530a1210e401880ff0b8212cc7a440a7805e029c224842b0a36109c2a9842d08b603f4005801902c6007c2e9809b0b3615cc29a843907ea00c41fe80bf093a02b41ec852d103e209c411882520d2429484c84830986041c1d383170237386c3068e14820f3ae4033833d1f4d02b67cc856f1d51029e224842b084e154c2e980ad014e12e41fa846d0871029e22d80fd0016006405684490856146c2138553085a00bc23c85d30136120c5528291107e4204083806300ca374c7498e8302e614d474781770e4e029c1fa410788b603f40058019089210ac2138553085a373c71e81731c761c9c21c846f01c902b622d80fd001600642e98449015a05bc4ed842b0a6a007c213872d044210b40b1802f08f2041c1fe83f5097214242698aa5004600c407f85c109663c22083c4490856146c213842d005e02fc24f8f00815b007c22484270e5a10fc215851b0aa610b422d80fd0016006401784790ba6026c29f84210aee041c1fa864301b60ff415686450bf2066405f849b093e1a3c142835304ee3c1c08d827b015902fe05f848083332e7c0cc849d1edd06665cf852d093a019c749418b80c60a420a8c7e7153d050e3068270823712cc785402f889200bc21540ad8c1a102a017c449084e10b4056801f0ba6026c01785730a6a0fd41fe83d9104a3eb42b7832b062d00be2248131015a00bc7f840ff8b7e181c332826b066a1a3a018c5c3046500be0bc80ad1efe1124018842702ee174c22483f50972109c21680ad0236209481483d907ba03fc81682f7005d03fe0568727011240aa017c0ad003e40bc30680ff003238440178152823702b400f902f06ae40a2018c0ad0062409a058c57708d5008e00f84490ba603942378022806302b407f80191c22174c22480ad026205e407f8019084e10b408d8553081a05cc40f882120d2193445c80b110ce15bc7d281430c7e036c3988151006239420a8c09b02f214d40cf80ad089204c4805801f20221834213851b01fa1bd41a0818b011e09da0a1c46f114e088421c411b9ef237bc7c5840d02e6207c834864d01632a7c3db84ac806305cc40f860f00c6034c058803104863cda083c5990ae6108c1fa40e5803e11242e9863f01b6074c18f40bb8a5e0f4a056c449084e007c07e84490ba602b41fa846d085614bc0bb82b70736008e01186b6815b007c22485d309ba135c266842b09f211bc1c54023863e0f3c31f83b9114d007e2e9844901fe10ac2958533004603f40a284270ac60204216859d0136006401280bb0236007c25c83f507fa05dc05684b301ca3db42b78e8c81cb041c2b78ebd1bb6039477141079f4a37e47dd80e585ee0e82056c0ad1f7e15bc77440ad815a03946fe856f1bbd0396072856f1d8a127c1148eee81cb3ea424f82291f8902b67bd8e951ee237c47c9806702a1007e22480ff084e10ac2958533004603f40a285630102046c05d85d3056a146c2ce809b01ca0e5400c8025003e06640568e950aa23dc2056c42d0b3a02b46fe8ddf00ce15fa056c143015a3b14751849f13e211f441f88490f42041c43a40ad82860f0c7d4849f08fa27c450a8849015a21d20ccce211f7e)) (q (ReplayFast.packedGroup 6 0xeb423f40db858a0a5c06d827881a7018c06941558722055402341d3812e03320e3c445038d028620180a0839b1014050c15320d60fa446680a0837f14e424b84990a0a13b42bd8794836306fc24c40d381a62bfc21941939f8e064c00581af9fc218347ed412f8806127c097419f871a3cba0cdc5470415064e0c98fd483330a84028402b862e211c26083990055064e0378fd883233dcc1f18e4c831f019c18a4189880a05b418b41799f9e171480b4157869e0aac0e9412b87fa04aa0a3c38706b9050655f8045046504ae17390c105ee269c0cc81b0824b12a40c040a181420f6a090c78507f50416160810480ff018c03f40e1828e0382053c5b9014d047632f819a82330c841b3411783ea002a082c45f063903ae1c786a281b3107c044849f2055031627782e6814b08e415c4087893e1362011c65f0e7e18ac011405b81fa406a017c029053601a2011c73f0cbe0294383855508f5002e02d81450046002c331802e80bb198c0a2802f82fe03aa005c00b004600bc7ea405b80ba008c005810500b50216009801a80ff034c204824306520fea02ec00b0046033402dc0851f35008e03f80230a7a15342ce80c50199008e03f80230016045c29b8145169a10ac41d8241000e002402280f90912113c7d5843b085a04fc50d8df51f5e03647da808702ae016c20b882f046e01743d68140822f008c0058fac80ff01fc0a280fb008a008c07e8fab02fe0ed47d7407f8016008c03f81051f5901fe066807f0046002c7208fad0406041e0318e9a80ff008c02a400b8016041403f40c586a200f458680c5011e063a082c54d086e14f42ce82cf06a21e1c01e40b787b20f741fe849b0a31025e2a68207011e2c3203fc0971f32025c0058055000601fc08283e316b63dac1258fb280ab00647d5400b819a025c0058f988037015400d80b6801703340054103a14a1612005c103012e002c082c0c11f5d002e095800a8207002c04b81031f56112c2594103812e0064789407f846a37d2005c0cd012e3904066800b012e3a6c06080631f5e17b41058fb30e4e12147da400b8206002c001859d0a7a01fc2238351007a067c0c9407f9d92394c03180030a9a10b42ce853d07e61a540838191032a041403f41078b2e16045f0400b8206025c0058faa8207025c06681791f55033601e8b0d03ce09ba05bc451094a0cc204bc479010901b6599806c810b021406680231fae025c0118e4d00ca02dc0c48fd881bb0c5c42390cb097e0ea2051c40502d9025e04280231fae3f5422584b31e4502160118ea9020e037408180231fae008c7ec80670006100c04b8dff07c63dcc26081b3094602142468517105220bc7ef86010f5a047408c81cd0bce17ac3228219024210ec051410780463aa406e80231fae019c0118875090a082c7ef87271fb9040e08180dd00463f647548e4d0806088c7ed410381ba008c7eb8e4d016f13bc2428fdf0e4e02dc7ee40eb8a1a000206ec02301a300647ea40b789de082a011c0dd019a008a04bc40501ce2ccc45e405b85ee132408340238046045c02d8125043e161410180671d99016e081805b204e07c4765405b822e040c06e802302b60ec4765823500ce3dfc29187dd08d20b3c11e809700b610ec213842d16b60bbc2b5405b88661e4403683fd00b5025e11b826903f609ec04b405b8012001c167805d00b6053406880eb00d202dc1a781ae822f0374081802302b605147a18ecb00ce148c21981f106e61eac8138e1107c63dfc08b81b301b21c9c245838120560bac044826c847b03e4708421f8832151c766410381ba040c066c12b019905960b285948207008c06e821f0982030413081031e8a3b3424f823c820709ac2a38ed301b21c9c0818ed084d720cc413820b09b610ec213842d07ba127c1a48f4a843f087c00180c1046a3e041f18e12843f000c11a826104d60f8c10f8dd684d73a247c385470e4e082c7c24261890a049c2a38e7284bb151c21a4257887e138211ec06704122ccc06a41038416151c2a140dd81ba040c11e825703b204340c24257828a395211ec10301ba008c0958e570832121412e8e5c82571724233411584ae395a081c02300ca0454081812b0406409a095c023022a08f403283f30d2a04ac7a14115822a008a114c2291c3104560328103022a098403285ed090a040c24f820b0af2135406c903a84c301942f6848508f23d2c7a38727083e15e212ec33108a20cba12bce5d0e4e396a093c49f024d066e2e8819a849b151c242423d8cc605142e48000846b10140b68372843f151c1058485043e08a63938e16843f2d6c71140dd8046037406081ed0406409c06081159cae3d1424f81152061080e29b8663169a10ac216843b0bca230406a41ed80ca019c716414f8fba1f9c25d40dd81ba0514092c045076903762ee8023029e1c9c06c80dd03da21d410584d510ea082c7a481251cb5053e0a78441029e080a08bd02d1efe0bdc08b42039e860fcc34a8e55025704ac814414f829e07b603280671c4d053e43a820b090a0b0c24f85e51cba10c481d40238032008a07fc14f01fd008e101846703da080c0118467043e184c10e421f9036408210ec5ed0415080e10185c9043a174418682af08a2022c1a5814904ea0a5c1688640843b0874081901c843b01940338e288407172410180cd887e) (ReplayFast.packedGroup 6 0x1ce03680731cce412482e905f080610c4111852d1dce01940258fbc80e7408481c903302fe02bc820406d80e601b425480851caa40a421883dd03ce065c4134085895206ea025c085009506ee72a9029008640ba036c4a9084a01b40b2d01f204a010c729406d884a12a4054816500d904a6007836880db170c12085c91d9e018c177853b00da10b408d80bf0192099c0948417051a08920b2c4a9008609041708ed48153091c72c8e5f014602a40b28dd080e701cc813901d000212a4092ce572062010c81b407380e6406c25483f90806209c140843b0856146c213842d1caa065c2ce8124832f13bc7d64073848201cc2548e531d920b8480f4073895205fc1fc8403104a0a0421d8795084e10ac0d58527085a12a421c81bb08da11c453989c9048e065c0398fb7008e3ec2123ce5906ae397a0f3c54d0b3a14f41a881e700790486032812120ed000633185370002050e0a1842a8483006c00780d0846b14bc14a40d1846a034211ece5d0576395a114c5bb046508961cf82e8840f41d473941df9cb6395c0db8e5483af075c81241d3897e089a0e4c36f11861072054c7130c1a02a404841c58b920eec43541b9875e08f425b41af8b9202ca0d2c007028902761e0836b0139067618b806f0146384a0ccc42708ae11bc32041919c1e04b480e40c5818a3eb20c6d02f0c1a40a2034c02900d1060682c860d20ad05e6146824e80d301a413a416f88ee3e120b2c2d7025105761258164824b40ac81781552051044e032835a80bf181c163805e81a3006c0c2907480d309e4144834d00d1005e0da8016806b3aa401a80d0808718340c04035806a3f5c0218113024a005c5ad8fcd02ba3f4c120838c82bb2d6c1ef843d0cce1cfc1b781790446392c0738257037210ec25c824114f90496005811382263f7c0d780dc8227010c1ef80170e4e064a057c60d00dd010e01a8fd70226005c0218fd1015e066c7cb41138016010a030c19909b10176031835a808700d47eb8fdd1fb606bc1038003093a06040158190806b00647ea805d035e00d433085d100c100d60d78113002e00d47ef865d0b7616f402184791fb63f7409585b31ee6081c1f18f23024a3932095c4c902560d7a089c01700861724030c5bf05ce094c2a38f98808700640c940359f8e005e01a80431d5205bc1558093031a09e401080171f320d047b98dff02ba151c202851b1066044c0308fde82df010c7eb80350126008400b8f731bfe2f4c1d54111904e20cc1bf4103999e191a073c1c5085210ac2268134811f019c073404384d6010c04781030cba05ba081c035011e199c0218bdf0206024c010811120523e0c27d8f46822300d40498021022218340c48034822340bc7c484fb1e99040e708811b00de384c06e8228811f010c01a808f02221e5421d84051432040a088c0350086023c5ef8093004206748159029205e04447a1419d833a069481c84fd1f0506960d28f8502223c020d2c4fd09f63d220ced04109fa3e22047ce171c2a023c28a87790236386c216871307061502047ce151c2e3844123849d03a6046c70d871307ee37444bb819d0556023c13c851b06821e7a0bbd0430c1a40ea0b7c25321f104462098506820710141ec842d0ef10336031806c815f03342a684370b3a14f4167803d06a211ec19d4043806a010c057810302de3eb2081c0af008600d46fa84051f62024c4bb802104f63dac08184c11f5e260c7db860d0549039e0318e40815f010c01a8e9b1bea085c0578fad080a01b40318e411f62077c00082ab012625e421f8fb704f2008430683531ed60d7c3c787891f6a18f4117866105a61ad2057cfb309fa05dc7b581111f69010e05780e7006a05bc6eb8ecb12ee09ec0818ecd13061c9c76a830700863b4a073c0351bae0694765889f0392039c71341c9806a1754049800100420c1c744854306be0acc76941a59da200d444f81a5060a04e40328ed51da6389c2ec8543220106960d28af8815f00d40e480af02df05bc2ea800104d902be01a824d0aae1f7405785d5055625dc4bc827904f60d4c0fd8789071102be2a3883307be260c112843b055602bc323424d849a1c9c2a385851c25093670c824d1c21072601a806700da0722142c06700d9072603383830392156a137c009028909b62ea82ab12f209e41a980af0f1e18f20b2ce9f00ca38aa0b1c749108e0592000c6630002051201ac163006a3f52043c2fb04f100d60438035031b03ec0c685390ef20674029403582c63d0401a80871d9240947d5901f04da05c47be426d80ce151c219889b0c1e138c810816f203a137c13641718042024a043c1631e8200d480d902502e209bc28d808684df058c01a9025203605c47a08429085a127c551426d9c1e09ae00b8092836319740d883ec811f023c2144093855625dc193829d012609e20c6c7790a7206744bb808f811e0632134c0630c1109860018eca848f000c70840358462058c01a8145203500d67ea8ec903a63eac0338261130640740ab8e0f04b2091c01a83fb0e8e3d02130c067043a4082125c0630b69055e2ea82ab02ae09e2112c22507cd040e08187ca81cf0194036c40500da039a121c567204d090624f8f20847b143c359423581f241f210fc0fb0a7203920f3c63903cd081e0c48dfe84070c5c24e83190a9107c62f6848483cf))) (q (q (ReplayFast.packedGroup 6 0x17242ea804f0136010c03580791ebe3d4c0e98f4e80f33d0c7a0840302723d2a035c00100d5010e00085d30ba217240218079015e41240608fe8815f127c00082b1086a114431b90a5006a08fc2d24079a0c6032482e40438b9212a403c804305ba0d8c82d84a905ba0d8c2e985c9209e12a416e83630ba217240939060808700042e4803500863f9a03cc4a90002174c2e88079006a02bc7f58fe3038213fc70085b30f9902be00080e080f312a406582dd01d9013e2e985d10b921754027800108ba01e479e8f371e6a3ce479f82db0316208a03cc5d50b9217442e9804f0002117403c9013203240341c6900280f3175402780011fe217542e9804f000211747f780010ba217242ea8079024e405203cc0010ba2175416d882321320a7c7fc404f815e02cc06280cd01c2013c16e84a900f203b611f847305421a0a03cc5cb05ba12a42e985c91cc2010c76c850b00c61b6c2f2855b00f2042a027c0e10b960b7425485d10b920c8c02181271cd23bbc027814e81c3010c01a40cd818a174c2e485d50326174c2e880cb0b92409a065c2dd09521044191904a818b40ac2e985d10b92031483180c9824e4142062c5d30ae24082059c5d30ba21724059806b9eba3d447b28f571e5a01ac10240b39e86174c2e885c9093a02cc792819f1e5102ce05985c90ba63d3c2e881d31ebd02ce2e88f4b047e174c0c384031e8102be2ea85c90ba2174c05780a98ba217242ea80a8815f11747fe8fc91ffe40148018f3505ba1b0418d82a1070902a67f88f331ff204bc7f9409d8002026e7f78ff11e663fe47f98ff705b6428c46c409984ea190416881988113006c228808b055e119c00987010c820b540654085828a0114042407f9e6a028c6f2406d80da3a640318e3e80db0194294405d86b21472021c49d096100ee72d8e5507ae3742000c03b02ce0002019c0032051000600c8043000200cc7188f411e9601747a1800303e22814199405d80023d1c0198e310086003c01d85c50cba021404d8f4d1e2218340894043800200cc01d8f471c623d046f38f4b08620e5c176881f097e04f47a181af1e8900ce01d85c506dd00be6fd85311d41007e0f68e468003006401d8001011200bc00f803b00021c9c0178033008602bc24f818d0189010e2e485c500da05e4034800f05c61b541328099038a181c070821a805f00ec0d78000803f406c24f81648003000400f8e532036127c054401f800200ec2e2805d003e003c04b804304220a34017401f800200ec2e2836f00ba196c0f9801f013a01fc8138127206901fe12c856d2052088c765405d807617141b7801f00fe003c04b8043042209ec14682e5005201a402e407f806602bc24f90271d9601fc70840af837601840938176806739540938e5c803f006c0458451061a0abc10881490331000601d85c504820004729901f1d92018c04281d6800300ec059801f048208d42e2836f000200cc057800f012e010c108827b051a00a402ec1990876032402e830700c60fcc18a869520623ebc218907680bb01740378ecc8193395c713818f1c8102be01d80b3003e02740ce811b019a0c1a04ece571c4e374472e8e4100ce077204dc36901f606fa04cc5c505c6099410740898cb61714461406d90fe05e4034404384c621e201dc0190076010c7a0828f04ee08cc10b8039012a170c0228275053200ec7a48f4508063d0c044848d025a3c041f18de6807308cc2e1828f04ee004401c806c808700ec0218f40810b14dc33181431531010e01d8f490076010c7a38085001e00ec23c8e3101120b840018206810b11e401d808905fa379a021c03b1e8e00ec0428042812f0844007827504ee06841538214810b3d0c7188431010a00047a640858c1a011c037827b01923d12021c03b1e8638c46f380a308620d5c09f8f4d087603b201dc019008608cc2e18045007602141f18097204240cc2518f84812f010c1478085007208cc0e78095007640aa042c03b008608cc14782750532170c042902080db0efc1d9809c8077010c1198045051e09d4008806d08f212841c0809707c600e40148263041a0b5c1968339066e11e41478275055e08841198045157e16e4114801108c612cc3b1844d0c72042c35a819509d6129c04c803b0a3204d204bc28f04ea0a6411984a10b8604a40c8406d808608cc022828f039e01b41f18039012a08cc2e1828f168a406c81380891efe132c03784ff09721404080818c812b01141298145067d00e61198045157e073c147801107660db41068039094d01b6021828f04ea0abc110843f039e08cc2e18045002203cc1de8095013610b41298097203606341214043803201b402180af02c6398a057c4a11ca602a680f82e103c612ca021c06d015e02a472d9039093e049c021903f05764102054c0a900da054410584b309de21d4228810682a312840f3804b0416018443a812580c60c1a054c06d015e12842ee8127047a02a2057c125015e01b40a88163a0aa127c25982e108a23b720a8c12500da15c48194129894212cc0db843b09e6384a092c06d094202bc2598125203e0b840f14125886a06dc277812503ce3eba057c06d08f2077c72940738942058a036c06d00e640ac2128e5b0b9205cc2e190212072410481f860d02560c5c0c48f85059a385c0948fb2810b40cc70b80a302a1) (ReplayFast.packedGroup 6 0x41941438e8907ce0bd40824023800a044a010c00503950046008826f012500460088eb8803b001405040118002045c01a400b8a76001602081e7001600440b88004802300740058017008200b41df81bd0042009c008828f039e0ef40618458800b00141b8800b000a11942378646800b01040028427085614ac21c40058016024c0058017000a17142e1843b003a01040148021004e00941558977009e09e413d8701085210b4011803b0a6200bc74e8e9f1cda128c741403b8042390c72481e909e5008e01080270016005c2e2801d008200a4011803d00ce17b4413803b1ca500f6010813f1c51008e00580170b8a007402080290042019429881210bda39dc1058e7c800b002c00b8041005a00f400282ab0baa008a01ec093001500760058017008200b412883b70042009c02482a9003a08cc01e822d05fe00fc0e381ac80af00647f7400b80820084013801b001600a403580348017010402b81e70042009c00d801900163ff475e82851f4901ae00c8041001600840a285370cc62d3406580450856230c216827b087604fc1bb8ffe80af010401080270036079c05a40418016010402b405f855625e4043804e8017008402f83730146006480f860d00320004005902480bf0004010802700bb006c01a404f802e25dc15582790172175403d817a804709443f98301045e0c4410940218042008c02780579ff618347fa404f8042010600b8033837a25dc155803304f2166c22680b9020500ce00b85d512ee0aac13c80b901021e3c1728301079d008e00080230032015c306805d006a0084183901f01820104027818d00660f8c7c184c100ea089c81d903909aa0dba027c001008210fc02b860d004600d400c901f018240c42e48021060e01740fb81691f0640e47a382351afa006480f84a900ea40ec1598661043e01147d880e50062037c03381a90a36013a020c00100ae183401180350032407c06090310b920084183805d1cb23d1c03183e5205205a40f59039095216447d8821f0f2a094c3bc843b088610b4140804100be1a0a02ec0210235015e02b806b0106000401180350042127c21a8419206d015e041806b003200841f2805700ba1c9c812812720850176010904080af01ac0008023006a128416e80850e92211c039810b105616542a285610a4a214c42887710b6e015c1aa81a70ce609f402e40858002008c01a806b05ba12843ee889905262a4c28e86730bde08e41b2877300ae0a0a041c021205e01ac0428001004600d40108ed50aae0c2c81b85c902d2020a042c0211f6e00848178001004600d4035802101f614e40d88083a082172c81e4075899202aa00ac0f9002a134407f405f87fa08dc02f406b80423d3202bc0211e9a008c010812507c900de0b580ba8047008400d804b061a0abc228890900d60d4c0e880ac8043008c00b8023037a00b412880930032055c0da85d512ee0aac5ef8005004209bc1478279060208bc05c832d0102084c38083a3085210ec21680371c42057470e80831bdd00de6f38dd7011e15fa016c1bd015100a613781410109008e0168075039e0214021878b00460c3405781e700da09dc146827900520ab414480190356031c007826301120be401b833700ae00540ea81f909d60e0422e8a17174e2b840af810f1ed102260e781ab015e16ec062817d070211740fc84eb02be3e8203ac0af005a01d42dc80450b8617140a28e0300320274007834b0e7e0204139802904c60834196811c80eb079c0648089003202bc371823316960214036831303f213ac021878b0b7e031c37f8703012e0844139807501020be42ee8339066e0e0422e8c11142e30545d38c0f0a060462064c089003202bc09b80430f160314119910100da031c00780970422005404e807504ce053433c40c79bca381c7028e0b018e3832062c04509ee37cc7038dd50336382a040c07b013100b6040802d0dfe1c0421586330b7e01140a280c481030784062402d815e00b458680190596020406580c91f41032e5ee827704ea14dc04a842b0c6e2a62064c0c900ce3ae2064c5ed1fde035c7f84081810202140624081815e02040068e02810300b45868bdd01ce168489980af059609d415183bd1eea07dc05983e2805b09ec05780c5028a198c29b826f034a14545a68085008a10ac41d870f086e0a2c15e8451089a020403a84ab006a1b5c348802d05ae0cdc19a81ff01e21f746f985571ba90316057801303ce3fc405ac0af1d723e840578f33093e0972059c0031fe102a607a807586960bca011c02304ed013e0d9849b05be082402782f107c2051a027c04f097a0352027c1b30866080406a8791098e01d405a40438b92010c81385d3009e010c05481170182413420c82e70c1a411a057c0010015010e027800100f2013c05780430ba2172406080b3214a430425d40b39092209c2078f5e815f010c02780010ba617442e48fe520a6045c20c818105cd010e2e485d3009e010c009901d000200d420c8849104e022e2078f408087013c02184bf0116100c10287f91052126c845860101520f5411f82d70bd61afc1e640a9809e026e00080788117013c00085c90116045c7ec408b8b92037481b860d206101e6009803480d7114412d404f8ba617540548fee80270abc18680890036114404580cf00261182021c5d30ba2)) (q (ReplayFast.packedGroup 6 0x360168825046a000c0578009000217240b4800d0cc2087c026852702da0ff400d803100b202fc04f8651078e10b48a7863f07ba0a6424d8047006608dc15f860a803700b400485c902d20034001816d07fa0acc0268661104a133c368802500861ae405b82f1085a0194213823706490036006801700060024007801b1bea02246eb401b8006005c004800f0046008402085c902d2006c0b785cb01c5006e001802100820bc403690a50b9205a400e8237007a41ac05780010276001c0a583c70036101c01b40239f62022476740218006002411a806d214a17240b4801d047608e401e906b002e02bc14c821904ea09e4484827b0de2026431e843b0c8a0fac1f384f5001e0ffc0ff835306fa00847d885471d9d0086017887b007a2274043808101060d842a580211b02131481f402186c21c4c3358d8b01d6410a00ec003074a011a00dc009085601f4014400f807a41ac3ca87790a7210ec21683eb00a212e424d80288013000c0008019002e00d4004853900a6407c81085cb1e8100260018001002e00d4007800900a9005e00180af00020b2c18682af0096114400d836b210a036a007c0191d91003600a8003801a005c010803f1ff60074010800f04a616ec00b824504923ae400c8fa11fde3fcc2a38002801f003c010800d002e00fc7fd801d0cba009c02c80bf078e1cb433681c90d1900767fb80850dbe3fd479984e31f8d003e01085390ef21e54216843b005a432c412800f07d612e40248029013e144428780b6801f005c02b400d801a00840078039003a08cc04b828d004614e43bc8069008a08d41db81da8047005c0068021003a08cc01c803a801b0084011800d04660076129801c801b017401180170042006400d80591d72016c2dd8253009e3fdc25585c1006612e40058067001a0e4c035404f802e008401f8ffb009e3fd202dc0170042008c02c80271fee00b402f8021002e00fc7fd805d009f048c79940278566168401f865d0956009c2df88c3006607940534023802e016c7d080170042013c7fb80190ef210b4011405f803240040518e08809f016c00b80210032197402985391f46013c6f9405b805a005c1668e4e80b308d409a80be8007000c0884053800606c2027c003011d013600180e48063000c0184049800602c2022c00300a5010e001839c807f000c0a2403980062812019c003092900a60018492804f000c32e84ab0d22142424a40258006149c2dd85b90b520292011c09300fe00b2010c021002e3fc2008ced91dda004475040218042005e00b802303ce00ca011c017003a0aac13c804f00be1bfc87c402180323fbc04e8ff700f63fe439380271fe50026033803e800f0f8c001c003008a002415980210002001c0868185006a002407d803f004601547da80750179008e004801900ce3b240088ece804308c4004802d01f63e842ab84531d71002602d8007008a00240118fd70042010c1b7902d000a0244813402180123f5c7a1902b01b20b740058093005e147c01080711ca9008e1188ff0801308c40008ff0800f000c01280f701f23eb4001802501f23d0c07e80290002000c01280f90012001c80d8fd7004600b4017803d0112076484581ef20d209841848e1102da409c07483fd009a01640d18135023e113c0e140298462009407c80b2804b00940018488804b009400c8f7c804b009412f8007005a00a47bc855701a23ae2014c009000e005c077802d059a011401382331c75009612f80071efe02240688e88803f127c030401d803a007c014805e803f007429080490b8601140fa803900de007c0848ee31c3e0094098808d157e10ec14c80d31cc9007e0378039003a01242e1801f00323b6200fc0390b861714819819b008a170c2e2801d009200e40379033093a3ee47e08025157e0874170801e80df00e42e285c32066007401c8521013a01242e1905b1dc6387c202822304aa399201cc0270b8a00e40fe9039003a17140248ed10a4201148108e171f660094206822b00ce2afc0378e34807302740fe401d803200740008fee803b00e400e80010b8a100c016845d00ed00e600e80010b8a3fdc2e1809d2011007600085c31fe600640008fef008a16ec00e400d801a3f2401c828f039e0254119400d814200347d140a58372037a050c0fb0a721de428a8f35036210b480390011fee12a459284e2801b019c75d80a1001a006a050c06701a23aea002c00508350276002820280c300140304093800a1572048c0050255023e00281cc80a300140284089800a05d2043c00521c102160028270810700143134081800a1892015c005005501ee00280dc80e70014134406f893e06a2036c00505cd01ae00282a480cb00140ac4047800a0a1a020c005030500fe0028608807b00140a9403b80da002a017c005012100b60028316802b0014187401182b6004400a805f1d71009e002806e802b000401a80150cba09140608ecc802b001411a8001006a004476a8ca9194a056c768871306ae02440b081532196422c45c9069074e375c013842d0852109c05f8af30a3610ec278801504f60e441f583e71d1207fc0fd8343068a131c1ff842f05b20292013c005000200d400880912116054c83483a71bae21ec76a8ed106ae432c3898ca5008e0554311827b04fa09fc28d82751c4e10ac14c81f70876) (q (ReplayFast.packedGroup 2 0xc00c800d000a01ec04e802b003e045478080071bcd00460048003003200347088ecb0182409c00880731ca900460048003022e001c7bf8075205a1c9c099400f80060054004809b00050036004901b005a2094423808a8013000c0008009002e00d2004c00d002e000c0048019001e03047d780890021) (ReplayFast.packedGroup 0 0x780090006000403c800900260044002801f1ce5001600580630022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33559 : (runProg 6 (evenMask 217) (s33559,get4 s33559 0) p33559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h34 h50 h51 h57 h69 h74 h85 h89 h98 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s33559 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3542,(R Z7600 u118 118),(R u1 Z13 1)⟩,⟨Z920,Z4992,Z920,Z920⟩,⟨(R u34 Z1820 34),Z5813,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2675,Z6799,Z2675,Z2675⟩⟩,⟨⟨Z284,Z3814,Z284,Z284⟩,⟨(R Z1116 u21 21),Z5172,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6058 u25 25) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R Z7052 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z472,Z4069,Z472,Z472⟩,⟨Z1395,Z5339,Z1395,Z1395⟩,⟨(R u48 Z2260 48),Z6266,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3147,(R (R (R Z7177 u25 25) u74 74) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z654,Z4669,Z654,Z654⟩,⟨(R u32 Z1574 32),Z5634,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),(R (R Z6521 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3357,(R (R Z7347 u25 25) u89 89),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R (R Z7702 u25 25) u89 89),(R u65 Z128 65)⟩,⟨(R (R Z962 u3 3) u51 51),Z5059,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1869,Z5859,Z1869,Z1869⟩,⟨Z2754,Z6867,Z2754,Z2754⟩⟩,⟨⟨Z303,Z3855,Z303,Z303⟩,⟨(R u85 Z1175 85),Z5203,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2146,Z6116,Z2146,Z2146⟩,⟨(R (R Z3020 u51 51) u57 57),Z7076,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z541,Z4229,Z541,Z541⟩,⟨(R u32 Z1420 32),Z5381,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2311,Z6314,Z2311,Z2311⟩,⟨Z3179,(R Z7202 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z688,Z4757,Z688,Z688⟩,⟨(R u96 Z1606 96),Z5681,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2477 112),Z6594,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3412,(R (R Z7412 u25 25) u89 89),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z177,Z3699,(R (R Z7731 u25 25) u89 89),Z177⟩,⟨Z996,Z5097,Z996,Z996⟩,⟨(R u101 Z2004 101),Z5956,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R Z6935 u25 25) u89 89),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z336,Z3874,Z336,Z336⟩,⟨(R u32 Z1219 32),Z5258,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2204,Z6164,Z2204,Z2204⟩,⟨Z3054,(R Z7102 u118 118),Z3054,Z3054⟩⟩,⟨⟨Z565,Z4401,Z565,Z565⟩,⟨Z1466,Z5436,Z1466,Z1466⟩,⟨(R u48 Z2349 48),Z6376,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u119 Z3252 119),(R (R (R Z7239 u25 25) u74 74) u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z742,Z4843,Z742,Z742⟩,⟨(R u96 Z1649 96),Z5707,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2550 113),Z6672,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3447,(R Z7474 u118 118),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z193,Z3763,(R Z7835 u118 118),Z193⟩,⟨Z1027,Z5138,Z1027,Z1027⟩,⟨(R u48 Z2048 48),Z6008,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2933 113),(R Z7004 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z375,Z3989,Z375,Z375⟩,⟨Z1333,Z5292,Z1333,Z1333⟩,⟨Z2231,(R Z6212 u74 74),Z2231,Z2231⟩,⟨Z3104,Z7144,Z3104,Z3104⟩⟩,⟨⟨Z622,Z4549,Z622,Z622⟩,⟨(R u32 Z1532 32),Z5548,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),Z6424,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3320,(R Z7282 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4911,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,Z5749,Z1770,Z1770⟩,⟨Z2646,(R Z6748 u74 74),Z2646,Z2646⟩,⟨Z3498,(R (R Z7521 u25 25) u89 89),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7612,(R u65 Z25 65)⟩,⟨Z926,Z5007,Z926,Z926⟩,⟨Z1828,Z5834,Z1828,Z1828⟩,⟨Z2679,(R Z6813 u118 118),Z2679,Z2679⟩⟩,⟨⟨Z290,Z3827,Z290,Z290⟩,⟨(R u85 Z1122 85),Z5178,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2113,Z6080,Z2113,Z2113⟩,⟨Z2992,(R (R Z7057 u25 25) u89 89),Z2992,Z2992⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4121,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1405,Z5359,Z1405,Z1405⟩,⟨(R u112 Z2274 112),(R Z6274 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3154,(R Z7185 u74 74),Z3154,Z3154⟩⟩,⟨⟨Z663,Z4705,Z663,Z663⟩,⟨(R u32 Z1578 32),Z5649,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2457 48),(R (R Z6528 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3375,(R (R Z7352 u25 25) u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z158,Z3642,(R (R (R Z7713 u25 25) u89 89) u118 118),Z158⟩,⟨Z971,Z5065,Z971,Z971⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5865,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z2759 u50 50),Z6892,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z310,Z3860,Z310,Z310⟩,⟨(R u85 Z1186 85),Z5225,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u34 Z2156 34),(R (R Z6127 u25 25) u89 89),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3026,(R (R Z7084 u25 25) u89 89),Z3026,Z3026⟩⟩,⟨⟨Z547,Z4309,Z547,Z547⟩,⟨(R u32 Z1431 32),Z5394,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2327,Z6328,Z2327,Z2327⟩,⟨(R Z3205 u118 118),(R Z7209 u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z697,Z4773,Z697,Z697⟩,⟨(R u32 Z1628 32),Z5692,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2481 112),Z6630,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3422,Z7421,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z181,Z3706,Z7779,Z181⟩,⟨Z1008,Z5105,Z1008,Z1008⟩,⟨(R u119 (R u101 Z2015 101) 119),(R Z5964 u74 74),(R u119 (R u101 Z2015 101) 119),(R u119 (R u101 Z2015 101) 119)⟩,⟨(R Z2862 u55 55),Z6943,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨(R Z348 u69 69),Z3879,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1235 96),Z5262,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2209,(R Z6174 u74 74),Z2209,Z2209⟩,⟨Z3077,(R (R Z7119 u25 25) u89 89),Z3077,Z3077⟩⟩,⟨⟨Z590,Z4421,Z590,Z590⟩,⟨(R u85 Z1500 85),Z5466,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2361 48),Z6390,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3264,(R (R (R Z7245 u25 25) u74 74) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z747,Z4861,Z747,Z747⟩,⟨(R u96 Z1653 96),Z5724,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6686 u118 118),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3456,Z7492,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z247,Z3769,Z247,Z247⟩,⟨Z1035,Z5143,Z1035,Z1035⟩,⟨(R u112 Z2064 112),Z6020,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,(R Z7029 u118 118),Z2958,Z2958⟩⟩,⟨⟨Z380,Z4005,Z380,Z380⟩,⟨(R (R Z1356 u74 74) u89 89),Z5303,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2238,(R Z6228 u74 74),Z2238,Z2238⟩,⟨Z3109,Z7156,Z3109,Z3109⟩⟩,⟨⟨Z633,Z4581,Z633,Z633⟩,⟨(R u96 Z1546 96),Z5581,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),Z6442,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3325,Z7294,Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4923,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5764,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6758 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3506,Z7549,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3615,Z7617,(R u65 Z67 65)⟩,⟨(R Z932 u81 81),Z5015,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1852,Z5840,Z1852,Z1852⟩,⟨Z2736,(R (R Z6832 u25 25) u89 89),Z2736,Z2736⟩⟩,⟨⟨(R Z294 u69 69),Z3831,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1129 85),Z5186,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2130 u97 97),Z6094,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2996,(R Z7063 u118 118),Z2996,Z2996⟩⟩,⟨⟨Z519,Z4157,Z519,Z519⟩,⟨(R Z1409 u89 89),Z5368,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2281 112),Z6286,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,(R (R (R Z7191 u25 25) u74 74) u89 89),Z3158,Z3158⟩⟩,⟨⟨(R Z669 u69 69),Z4729,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1582 32),Z5660,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2465 48),Z6574,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3384,(R Z7383 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3649,(R (R (R Z7718 u25 25) u89 89) u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z985 u81 81),Z5069,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u34 Z1943 34),Z5871,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u119 Z2823 119),(R (R (R Z6906 u25 25) u74 74) u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z320,Z3864,Z320,Z320⟩,⟨(R u119 Z1192 119),Z5240,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R Z2185 u74 74),Z6146,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3044,(R Z7090 u118 118),Z3044,Z3044⟩⟩,⟨⟨Z554,Z4353,Z554,Z554⟩,⟨(R u96 Z1445 96),Z5408,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2333,Z6340,Z2333,Z2333⟩,⟨Z3211,(R Z7214 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R Z723 u74 74),Z4779,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1636 32),Z5696,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2485 112),Z6642,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3433,(R (R (R Z7439 u25 25) u89 89) u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z185,Z3738,Z7784,Z185⟩,⟨Z1017,Z5122,Z1017,Z1017⟩,⟨(R u119 (R u101 Z2019 101) 119),Z5974,(R u119 (R u101 Z2019 101) 119),(R u119 (R u101 Z2019 101) 119)⟩,⟨(R u119 Z2872 119),Z6964,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z353,Z3883,Z353,Z353⟩,⟨(R u96 Z1242 96),Z5266,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2219,(R Z6182 u74 74),Z2219,Z2219⟩,⟨Z3086,(R (R Z7125 u25 25) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z611,Z4485,Z611,Z611⟩,⟨(R u85 Z1512 85),Z5508,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2375 112),Z6400,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7262 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z767,Z4866,Z767,Z767⟩,⟨(R u96 Z1657 96),Z5738,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z6720 u25 25) u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3463,Z7498,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z257,Z3793,Z257,Z257⟩,⟨Z1041,Z5147,Z1041,Z1041⟩,⟨(R u112 Z2071 112),(R Z6034 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7040 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z403,Z4025,Z403,Z403⟩,⟨Z1360,Z5309,Z1360,Z1360⟩,⟨Z2242,Z6238,Z2242,Z2242⟩,⟨(R Z3127 u57 57),(R Z7164 u118 118),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z4609,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1556 96),Z5591,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2411 48),(R (R Z6500 u25 25) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3331,Z7305,Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4930,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z5776,Z1800,Z1800⟩,⟨Z2665,Z6777,Z2665,Z2665⟩,⟨Z3515,(R (R Z7581 u25 25) u89 89),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3619,Z7630,(R u65 Z118 65)⟩,⟨Z941,Z5053,Z941,Z941⟩,⟨(R Z1865 u98 98),Z5852,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2744,(R (R Z6837 u25 25) u89 89),Z2744,Z2744⟩⟩,⟨⟨(R Z298 u69 69),Z3848,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1148,Z5194,Z1148,Z1148⟩,⟨(R Z2135 u97 97),Z6108,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3005,Z7069,Z3005,Z3005⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4197,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1413,Z5375,Z1413,Z1413⟩,⟨Z2292,Z6296,Z2292,Z2292⟩,⟨Z3166,(R (R Z7197 u74 74) u118 118),Z3166,Z3166⟩⟩,⟨⟨Z677,Z4741,Z677,Z677⟩,⟨(R u96 Z1602 96),Z5669,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2473 112),(R Z6582 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3394,(R (R Z7400 u25 25) u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z173,Z3660,(R (R (R Z7724 u25 25) u89 89) u118 118),Z173⟩,⟨Z990,Z5077,Z990,Z990⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z5934 u118 118),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u119 Z2833 119),Z6923,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z326 u3 3),Z3869,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1210 32),Z5252,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2189,(R Z6151 u118 118),Z2189,Z2189⟩,⟨Z3049,(R (R Z7096 u25 25) u89 89),Z3049,Z3049⟩⟩,⟨⟨Z561,Z4373,Z561,Z561⟩,⟨(R u96 Z1452 96),Z5414,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u101 Z2339 101),Z6350,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3234,(R Z7221 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z738,Z4816,Z738,Z738⟩,⟨(R u96 Z1645 96),Z5702,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2506 113),(R Z6656 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3439,Z7455,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z189,Z3759,Z7796,Z189⟩,⟨Z1022,Z5132,Z1022,Z1022⟩,⟨(R u48 Z2041 48),Z5996,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2921 113),(R (R (R Z6987 u25 25) u89 89) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z359,Z3973,Z359,Z359⟩,⟨Z1322,Z5274,Z1322,Z1322⟩,⟨Z2227,(R (R (R Z6192 u25 25) u74 74) u89 89),Z2227,Z2227⟩,⟨Z3099,Z7139,Z3099,Z3099⟩⟩,⟨⟨(R Z617 u74 74),Z4505,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1521 32),Z5537,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2385 112),(R (R Z6408 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7276 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z773,Z4900,Z773,Z773⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5744,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u113 Z2616 113),Z6739,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3491,(R (R Z7516 u25 25) u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z267,Z3809,Z267,Z267⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5158,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨Z2979,(R Z7047 u74 74),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),Z4045,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1381 u25 25),Z5335,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2249 48),(R (R Z6250 u25 25) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3135,Z7171,Z3135,Z3135⟩⟩,⟨⟨Z647,Z4633,Z647,Z647⟩,⟨(R u96 Z1560 96),Z5603,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2431 112),(R (R Z6512 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3339,Z7325,Z3339,Z3339⟩⟩,⟨⟨(R Z904 u2 2),Z4969,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R Z1815 u97 97),Z5787,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2671,Z6786,Z2671,Z2671⟩,⟨Z3534,(R (R Z7586 u25 25) u89 89),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3564,Z7602,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z921,Z4994,Z921,Z921⟩,⟨(R u34 Z1821 34),Z5815,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2676,(R (R Z6807 u25 25) u89 89),Z2676,Z2676⟩⟩,⟨⟨Z287,Z3816,Z287,Z287⟩,⟨(R Z1119 u21 21),Z5173,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6066,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2989,Z7053,Z2989,Z2989⟩⟩,⟨⟨Z475,Z4085,Z475,Z475⟩,⟨Z1396,Z5342,Z1396,Z1396⟩,⟨(R u48 Z2261 48),Z6268,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3150,(R Z7181 u74 74),Z3150,Z3150⟩⟩,⟨⟨Z656,Z4677,Z656,Z656⟩,⟨(R u32 Z1575 32),Z5635,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),(R (R Z6522 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3359,(R (R (R Z7348 u25 25) u89 89) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R (R Z7703 u25 25) u89 89),(R u65 Z129 65)⟩,⟨Z967,Z5060,Z967,Z967⟩,⟨(R Z1870 u98 98),Z5860,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2755 u50 50),Z6881,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z304,Z3856,Z304,Z304⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5211,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u34 Z2153 34),Z6118,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7080,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z542,Z4241,Z542,Z542⟩,⟨(R u32 Z1425 32),Z5389,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2314,Z6322,Z2314,Z2314⟩,⟨Z3181,(R (R (R Z7204 u25 25) u74 74) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z689,Z4758,Z689,Z689⟩,⟨(R u96 Z1607 96),Z5683,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2478 112),Z6596,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3417,Z7414,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z178,Z3701,(R (R Z7732 u25 25) u89 89),Z178⟩,⟨Z999,Z5101,Z999,Z999⟩,⟨(R u119 (R u101 Z2006 101) 119),Z5958,(R u119 (R u101 Z2006 101) 119),(R u119 (R u101 Z2006 101) 119)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6937,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z345,Z3875,Z345,Z345⟩,⟨(R u32 Z1221 32),Z5259,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2205,Z6166,Z2205,Z2205⟩,⟨Z3055,Z7104,Z3055,Z3055⟩⟩,⟨⟨Z567,Z4409,Z567,Z567⟩,⟨Z1476,Z5448,Z1476,Z1476⟩,⟨(R u48 Z2351 48),Z6378,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u119 Z3254 119),(R (R (R Z7241 u25 25) u74 74) u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z743,Z4846,Z743,Z743⟩,⟨(R u96 Z1650 96),Z5712,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2552 113),(R Z6678 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3452,Z7476,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3764,Z7840,(R u1 Z195 1)⟩,⟨Z1029,Z5140,Z1029,Z1029⟩,⟨(R u48 Z2050 48),(R Z6010 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),Z7006,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z377,Z3993,Z377,Z377⟩,⟨Z1348,Z5293,Z1348,Z1348⟩,⟨Z2235,(R (R Z6214 u74 74) u118 118),Z2235,Z2235⟩,⟨Z3105,Z7152,Z3105,Z3105⟩⟩,⟨⟨Z626,Z4553,Z626,Z626⟩,⟨(R u32 Z1533 32),Z5573,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2403 48),Z6426,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3321,(R (R Z7284 u74 74) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4915,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5751,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2647,(R Z6750 u74 74),Z2647,Z2647⟩,⟨Z3500,Z7532,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3589,(R Z7613 u118 118),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z927,Z5012,Z927,Z927⟩,⟨(R u34 Z1833 34),Z5836,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2680,Z6815,Z2680,Z2680⟩⟩,⟨⟨Z291,Z3828,Z291,Z291⟩,⟨(R u85 Z1124 85),Z5183,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2116,(R Z6084 u118 118),Z2116,Z2116⟩,⟨Z2993,Z7059,Z2993,Z2993⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4129,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1406,Z5360,Z1406,Z1406⟩,⟨(R u112 Z2275 112),(R Z6276 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3155 u117 117),(R Z7187 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z665 u69 69),Z4713,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1579 32),Z5652,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2458 48),(R (R Z6529 u25 25) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3378,Z7377,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z159,Z3644,(R (R Z7715 u25 25) u89 89),Z159⟩,⟨Z972,Z5066,Z972,Z972⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5868,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u119 Z2818 119),Z6894,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z314,Z3861,Z314,Z314⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5230,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2165,(R (R Z6128 u25 25) u89 89),Z2165,Z2165⟩,⟨Z3031,Z7086,Z3031,Z3031⟩⟩,⟨⟨Z548,Z4333,Z548,Z548⟩,⟨(R u32 Z1432 32),Z5395,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u101 Z2329 101),(R Z6330 u118 118),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R Z3206 u118 118),(R (R Z7210 u74 74) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z718 u74 74),Z4774,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1629 32),Z5693,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2482 112),Z6632,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3424,(R (R Z7435 u25 25) u89 89),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z182,Z3716,Z7780,Z182⟩,⟨Z1014,Z5110,Z1014,Z1014⟩,⟨(R u101 Z2016 101),Z5966,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R Z2864 u55 55),Z6946,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z349 u69 69),Z3880,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1236 96),Z5263,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2212,(R Z6176 u74 74),Z2212,Z2212⟩,⟨Z3078,(R (R Z7121 u25 25) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z591,Z4465,Z591,Z591⟩,⟨(R u85 Z1501 85),Z5480,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2362 48),Z6392,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7246 u25 25) u74 74) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z748,Z4862,Z748,Z748⟩,⟨(R u96 Z1654 96),Z5727,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2603 113),(R Z6688 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3458,Z7494,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z249,Z3771,Z249,Z249⟩,⟨Z1036,Z5144,Z1036,Z1036⟩,⟨(R u112 Z2065 112),Z6024,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,(R Z7037 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z391,Z4009,Z391,Z391⟩,⟨(R (R Z1357 u74 74) u89 89),Z5304,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2239,(R Z6230 u74 74),Z2239,Z2239⟩,⟨Z3115,Z7157,Z3115,Z3115⟩⟩,⟨⟨Z634,Z4585,Z634,Z634⟩,⟨(R u96 Z1547 96),Z5583,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),Z6444,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3326,(R (R Z7296 u25 25) u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4926,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5765,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6761 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3510,Z7550,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3616,Z7620,(R u65 Z115 65)⟩,⟨(R Z933 u81 81),Z5028,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1854,Z5841,Z1854,Z1854⟩,⟨Z2737,(R (R Z6833 u25 25) u89 89),Z2737,Z2737⟩⟩,⟨⟨(R Z295 u69 69),Z3832,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1133,Z5189,Z1133,Z1133⟩,⟨(R Z2131 u97 97),(R Z6102 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2997,Z7065,Z2997,Z2997⟩⟩,⟨⟨Z522,Z4161,Z522,Z522⟩,⟨(R Z1410 u89 89),Z5369,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2285 112),Z6288,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3163,(R Z7193 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R Z670 u69 69),Z4733,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1599 96),Z5662,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2466 48),Z6576,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3385,Z7386,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3651,(R (R Z7720 u25 25) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z986 u81 81),Z5070,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1948 u37 37),Z5872,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R u119 Z2830 119),(R Z6911 u74 74),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R Z321 u3 3),Z3865,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u119 Z1193 119),Z5242,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z2186 u74 74) u98 98),Z6148,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3046,Z7092,Z3046,Z3046⟩⟩,⟨⟨Z557,Z4361,Z557,Z557⟩,⟨(R u96 Z1446 96),Z5409,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u101 Z2335 101),Z6342,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3224,(R (R (R Z7216 u25 25) u74 74) u89 89),Z3224,Z3224⟩⟩,⟨⟨Z735,Z4789,Z735,Z735⟩,⟨(R u32 Z1642 32),Z5697,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2487 112),Z6648,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3434,(R (R Z7441 u25 25) u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z186,Z3741,Z7785,Z186⟩,⟨Z1018,Z5126,Z1018,Z1018⟩,⟨(R u119 Z2022 119),Z5978,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2873 119),(R (R Z6983 u25 25) u89 89),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z354,Z3884,Z354,Z354⟩,⟨(R u96 Z1245 96),Z5267,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2223,(R Z6184 u74 74),Z2223,Z2223⟩,⟨Z3087,(R (R Z7126 u25 25) u89 89),Z3087,Z3087⟩⟩,⟨⟨(R Z613 u74 74),Z4493,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R Z1515 u89 89),Z5511,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2376 112),(R (R Z6405 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7272 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z768,Z4867,Z768,Z768⟩,⟨(R u96 Z1658 96),Z5741,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6732,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3465,Z7499,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z261,Z3794,Z261,Z261⟩,⟨(R u85 Z1070 85),Z5150,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2073 112),(R Z6036 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7042 u25 25) u74 74) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z404,Z4033,Z404,Z404⟩,⟨Z1370,Z5311,Z1370,Z1370⟩,⟨(R u48 Z2243 48),Z6240,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3130 u57 57),(R Z7165 u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z4613,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1557 96),Z5592,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2428 112),(R (R Z6506 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3333,(R (R Z7309 u25 25) u89 89),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4932,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1809,Z5779,Z1809,Z1809⟩,⟨Z2666,Z6780,Z2666,Z2666⟩,⟨Z3527,(R (R Z7582 u25 25) u89 89),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3620,(R (R Z7698 u25 25) u89 89),(R u65 Z125 65)⟩,⟨(R Z958 u51 51),Z5056,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1866 u98 98),Z5855,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2748,(R (R Z6838 u25 25) u89 89),Z2748,Z2748⟩⟩,⟨⟨Z299,Z3849,Z299,Z299⟩,⟨(R (R Z1170 u21 21) u55 55),Z5197,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2136,Z6110,Z2136,Z2136⟩,⟨Z3006,(R (R Z7071 u25 25) u89 89),Z3006,Z3006⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4201,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5376,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,⟨Z3167,(R Z7199 u74 74),Z3167,Z3167⟩⟩,⟨⟨Z678,Z4743,Z678,Z678⟩,⟨(R u96 Z1603 96),Z5671,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2474 112),(R Z6584 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3395,Z7404,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z174,Z3672,(R (R (R Z7725 u25 25) u89 89) u118 118),Z174⟩,⟨Z991,Z5078,Z991,Z991⟩,⟨Z1977,Z5946,Z1977,Z1977⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6926,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z332,Z3870,Z332,Z332⟩,⟨(R u32 Z1215 32),Z5253,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2197,Z6158,Z2197,Z2197⟩,⟨Z3050,Z7098,Z3050,Z3050⟩⟩,⟨⟨Z562,Z4385,Z562,Z562⟩,⟨(R u96 Z1456 96),Z5415,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2340,(R (R Z6358 u25 25) u89 89),Z2340,Z2340⟩,⟨(R Z3235 u55 55),(R (R Z7222 u74 74) u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z739,Z4828,Z739,Z739⟩,⟨(R u96 Z1646 96),Z5704,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2508 113),Z6664,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3441,Z7468,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z190,Z3760,(R Z7818 u118 118),Z190⟩,⟨Z1023,Z5133,Z1023,Z1023⟩,⟨(R u48 Z2044 48),Z6002,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2924 113),(R (R Z6989 u25 25) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z365,Z3977,Z365,Z365⟩,⟨Z1325,Z5280,Z1325,Z1325⟩,⟨Z2228,(R Z6198 u74 74),Z2228,Z2228⟩,⟨Z3100,(R Z7140 u118 118),Z3100,Z3100⟩⟩,⟨⟨Z618,Z4509,Z618,Z618⟩,⟨(R u32 Z1522 32),Z5540,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2387 112),Z6414,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3317,(R (R Z7278 u74 74) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z774,Z4903,Z774,Z774⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5745,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u113 Z2617 113),Z6741,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3493,(R (R (R Z7517 u25 25) u89 89) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3810,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1095,Z5160,Z1095,Z1095⟩,⟨Z2084,Z6046,Z2084,Z2084⟩,⟨Z2984,(R (R Z7048 u74 74) u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),Z4049,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1383 u25 25),Z5336,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2254 48),(R (R Z6252 u25 25) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,Z7172,Z3141,Z3141⟩⟩,⟨⟨Z648,Z4641,Z648,Z648⟩,⟨(R u96 Z1561 96),Z5610,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6514 u25 25) u89 89) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3341,Z7330,Z3341,Z3341⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4971,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1817 u97 97),Z5788,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2672,Z6787,Z2672,Z2672⟩,⟨Z3536,(R (R Z7587 u25 25) u89 89),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3566,Z7603,(R u65 Z19 65)⟩,⟨Z922,Z5001,Z922,Z922⟩,⟨(R u34 Z1822 34),Z5816,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2677,Z6809,Z2677,Z2677⟩⟩,⟨⟨Z288,Z3817,Z288,Z288⟩,⟨(R Z1120 u21 21),Z5174,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z2110,Z6074,Z2110,Z2110⟩,⟨Z2990,Z7054,Z2990,Z2990⟩⟩,⟨⟨Z478,Z4109,Z478,Z478⟩,⟨Z1403,Z5353,Z1403,Z1403⟩,⟨(R u112 Z2269 112),Z6270,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3152 u117 117),(R Z7182 u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z657,Z4689,Z657,Z657⟩,⟨(R u32 Z1576 32),Z5636,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2437 112),(R (R Z6524 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3372,(R (R Z7350 u25 25) u89 89),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R (R Z7704 u25 25) u89 89),(R u65 Z130 65)⟩,⟨Z968,Z5062,Z968,Z968⟩,⟨(R u101 Z1899 101),Z5862,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2756 u50 50),Z6888,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z308,Z3858,Z308,Z308⟩,⟨(R u119 Z1181 119),Z5217,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u34 Z2154 34),(R (R Z6125 u25 25) u89 89),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7081,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z544,Z4245,Z544,Z544⟩,⟨(R u32 Z1426 32),Z5391,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2319 u37 37),Z6324,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3182,(R Z7206 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z694,Z4763,Z694,Z694⟩,⟨(R u96 Z1608 96),Z5684,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2479 112),Z6598,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3418,Z7416,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z179,Z3703,Z7776,Z179⟩,⟨Z1001,Z5103,Z1001,Z1001⟩,⟨(R u101 Z2007 101),Z5960,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2840,Z6939,Z2840,Z2840⟩⟩,⟨⟨Z346,Z3877,Z346,Z346⟩,⟨(R u96 Z1229 96),Z5260,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2206,(R Z6170 u74 74),Z2206,Z2206⟩,⟨Z3056,Z7105,Z3056,Z3056⟩⟩,⟨⟨Z573,Z4413,Z573,Z573⟩,⟨Z1482,Z5453,Z1482,Z1482⟩,⟨(R u48 Z2352 48),Z6380,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u119 Z3255 119),(R (R (R Z7242 u25 25) u74 74) u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z745,Z4848,Z745,Z745⟩,⟨(R u96 Z1651 96),Z5713,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2557 113),(R Z6680 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,Z7477,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3765,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1030,Z5141,Z1030,Z1030⟩,⟨(R u112 Z2058 112),(R Z6012 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2942 u89 89),Z7016,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z378,Z3997,Z378,Z378⟩,⟨(R (R Z1354 u74 74) u89 89),Z5298,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2236,(R (R Z6216 u74 74) u118 118),Z2236,Z2236⟩,⟨Z3107,(R Z7153 u118 118),Z3107,Z3107⟩⟩,⟨⟨Z627,Z4561,Z627,Z627⟩,⟨(R u32 Z1534 32),Z5574,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2404 48),(R Z6430 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3323,(R Z7290 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4916,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5752,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2648,(R Z6751 u74 74),Z2648,Z2648⟩,⟨Z3503,Z7537,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3613,Z7615,(R u65 Z62 65)⟩,⟨(R Z930 u81 81),Z5013,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u34 Z1834 34),Z5837,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2686 49),Z6816,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z292,Z3829,Z292,Z292⟩,⟨(R u85 Z1126 85),Z5184,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2122,Z6090,Z2122,Z2122⟩,⟨Z2994,Z7061,Z2994,Z2994⟩⟩,⟨⟨Z512,Z4137,Z512,Z512⟩,⟨(R Z1407 u89 89),Z5362,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2279 112),Z6282,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3156 u117 117),(R Z7188 u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z666 u69 69),Z4717,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1580 32),Z5657,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2461 48),(R (R Z6530 u25 25) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3380,Z7380,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z160,Z3645,(R (R Z7716 u25 25) u89 89),Z160⟩,⟨(R Z983 u81 81),Z5067,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1924,Z5869,Z1924,Z1924⟩,⟨(R u119 Z2821 119),Z6895,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z315,Z3862,Z315,Z315⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5236,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R Z2183 u98 98),Z6134,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3032,Z7088,Z3032,Z3032⟩⟩,⟨⟨Z550,Z4337,Z550,Z550⟩,⟨(R u96 Z1440 96),Z5404,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u101 Z2330 101),(R Z6332 u118 118),(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R Z3208 u118 118),(R Z7212 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z720 u74 74),Z4776,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1631 32),Z5694,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2483 112),(R Z6634 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3427,(R (R Z7437 u25 25) u89 89),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z183,Z3719,Z7781,Z183⟩,⟨Z1015,Z5116,Z1015,Z1015⟩,⟨(R u119 (R u101 Z2017 101) 119),Z5968,(R u119 (R u101 Z2017 101) 119),(R u119 (R u101 Z2017 101) 119)⟩,⟨(R Z2865 u55 55),(R (R Z6948 u25 25) u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z350 u69 69),Z3881,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1238 96),Z5264,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2217,(R Z6178 u74 74),Z2217,Z2217⟩,⟨Z3080,(R (R Z7122 u25 25) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z599,Z4473,Z599,Z599⟩,⟨(R u85 Z1506 85),Z5496,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2363 48),Z6396,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7247 u25 25) u74 74) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z749,Z4863,Z749,Z749⟩,⟨(R u96 Z1655 96),Z5732,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2604 113),Z6712,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,Z7495,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z251,Z3773,Z251,Z251⟩,⟨Z1037,Z5145,Z1037,Z1037⟩,⟨(R u112 Z2067 112),Z6026,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,(R Z7038 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z392,Z4017,Z392,Z392⟩,⟨(R (R Z1358 u74 74) u89 89),Z5305,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2240,Z6234,Z2240,Z2240⟩,⟨Z3119,(R Z7158 u118 118),Z3119,Z3119⟩⟩,⟨⟨Z638,Z4597,Z638,Z638⟩,⟨(R u96 Z1548 96),Z5585,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),Z6446,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3327,Z7300,Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4927,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1796,Z5772,Z1796,Z1796⟩,⟨Z2660,(R Z6762 u74 74),Z2660,Z2660⟩,⟨Z3512,Z7551,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3617,Z7621,(R u65 Z116 65)⟩,⟨(R Z934 u81 81),Z5029,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1863,Z5842,Z1863,Z1863⟩,⟨Z2742,(R (R (R Z6834 u25 25) u89 89) u118 118),Z2742,Z2742⟩⟩,⟨⟨(R Z296 u69 69),Z3842,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1138,Z5191,Z1138,Z1138⟩,⟨(R Z2133 u97 97),(R Z6104 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2998,Z7066,Z2998,Z2998⟩⟩,⟨⟨Z531,Z4173,Z531,Z531⟩,⟨Z1411,Z5370,Z1411,Z1411⟩,⟨(R u112 Z2286 112),Z6290,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3164,(R Z7195 u74 74),Z3164,Z3164⟩⟩,⟨⟨Z671,Z4734,Z671,Z671⟩,⟨(R u96 Z1600 96),Z5664,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2471 48),Z6578,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3392,Z7387,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3654,(R (R Z7721 u25 25) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z988 u81 81),Z5071,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u101 Z1954 101),Z5883,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u119 Z2831 119),(R Z6914 u74 74),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R Z322 u3 3),Z3866,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1203 32),Z5247,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6149 u118 118),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3047,Z7093,Z3047,Z3047⟩⟩,⟨⟨Z559,Z4365,Z559,Z559⟩,⟨(R u96 Z1450 96),Z5412,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u101 Z2336 101),Z6346,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R Z3232 u55 55),(R Z7218 u74 74),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z736,Z4793,Z736,Z736⟩,⟨(R u96 Z1643 96),Z5699,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u49 Z2501 49),Z6650,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3436,(R (R Z7442 u25 25) u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z187,Z3756,(R Z7788 u118 118),Z187⟩,⟨Z1019,Z5127,Z1019,Z1019⟩,⟨(R u48 Z2038 48),(R (R Z5986 u25 25) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2876 119),(R (R Z6985 u25 25) u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z356,Z3885,Z356,Z356⟩,⟨(R u96 Z1247 96),Z5269,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2225,(R (R (R Z6190 u25 25) u74 74) u89 89),Z2225,Z2225⟩,⟨Z3093,(R (R Z7127 u25 25) u89 89),Z3093,Z3093⟩⟩,⟨⟨(R Z614 u74 74),Z4497,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1519,Z5526,Z1519,Z1519⟩,⟨(R u112 Z2377 112),(R (R Z6406 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7273 u74 74) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z771,Z4875,Z771,Z771⟩,⟨(R u34 Z1723 34),Z5742,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6735,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3488,(R (R Z7513 u25 25) u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z262,Z3799,Z262,Z262⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5152,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2074 112),Z6038,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2976,(R Z7044 u74 74),Z2976,Z2976⟩⟩,⟨⟨Z405,Z4037,Z405,Z405⟩,⟨Z1377,Z5312,Z1377,Z1377⟩,⟨(R u48 Z2247 48),Z6242,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3131 u57 57),(R Z7166 u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z4617,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1558 96),Z5597,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2429 112),(R (R Z6508 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3335,(R (R Z7321 u25 25) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z883,Z4942,Z883,Z883⟩,⟨(R Z1812 u97 97),Z5784,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2669,(R (R Z6782 u25 25) u89 89),Z2669,Z2669⟩,⟨Z3528,(R (R (R Z7583 u25 25) u89 89) u118 118),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3632,(R (R Z7699 u25 25) u89 89),(R u65 Z126 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z5057,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1867 u98 98),Z5856,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2749,Z6849,Z2749,Z2749⟩⟩,⟨⟨Z300,Z3852,Z300,Z300⟩,⟨(R (R Z1172 u21 21) u55 55),Z5198,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u34 Z2144 34),Z6112,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3009,Z7073,Z3009,Z3009⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4213,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z5377,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2301,(R (R Z6306 u25 25) u89 89),Z2301,Z2301⟩,⟨Z3175,(R Z7200 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z679,Z4745,Z679,Z679⟩,⟨(R u96 Z1604 96),Z5674,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2475 112),Z6590,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3397,Z7405,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z175,Z3680,(R (R (R Z7726 u25 25) u89 89) u118 118),Z175⟩,⟨Z992,Z5083,Z992,Z992⟩,⟨(R (R Z1998 u37 37) u55 55),Z5951,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6929,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z333,Z3871,Z333,Z333⟩,⟨(R u32 Z1216 32),Z5255,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2198,Z6160,Z2198,Z2198⟩,⟨Z3051,Z7100,Z3051,Z3051⟩⟩,⟨⟨Z563,Z4389,Z563,Z563⟩,⟨(R u96 Z1457 96),Z5416,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u101 Z2341 101),Z6366,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R Z3236 u55 55),(R Z7224 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z740,Z4831,Z740,Z740⟩,⟨(R u96 Z1647 96),Z5705,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2512 113),Z6668,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3445,Z7471,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z191,Z3761,Z7820,Z191⟩,⟨Z1024,Z5135,Z1024,Z1024⟩,⟨(R u48 Z2045 48),Z6004,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),(R (R Z6990 u25 25) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z372,Z3981,Z372,Z372⟩,⟨Z1327,Z5284,Z1327,Z1327⟩,⟨Z2229,(R Z6208 u74 74),Z2229,Z2229⟩,⟨Z3101,Z7142,Z3101,Z3101⟩⟩,⟨⟨Z620,Z4533,Z620,Z620⟩,⟨(R u32 Z1523 32),Z5541,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2388 112),Z6416,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3318,(R Z7280 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z775,Z4904,Z775,Z775⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5746,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨Z2628,(R Z6743 u118 118),Z2628,Z2628⟩,⟨Z3495,(R (R Z7519 u25 25) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3811,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1113,Z5164,Z1113,Z1113⟩,⟨(R (R Z2105 u9 9) u33 33),Z6048,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2985,(R Z7050 u74 74),Z2985,Z2985⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4053,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1385,Z5337,Z1385,Z1385⟩,⟨(R u48 Z2255 48),Z6258,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3143,(R Z7173 u74 74),Z3143,Z3143⟩⟩,⟨⟨Z650,Z4661,Z650,Z650⟩,⟨Z1572,Z5624,Z1572,Z1572⟩,⟨(R u112 Z2433 112),(R (R (R Z6515 u25 25) u89 89) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3351,(R (R Z7344 u25 25) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4981,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1818,Z5801,Z1818,Z1818⟩,⟨Z2673,Z6791,Z2673,Z2673⟩,⟨Z3539,Z7598,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7604,(R u65 Z21 65)⟩,⟨Z923,Z5002,Z923,Z923⟩,⟨Z1824,Z5832,Z1824,Z1824⟩,⟨Z2678,Z6811,Z2678,Z2678⟩⟩,⟨⟨Z289,Z3823,Z289,Z289⟩,⟨Z1121,Z5176,Z1121,Z1121⟩,⟨Z2112,Z6076,Z2112,Z2112⟩,⟨Z2991,Z7055,Z2991,Z2991⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4113,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1404,Z5357,Z1404,Z1404⟩,⟨(R u112 Z2273 112),Z6272,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3153 u117 117),(R (R Z7183 u74 74) u118 118),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z660,Z4701,Z660,Z660⟩,⟨(R u32 Z1577 32),Z5637,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2456 48),(R (R Z6526 u25 25) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3373,(R (R Z7351 u25 25) u89 89),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3641,(R (R Z7712 u25 25) u89 89),Z141⟩,⟨Z969,Z5063,Z969,Z969⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5863,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z2757 u50 50),(R (R Z6890 u25 25) u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z309,Z3859,Z309,Z309⟩,⟨(R u85 Z1185 85),Z5224,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2155,(R (R Z6126 u25 25) u89 89),Z2155,Z2155⟩,⟨(R (R Z3025 u51 51) u57 57),Z7082,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z545,Z4285,Z545,Z545⟩,⟨(R u32 Z1430 32),Z5393,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u101 Z2326 101),Z6326,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3184,(R Z7208 u74 74),Z3184,Z3184⟩⟩,⟨⟨Z695,Z4767,Z695,Z695⟩,⟨(R u32 Z1627 32),Z5687,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2480 112),Z6600,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3420,Z7420,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z180,Z3704,(R Z7777 u118 118),Z180⟩,⟨Z1005,Z5104,Z1005,Z1005⟩,⟨(R u101 Z2014 101),(R Z5962 u74 74),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2853,Z6940,Z2853,Z2853⟩⟩,⟨⟨(R Z347 u69 69),Z3878,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1232 96),Z5261,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2207,(R Z6172 u74 74),Z2207,Z2207⟩,⟨Z3075,Z7106,Z3075,Z3075⟩⟩,⟨⟨Z588,Z4417,Z588,Z588⟩,⟨(R (R Z1491 u21 21) u25 25),Z5459,(R (R Z1491 u21 21) u25 25),(R (R Z1491 u21 21) u25 25)⟩,⟨(R u48 Z2360 48),(R Z6382 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3260,(R (R (R (R Z7243 u25 25) u74 74) u89 89) u118 118),Z3260,Z3260⟩⟩,⟨⟨Z746,Z4854,Z746,Z746⟩,⟨(R u96 Z1652 96),Z5720,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2574 u98 98) u118 118),(R Z6684 u118 118),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3455,(R (R Z7490 u25 25) u89 89),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3767,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1031,Z5142,Z1031,Z1031⟩,⟨(R u112 Z2061 112),Z6018,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,Z7019,Z2946,Z2946⟩⟩,⟨⟨Z379,Z4001,Z379,Z379⟩,⟨(R Z1355 u89 89),Z5300,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2237,(R Z6224 u74 74),Z2237,Z2237⟩,⟨Z3108,Z7155,Z3108,Z3108⟩⟩,⟨⟨Z628,Z4577,Z628,Z628⟩,⟨(R u32 Z1535 32),Z5576,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2405 48),Z6440,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3324,(R Z7291 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4921,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5760,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z6753 u25 25) u74 74) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3505,Z7546,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3614,Z7616,(R u65 Z64 65)⟩,⟨(R Z931 u81 81),Z5014,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1843,Z5838,Z1843,Z1843⟩,⟨(R (R (R Z2705 u21 21) u37 37) u55 55),(R (R Z6830 u25 25) u89 89),(R (R (R Z2705 u21 21) u37 37) u55 55),(R (R (R Z2705 u21 21) u37 37) u55 55)⟩⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,⟨(R u85 Z1127 85),Z5185,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2125,Z6092,Z2125,Z2125⟩,⟨Z2995,Z7062,Z2995,Z2995⟩⟩,⟨⟨Z518,Z4141,Z518,Z518⟩,⟨(R Z1408 u89 89),Z5363,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2280 112),Z6284,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3157 u117 117),(R Z7189 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z668 u69 69),Z4721,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1581 32),Z5658,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2462 48),(R (R Z6532 u25 25) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3382,Z7381,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z161,Z3647,(R (R Z7717 u25 25) u89 89),Z161⟩,⟨(R Z984 u81 81),Z5068,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u34 Z1941 34),Z5870,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u119 Z2822 119),(R Z6904 u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z316,Z3863,Z316,Z316⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5237,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R (R Z2184 u74 74) u98 98),Z6142,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3035,Z7089,Z3035,Z3035⟩⟩,⟨⟨Z551,Z4349,Z551,Z551⟩,⟨(R u96 Z1444 96),Z5405,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u101 Z2332 101),Z6338,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R Z3210 u118 118),(R Z7213 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z721,Z4778,Z721,Z721⟩,⟨(R u32 Z1632 32),Z5695,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2484 112),(R Z6636 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3430,(R (R Z7438 u25 25) u89 89),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z184,Z3724,(R Z7782 u118 118),Z184⟩,⟨Z1016,Z5120,Z1016,Z1016⟩,⟨(R u101 Z2018 101),Z5970,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2866,(R (R Z6960 u25 25) u89 89),Z2866,Z2866⟩⟩,⟨⟨(R Z352 u69 69),Z3882,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1241 96),Z5265,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2218,(R Z6180 u74 74),Z2218,Z2218⟩,⟨Z3081,(R (R (R Z7123 u25 25) u89 89) u118 118),Z3081,Z3081⟩⟩,⟨⟨Z600,Z4477,Z600,Z600⟩,⟨(R u85 Z1507 85),Z5505,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2364 48),Z6398,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7259 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z761,Z4865,Z761,Z761⟩,⟨(R u96 Z1656 96),Z5733,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2605 113),Z6715,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,(R Z7496 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z256,Z3774,Z256,Z256⟩,⟨Z1040,Z5146,Z1040,Z1040⟩,⟨(R u112 Z2070 112),Z6030,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7039 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z400,Z4021,Z400,Z400⟩,⟨(R Z1359 u74 74),Z5306,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2241,Z6236,Z2241,Z2241⟩,⟨Z3121,Z7161,Z3121,Z3121⟩⟩,⟨⟨(R Z639 u9 9),Z4605,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1549 96),Z5586,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2410 48),(R (R Z6498 u25 25) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3328,Z7304,Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4929,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1798,Z5775,Z1798,Z1798⟩,⟨Z2664,Z6772,Z2664,Z2664⟩,⟨Z3514,(R (R Z7579 u25 25) u89 89),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3618,(R Z7624 u118 118),(R u65 Z117 65)⟩,⟨Z936,Z5036,Z936,Z936⟩,⟨Z1864,Z5849,Z1864,Z1864⟩,⟨Z2743,(R (R Z6836 u25 25) u89 89),Z2743,Z2743⟩⟩,⟨⟨(R Z297 u69 69),Z3847,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1147 u118 118),Z5192,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2134 u97 97),Z6106,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2999,Z7067,Z2999,Z2999⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4181,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1412 u89 89),Z5374,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2287 112),Z6294,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3165,(R Z7196 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z676,Z4737,Z676,Z676⟩,⟨(R u96 Z1601 96),Z5668,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2472 112),Z6580,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3393,Z7398,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z172,Z3658,(R (R Z7722 u25 25) u89 89),Z172⟩,⟨Z989,Z5072,Z989,Z989⟩,⟨(R u101 Z1959 101),(R Z5887 u74 74),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u119 Z2832 119),(R (R Z6921 u25 25) u89 89),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R Z323 u3 3),Z3868,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1209 32),Z5250,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6150 u118 118),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3048,Z7094,Z3048,Z3048⟩⟩,⟨⟨Z560,Z4369,Z560,Z560⟩,⟨(R u96 Z1451 96),Z5413,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u101 Z2338 101),Z6348,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R Z3233 u55 55),(R Z7220 u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z737,Z4797,Z737,Z737⟩,⟨(R u96 Z1644 96),Z5701,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6652,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3437,(R (R Z7443 u25 25) u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z188,Z3758,(R Z7789 u118 118),Z188⟩,⟨Z1021,Z5128,Z1021,Z1021⟩,⟨(R u48 Z2039 48),Z5994,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2892 u118 118),(R (R Z6986 u25 25) u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z357,Z3886,Z357,Z357⟩,⟨Z1307,Z5272,Z1307,Z1307⟩,⟨Z2226,(R (R (R Z6191 u25 25) u74 74) u89 89),Z2226,Z2226⟩,⟨Z3094,Z7138,Z3094,Z3094⟩⟩,⟨⟨Z616,Z4501,Z616,Z616⟩,⟨(R u32 Z1520 32),Z5529,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2378 112),(R (R Z6407 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7275 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z772,Z4891,Z772,Z772⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5743,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u113 Z2615 113),(R (R Z6737 u25 25) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3489,(R (R Z7515 u25 25) u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z263,Z3806,Z263,Z263⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5156,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2076 112),Z6040,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2978,(R Z7046 u74 74),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z443 65),Z4041,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1380,Z5330,Z1380,Z1380⟩,⟨(R u48 Z2248 48),Z6244,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3134,Z7170,Z3134,Z3134⟩⟩,⟨⟨Z645,Z4625,Z645,Z645⟩,⟨(R u96 Z1559 96),Z5601,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2430 112),(R (R Z6510 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3337,Z7323,Z3337,Z3337⟩⟩,⟨⟨Z894,Z4956,Z894,Z894⟩,⟨(R Z1814 u97 97),Z5785,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2670,Z6784,Z2670,Z2670⟩,⟨Z3531,(R (R Z7585 u25 25) u89 89),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3633,(R (R (R Z7700 u25 25) u89 89) u118 118),(R u65 Z127 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z5058,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1868 u98 98),Z5857,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2750,Z6863,Z2750,Z2750⟩⟩,⟨⟨Z302,Z3854,Z302,Z302⟩,⟨(R Z1173 u55 55),Z5202,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u34 Z2145 34),Z6114,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3018,Z7075,Z3018,Z3018⟩⟩,⟨⟨Z539,Z4221,Z539,Z539⟩,⟨(R u32 Z1419 32),Z5380,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2305,(R (R Z6308 u25 25) u89 89),Z2305,Z2305⟩,⟨Z3176,(R Z7201 u74 74),Z3176,Z3176⟩⟩,⟨⟨Z680,Z4751,Z680,Z680⟩,⟨(R u96 Z1605 96),Z5679,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2476 112),Z6592,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3399,Z7408,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z176,Z3697,(R (R Z7730 u25 25) u89 89),Z176⟩,⟨Z993,Z5087,Z993,Z993⟩,⟨(R Z2002 u55 55),Z5954,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6933,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,⟨(R u32 Z1218 32),Z5257,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2203,Z6162,Z2203,Z2203⟩,⟨Z3052,Z7101,Z3052,Z3052⟩⟩,⟨⟨Z564,Z4397,Z564,Z564⟩,⟨(R u96 Z1458 96),Z5417,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2344,Z6374,Z2344,Z2344⟩,⟨(R u119 Z3248 119),(R Z7225 u74 74),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z741,Z4839,Z741,Z741⟩,⟨(R u96 Z1648 96),Z5706,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6670,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3446,Z7472,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z192,Z3762,(R Z7824 u118 118),Z192⟩,⟨Z1025,Z5137,Z1025,Z1025⟩,⟨(R u48 Z2047 48),Z6006,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2930 113),(R (R Z6991 u25 25) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z374,Z3985,Z374,Z374⟩,⟨(R Z1329 u25 25),Z5287,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2230,(R Z6210 u74 74),Z2230,Z2230⟩,⟨Z3103,Z7143,Z3103,Z3103⟩⟩,⟨⟨Z621,Z4545,Z621,Z621⟩,⟨(R u32 Z1531 32),Z5547,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),Z6422,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3319,(R Z7281 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z777,Z4910,Z777,Z777⟩,⟨Z1765,Z5747,Z1765,Z1765⟩,⟨Z2645,Z6746,Z2645,Z2645⟩,⟨Z3496,(R (R Z7520 u25 25) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3813,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1114,Z5167,Z1114,Z1114⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6050,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2987,(R Z7051 u74 74),Z2987,Z2987⟩⟩,⟨⟨Z471,Z4065,Z471,Z471⟩,⟨Z1394,Z5338,Z1394,Z1394⟩,⟨(R u48 Z2259 48),Z6260,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3144,(R Z7174 u74 74),Z3144,Z3144⟩⟩,⟨⟨Z651,Z4665,Z651,Z651⟩,⟨(R u32 Z1573 32),Z5633,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z6516 u25 25) u89 89) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3352,(R (R Z7346 u25 25) u89 89),Z3352,Z3352⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4984,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u34 Z1819 34),Z5810,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2674,(R (R Z6795 u25 25) u89 89),Z2674,Z2674⟩,⟨Z3540,Z7599,Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33559 ok33559)
