import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s31147 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3277175) (lf 2113546) (lf 2113546)) (node (lf 61027123585039) (lf 9150548944137946316878) (lf 61027123585039) (lf 61027123585039)) (node (lf 121509793800333) (lf 9076680864566774104072) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298262528114529304756) (lf 7305793449980110340134) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 43432789794827) (lf 6862972505321892069400) (lf 43432789794827) (lf 43432789794827)) (node (lf 30239992635415) (lf 88520082161676) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401671) (lf 9076599801972504543244) (lf 5973401671) (lf 5973401671)) (node (lf 1153060609606779068) (lf 1044943972449714246) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 48929945346069) (lf 9297996775047603634216) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091067) (lf 1157552658723962918) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 9076599803072016171022) (lf 14832738461) (lf 14832738461)) (lf 3277079)) (node (node (lf 98967590600836) (lf 9372062977818008420398) (lf 98967590600836) (lf 98967590600836)) (node (lf 1630279) (lf 1157562559697469558) (lf 1630279) (lf 1630279)) (node (lf 1080992018976014504) (lf 108859033698324) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3162439))) (node (node (node (lf 1188989886728896521) (lf 3506557) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702673) (lf 9150666042126304673878) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 1125974681821495304) (lf 5436465225) (lf 5436465225)) (node (lf 1144050661371592886) (lf 91266847965222) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 26939175854093) (lf 9298275989428408090648) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802505322647) (lf 882794047180668942) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568621101254) (lf 1044912086746726412) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2105473) (lf 1108013059601694824) (lf 2105473) (lf 2105473))) (node (node (lf 14698143891) (lf 9297942734051098345516) (lf 14698143891) (lf 14698143891)) (node (lf 12819325103) (lf 1157560356110778418) (lf 12819325103) (lf 12819325103)) (node (lf 14966972575) (lf 9003056021156922195982) (lf 14966972575) (lf 14966972575)) (lf 3490079)) (node (node (lf 26940786663433) (lf 7896134305132256542774) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 6567680476157833232392) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 1126034055449444372) (lf 68726792233005) (lf 68726792233005)) (lf 3195219))) (node (node (node (lf 900812294652559497) (lf 7895918111459421437968) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 133603213615283) (lf 17247862817) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948553) (lf 882782497342128140) (lf 16174948553) (lf 16174948553)) (node (lf 136905775456441) (lf 891810590002561074) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46731190542357) (lf 9371900838335818137628) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 107762944606228) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 882783596853755918) (lf 14564368585) (lf 14564368585)) (lf 3285391)) (node (node (lf 34636696838159) (lf 9371909854331165917228) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564857) (lf 1126007667640188996) (lf 1564857) (lf 1564857)) (node (lf 2105565) (lf 1044917583901540372) (lf 2105565) (lf 2105565)) (lf 3260715)) (node (node (lf 12416524425) (lf 7896134307331279798330) (lf 12416524425) (lf 12416524425)) (node (lf 128107132035269) (lf 74774172827656) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129856946225) (lf 9002812831175090257942) (lf 62129856946225) (lf 62129856946225)) (lf 3514795))) (node (node (node (lf 95118293049477) (lf 8043735258429244735504) (lf 95118293049477) (lf 95118293049477)) (node (lf 11363716799950966136852) (lf 141296371875848) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5704818709) (lf 9076473701182937939980) (lf 5704818709) (lf 5704818709)) (node (lf 9372081034555501134042) (lf 9224263857341322543172) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 100615582834835) (lf 7600977379558972555294) (lf 100615582834835) (lf 100615582834835)) (node (lf 8254873651) (lf 1157552657650221078) (lf 8254873651) (lf 8254873651)) (node (lf 6241869909) (lf 9076473702282449567758) (lf 6241869909) (lf 6241869909)) (lf 3293453)) (node (node (lf 270361) (lf 9371864819434403758126) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 141302814326888) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 891810587452260372) (lf 16443547845) (lf 16443547845)) (lf 3506487)) (node (node (lf 1417261) (lf 9372062984415078187066) (lf 1417261) (lf 1417261)) (node (lf 15705161932) (lf 747672312182259720) (lf 15705161932) (lf 15705161932)) (node (lf 2007157) (lf 1044917584170647574) (lf 2007157) (lf 2007157)) (lf 3244399)))) (node (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (node (lf 96768768655502) (lf 9371927887421373104206) (lf 96768768655502) (lf 96768768655502)) (node (lf 61029271330887) (lf 891787500392595464) (lf 61029271330887) (lf 61029271330887)) (node (lf 69827109511223) (lf 9002893904764476096550) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 9961593105863934074890) (lf 8855256894083166552088) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 65424633159703) (lf 1098966829160628236) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054807) (lf 882782500026875916) (lf 6376054807) (lf 6376054807)) (node (lf 69827243728991) (lf 108859034009670) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 84628054252200188107194376) (lf 9371864816135868874792) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 1157559255793827878) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 882783599672721422) (lf 8523604059) (lf 8523604059)) (lf 3424537)) (node (node (lf 125356406571140) (lf 9150422829054728552500) (lf 125356406571140) (lf 125356406571140)) (node (lf 179226167279687) (lf 6124949611188743929864) (lf 179226167279687) (lf 179226167279687)) (node (lf 1925227) (lf 127550597431316) (lf 1925227) (lf 1925227)) (lf 3293511))) (node (node (node (lf 110510650499205) (lf 7822104113566684741648) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174686381) (lf 9372062999808240975958) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 6567680478356856487948) (lf 7583965261) (lf 7583965261)) (node (lf 66528440295513) (lf 1107976775717994534) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 82209907429036952849072140) (lf 7600770212876601507868) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651925142) (lf 1157552657113350158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 76973196804108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056881) (lf 9224480049914646020200) (lf 1056881) (lf 1056881))) (node (node (lf 119859250970780) (lf 8855274919476792344620) (lf 119859250970780) (lf 119859250970780)) (node (lf 12819292319) (lf 1157533969039278148) (lf 12819292319) (lf 12819292319)) (node (lf 778329) (lf 1098956382189486094) (lf 778329) (lf 778329)) (lf 3227943)) (node (node (lf 10920724719606218145800) (lf 8043744286519220420662) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 57730333745221) (lf 639585921125171208) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788191944845393964) (lf 7305658333195195957270) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3342675))) (node (node (node (lf 1155085) (lf 7600833256674315042832) (lf 1155085) (lf 1155085)) (node (lf 1089973376620331187) (lf 725157614459142152) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 185823505596500) (lf 76973196083212) (lf 185823505596500) (lf 185823505596500)) (node (lf 9445854497302006923448) (lf 9224263847445717893170) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1243039680132481045) (lf 9372080982320913285148) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416622761) (lf 141302814277652) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 78072707710990) (lf 14564270233) (lf 14564270233)) (lf 3350935)) (node (node (lf 10551960982613844549654) (lf 9372080991117006307372) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1548473) (lf 108862456561734) (lf 1548473) (lf 1548473)) (node (lf 1777825) (lf 1107967979624251412) (lf 1777825) (lf 1777825)) (lf 3391789)) (node (node (lf 3959808045) (lf 9371873833230728282170) (lf 3959808045) (lf 3959808045)) (node (lf 128106595131529) (lf 6124994647185017716744) (lf 128106595131529) (lf 128106595131529)) (node (lf 111225898279995991730552880) (lf 8560172038198548529174) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3228003))) (node (node (node (lf 774704907479523460) (lf 7895909108658213191704) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134702859460787) (lf 725157614727577612) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327672045589) (lf 7305658327697637818380) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298289549712696230074) (lf 9076843027138708570180) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 118209782161559) (lf 8043744273325080887326) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325107) (lf 141297311399958) (lf 12819325107) (lf 12819325107)) (node (lf 6241820701) (lf 7305658328797149446158) (lf 6241820701) (lf 6241820701)) (lf 3375377)) (node (node (lf 1319065) (lf 9150539919346505515054) (lf 1319065) (lf 1319065)) (node (lf 178126521466949) (lf 10805428332) (lf 178126521466949) (lf 178126521466949)) (node (lf 66528037642313) (lf 1098976173398310932) (lf 66528037642313) (lf 66528037642313)) (lf 3408193)) (node (node (lf 7315234829) (lf 8043744296414825070664) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162629) (lf 7231925392399170682888) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727329169461) (lf 82470754942998) (lf 68727329169461) (lf 68727329169461)) (lf 3408241)))) (node (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 3288719405) (lf 9372062995410194464846) (lf 3288719405) (lf 3288719405)) (node (lf 14027448519) (lf 1044909887589253128) (lf 14027448519) (lf 14027448519)) (node (lf 1684415537923153974) (lf 891803992932794406) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 113811198828687) (lf 7896134288639582126104) (lf 113811198828687) (lf 113811198828687)) (node (lf 101717107859607) (lf 1125988426924900364) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907479) (lf 9224254819355742208012) (lf 65427317907479) (lf 65427317907479)) (node (lf 115457138711704186634616894) (lf 1098987168515080262) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7969822190145161576584) (lf 9298140890235679752232) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341791) (lf 1157532868319674418) (lf 4228341791) (lf 4228341791)) (node (lf 8523603999) (lf 8560181040999756775438) (lf 8523603999) (lf 8523603999)) (lf 3375389)) (node (node (lf 161631833489447) (lf 9298239976024551850036) (lf 161631833489447) (lf 161631833489447)) (node (lf 117661570236615) (lf 8559919828922833928200) (lf 117661570236615) (lf 117661570236615)) (node (lf 8255299691) (lf 1126027458379579412) (lf 8255299691) (lf 8255299691)) (lf 3490121))) (node (node (node (lf 92919001391241) (lf 5829873768000938803216) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466419) (lf 9298276025712291807322) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 639588120148426764) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950943288) (lf 7305793456577180106802) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 114908697059469) (lf 7527055294175667142684) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655861) (lf 141296774529038) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 1098955282677874700) (lf 5973385289) (lf 5973385289)) (node (lf 2105585) (lf 1126034055449444460) (lf 2105585) (lf 2105585))) (node (node (lf 33537050976269) (lf 7600977387255553949740) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325151) (lf 107762944950340) (lf 17114325151) (lf 17114325151)) (node (lf 106390194915959185433296928) (lf 1107963581578461198) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3408169)) (node (node (lf 12416524455) (lf 9372026953419035902006) (lf 12416524455) (lf 12416524455)) (node (lf 99135754527527676485861384) (lf 9224011622776840503304) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856700463) (lf 9002758787979561713686) (lf 62129856700463) (lf 62129856700463)) (lf 3391835))) (node (node (node (lf 42333143965709) (lf 7600878292670588829712) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 882780298318979080) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 6124994649384040972300) (lf 1744981) (lf 1744981)) (node (lf 69827377979451) (lf 97863917731890) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47830836387863) (lf 7896017198347805163550) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622825) (lf 141303619682324) (lf 16711622825) (lf 16711622825)) (node (lf 8255168603) (lf 6124994650483552600078) (lf 8255168603) (lf 8255168603)) (lf 3514795)) (node (node (lf 12819095703) (lf 9150404811357684154414) (lf 12819095703) (lf 12819095703)) (node (lf 1515697) (lf 1157559257941311558) (lf 1515697) (lf 1515697)) (node (lf 2900074) (lf 891803990382395412) (lf 2900074) (lf 2900074)) (lf 3195187)) (node (node (lf 7181131823) (lf 8855419042361449857082) (lf 7181131823) (lf 7181131823)) (node (lf 8560262138234951729288) (lf 8559964864919107715080) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1153054011328954544) (lf 9076680872263355498518) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3178857))) (node (node (node (lf 918828892453707908) (lf 6862900447727854010392) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1098981675520925874) (lf 1157507577001721868) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 134705007206597) (lf 9076545758776975998988) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732019293) (lf 1107993268392394820) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 118209782210711) (lf 9372080983420424912926) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 1157562553255018518) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 9002758783581515202574) (lf 14832853205) (lf 14832853205)) (lf 3490065)) (node (node (lf 15369347241) (lf 9371909855430677545006) (lf 15369347241) (lf 15369347241)) (node (lf 117111478853765) (lf 141304022384748) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361844068098120) (lf 1044942872669356052) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3522881)) (node (node (lf 103365905588364) (lf 9372026963314640552008) (lf 103365905588364) (lf 103365905588364)) (node (lf 12249124504285802504204) (lf 801715507845021704) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1675407238955171892) (lf 1098960780236013590) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3506545)))) (node (node (node (node (lf 40134926016521) (lf 3375485) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703081) (lf 9298239993616737894484) (lf 7583703081) (lf 7583703081)) (node (lf 14966972559) (lf 74774173548552) (lf 14966972559) (lf 14966972559)) (node (lf 135805995245751) (lf 9224263840848648126502) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 927837191354318991) (lf 8043744270026546003992) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 100617327796375) (lf 725162012908371982) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 9002902897670079692812) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061709118619838) (lf 9224471024023693590598) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14698143901) (lf 9372062974519473537064) (lf 14698143901) (lf 14698143901)) (node (lf 8523341879) (lf 141299190431794) (lf 8523341879) (lf 8523341879)) (node (lf 14967038159) (lf 9076689875064563744782) (lf 14967038159) (lf 14967038159)) (lf 3490077)) (node (node (lf 11678318759) (lf 9297996782744185028662) (lf 11678318759) (lf 11678318759)) (node (lf 1646665) (lf 9076428662987640897544) (lf 1646665) (lf 1646665)) (node (lf 68726792478797) (lf 134148204118036) (lf 68726792478797) (lf 68726792478797)) (lf 3490125))) (node (node (node (lf 756688309946753156) (lf 9371648630159615164432) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 168229171806259) (lf 9372063014101892137072) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448465) (lf 9224011624975863758860) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554793) (lf 9002893911361545863218) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237139) (lf 9371765730346996776988) (lf 1237139) (lf 1237139)) (node (lf 8120639541) (lf 1157560353694859278) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 9224470992137856385036) (lf 14564384981) (lf 14564384981)) (lf 3219847)) (node (node (lf 12684861581) (lf 9298113870836938735660) (lf 12684861581) (lf 12684861581)) (node (lf 1056831) (lf 1107993269130674244) (lf 1056831) (lf 1056831)) (node (lf 2105567) (lf 747680004065902612) (lf 2105567) (lf 2105567)) (lf 3522857)) (node (node (lf 128105521160359) (lf 9298059835337991585850) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 882780298318872584) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503521126143666798638) (lf 7305712376390724501526) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3408225))) (node (node (node (lf 86321394720901) (lf 7822320286348798918672) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325524299827) (lf 1157533965012746248) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241820741) (lf 8559964867118130970636) (lf 6241820741) (lf 6241820741)) (node (lf 13946297033705294348346) (lf 891820485607211076) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1252047977422454807) (lf 8855256897381701435422) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8254890043) (lf 1157516373765963798) (lf 8254890043) (lf 8254890043)) (node (lf 16846151899) (lf 8559964868217642598414) (lf 16846151899) (lf 16846151899)) (lf 3211529)) (node (node (lf 14966841503) (lf 8855274920576303972398) (lf 14966841503) (lf 14966841503)) (node (lf 2105521) (lf 1126008769299300422) (lf 2105521) (lf 2105521)) (node (lf 16242262244) (lf 1098969576328445972) (lf 16242262244) (lf 16242262244)) (lf 3326259)) (node (node (lf 1342130966965370924) (lf 9150666026733141884986) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15772278989) (lf 9224047651573859532808) (lf 15772278989) (lf 15772278989)) (node (lf 16846348531) (lf 891795196973989910) (lf 16846348531) (lf 16846348531)) (lf 3178861))) (node (node (node (lf 43431850270731) (lf 7822176175558769311768) (lf 43431850270731) (lf 43431850270731)) (node (lf 65424767508503) (lf 882794047046451212) (lf 65424767508503) (lf 65424767508503)) (node (lf 134154915848388) (lf 8560090967907697573900) (lf 134154915848388) (lf 134154915848388)) (node (lf 114852675792889672121417788) (lf 1126007667170328644) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 963870386419859607) (lf 7379535391378320605224) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107741) (lf 1157532867514368038) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 7305712371992677990414) (lf 14832804045) (lf 14832804045)) (lf 3293461)) (node (node (lf 12148121733) (lf 9150666020136072118318) (lf 12148121733) (lf 12148121733)) (node (lf 954875284611965060) (lf 137447611514990) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 128108474212521) (lf 1107993268392067092) (lf 128108474212521) (lf 128108474212521)) (lf 3227973)) (node (node (lf 3154436111) (lf 9371927886321861476428) (lf 3154436111) (lf 3154436111)) (node (lf 14832738501) (lf 8560172030501967134728) (lf 14832738501) (lf 14832738501)) (node (lf 9298276040563618513108) (lf 7231925408891845099558) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3309941))))) (node (node (node (node (node (lf 1204357) (lf 3309943) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 9298122896727891165262) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280989720716) (lf 9224254817156718952456) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9298276040562678857908) (lf 8560172046994641551398) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 43433863536651) (lf 6715425574329711493144) (lf 43433863536651) (lf 43433863536651)) (node (lf 65424633258023) (lf 141296640294924) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401623) (lf 9224173754562449391628) (lf 5973401623) (lf 5973401623)) (node (lf 1153060609204125884) (lf 9003056051943247773766) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 31337759285257) (lf 9371783751342576058408) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 141298385125414) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 7305793436785970806798) (lf 16980353181) (lf 16980353181)) (lf 3293463)) (node (node (lf 125356406571176) (lf 9372080992216517935150) (lf 125356406571176) (lf 125356406571176)) (node (lf 47834058006599) (lf 5239505895649074839560) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020815994978472) (lf 1098987168514752532) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3211591))) (node (node (node (lf 1188989886728962057) (lf 3383707) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686383) (lf 9298239994716249522262) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 639588114242846732) (lf 7583965263) (lf 7583965263)) (node (lf 1144050111280234678) (lf 1098969576329019430) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 44531361898509) (lf 9372062965723380514840) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968320663) (lf 1157532865903755278) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917878962077846) (lf 9003056020057410568204) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1056895) (lf 1126027458379612264) (lf 1056895) (lf 1056895))) (node (node (lf 14698373267) (lf 7379508371979579588652) (lf 14698373267) (lf 14698373267)) (node (lf 12819325087) (lf 1125997774183022642) (lf 12819325087) (lf 12819325087)) (node (lf 17114587295) (lf 9076842997451894620174) (lf 17114587295) (lf 17114587295)) (lf 3522847)) (node (node (lf 31338833174537) (lf 9150512902146787754038) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 7231763262812585050120) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788193594314408012) (lf 1126035154961088532) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3227987))) (node (node (node (lf 1006739467) (lf 8043492064049366286352) (lf 1006739467) (lf 1006739467)) (node (lf 102816619585683) (lf 17247879201) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027399313) (lf 891789696731086860) (lf 14027399313) (lf 14027399313)) (node (lf 136905641238745) (lf 891810590136778802) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 46732801155093) (lf 9371909845535072895004) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639145) (lf 141300398063636) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 891790796242714638) (lf 16711885013) (lf 16711885013)) (lf 3293443)) (node (node (lf 52228882882575) (lf 9298239971626505338924) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564849) (lf 1157562556342026308) (lf 1564849) (lf 1564849)) (node (lf 1810593) (lf 82470620020756) (lf 1810593) (lf 1810593)) (lf 3309867)) (node (node (lf 15637881001) (lf 8043708259921224646714) (lf 15637881001) (lf 15637881001)) (node (lf 114912455598217) (lf 1098953083653881864) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129722695761) (lf 9076599807470062682134) (lf 62129722695761) (lf 62129722695761)) (lf 3539297))) (node (node (node (lf 112710479093893) (lf 8043744265628499492880) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416622771) (lf 1157559253780561928) (lf 12416622771) (lf 12416622771)) (node (lf 7852433429) (lf 9224047653772882788364) (lf 7852433429) (lf 7852433429)) (node (lf 9372081034555501134010) (lf 1044942872938086468) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 118207768879251) (lf 9371864810638310735902) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107379) (lf 88520753250326) (lf 12685107379) (lf 12685107379)) (node (lf 6241869901) (lf 9224047654872394416142) (lf 6241869901) (lf 6241869901)) (lf 3211535)) (node (node (lf 270353) (lf 9150512897748741242926) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 1157559260223012968) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2007269) (lf 1044932977064558612) (lf 2007269) (lf 2007269)) (lf 3277113)) (node (node (lf 3288702989) (lf 9372080998813587701818) (lf 3288702989) (lf 3288702989)) (node (lf 15705260236) (lf 9002758780282980319240) (lf 15705260236) (lf 15705260236)) (node (lf 68727597867093) (lf 1044917584304865302) (lf 68727597867093) (lf 68727597867093)) (lf 3285391)))) (node (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 104465417232526) (lf 9150666037728258162766) (lf 104465417232526) (lf 104465417232526)) (node (lf 52232104501263) (lf 9002902895471056437256) (lf 52232104501263) (lf 52232104501263)) (node (lf 66528440148023) (lf 9076680881059448520742) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9961593105864873598986) (lf 9371765728147973521432) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93696104730989123407757334) (lf 1157559254048997388) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986667591) (lf 882782500161093644) (lf 7986667591) (lf 7986667591)) (node (lf 69827243728959) (lf 1098987168515063878) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 119307280507017) (lf 7896161319033439420456) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091053) (lf 1157560355305472038) (lf 16980091053) (lf 16980091053)) (node (lf 6376087583) (lf 9002893891570336563214) (lf 6376087583) (lf 6376087583)) (lf 3473689)) (node (node (lf 1368103) (lf 9297996781644673400884) (lf 1368103) (lf 1368103)) (node (lf 179226167328839) (lf 6567671468958578475016) (lf 179226167328839) (lf 179226167328839)) (node (lf 7449976939) (lf 127550731649044) (lf 7449976939) (lf 7449976939)) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 7895891089861657165840) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879653521) (lf 9372081014206750490710) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 7231763265011608305676) (lf 5436448785) (lf 5436448785)) (node (lf 66528440295481) (lf 9076897053841562697766) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 82209907429036952849072136) (lf 7895918118056491204636) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076626847213796245654) (lf 88520216379406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553853078) (lf 1098955282677858316) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105599) (lf 134148204118124) (lf 2105599) (lf 2105599))) (node (node (lf 119859250954386) (lf 9297996777246626889772) (lf 119859250954386) (lf 119859250954386)) (node (lf 17114325175) (lf 1157552660737228868) (lf 17114325175) (lf 17114325175)) (node (lf 761937) (lf 1107963581578444814) (lf 761937) (lf 761937)) (lf 3260711)) (node (node (lf 89464347826477860678582280) (lf 8855401025763917086774) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259970569) (lf 639585921259388936) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574827) (lf 8560036930209727168534) (lf 69826572574827) (lf 69826572574827)) (lf 3391829))) (node (node (node (lf 15944059559947) (lf 9371720687753653223440) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089971177462849682) (lf 1157503178686709768) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 22683500628) (lf 1098955282677137420) (lf 22683500628) (lf 22683500628)) (node (lf 9445854496202495295672) (lf 1044932977333436466) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1243039680132513813) (lf 6862963501421172195358) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416622745) (lf 17247862804) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 1098956382188765198) (lf 16711884953) (lf 16711884953)) (lf 3416479)) (node (node (lf 10551960982613844549646) (lf 7822230230848925761582) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1548465) (lf 141300532609094) (lf 1548465) (lf 1548465)) (node (lf 2105553) (lf 1125982378402168852) (lf 2105553) (lf 2105553)) (lf 3457325)) (node (node (lf 7181033517) (lf 9371900854828492554298) (lf 7181033517) (lf 7181033517)) (node (lf 8560262142083443769540) (lf 6567716504954852261896) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 111225898279994892218925104) (lf 882787997585014806) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3260771))) (node (node (node (lf 918820095555379332) (lf 8043483061248158040088) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16443154611) (lf 88520081440780) (lf 16443154611) (lf 16443154611)) (node (lf 64327135043605) (lf 8560036924712169029644) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372076526007534436538) (lf 9224416979728653418564) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 100615985488019) (lf 8855401012569777553438) (lf 100615985488019) (lf 100615985488019)) (node (lf 16845889723) (lf 1157559254720086038) (lf 16845889723) (lf 16845889723)) (node (lf 8389369933) (lf 8560036925811680657422) (lf 8389369933) (lf 8389369933)) (lf 3408145)) (node (node (lf 1319057) (lf 9298113871936450363438) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 17247879276) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642281) (lf 1107983372787269652) (lf 66528037642281) (lf 66528037642281)) (lf 3440961)) (node (node (lf 11068532865974057410572) (lf 8855401035659521736776) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59929625468997) (lf 7305712368694143107080) (lf 59929625468997) (lf 59929625468997)) (node (lf 1675407239156768852) (lf 1098960780235997206) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3441009)))) (node (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 3288702993) (lf 9372081009808703979598) (lf 3288702993) (lf 3288702993)) (node (lf 14027448463) (lf 1044909887723470856) (lf 14027448463) (lf 14027448463)) (node (lf 1684412239320891446) (lf 891803993067012134) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 95668115996815) (lf 9371873814539030609944) (lf 95668115996815) (lf 95668115996815)) (node (lf 135802102669479) (lf 1157562552583929868) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 8560181039900245147660) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711704186097745982) (lf 1107994367904038982) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 972878685320454280) (lf 9371927866530652176424) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341883) (lf 891810593559330866) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 891790798793261070) (lf 14967070935) (lf 14967070935)) (lf 3391773)) (node (node (lf 161631833538599) (lf 9372026952319524274228) (lf 161631833538599) (lf 161631833538599)) (node (lf 13826064583) (lf 630578721870413832) (lf 13826064583) (lf 13826064583)) (node (lf 909419) (lf 7382859796) (lf 909419) (lf 909419)) (lf 3539273))) (node (node (node (lf 110511187435657) (lf 6420169578360718196752) (lf 110511187435657) (lf 110511187435657)) (node (lf 32439284441139) (lf 9372063002007264231514) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 639588120282644492) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445950812216) (lf 8560172053591711318066) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7674638256168252850316) (lf 7600842270470639566876) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 1098966829294845966) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 1107962482066833420) (lf 8120901717) (lf 8120901717)) (node (lf 3162371) (lf 1108019656671527022) (lf 3162371) (lf 3162371))) (node (node (lf 10478164998020239958036) (lf 7896125292435443646508) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 9371806279240076607646) (lf 141300398407748) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1827037) (lf 1125977980356378638) (lf 1827037) (lf 1827037)) (lf 3424553)) (node (node (lf 11342766217) (lf 9372062982216054931510) (lf 11342766217) (lf 11342766217)) (node (lf 114912455614661) (lf 675614712372822024) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438094895) (lf 9076545764274534137878) (lf 69826438094895) (lf 69826438094895)) (lf 3539291))) (node (node (node (lf 42334217707533) (lf 7896026197850478526480) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579221) (lf 882794046778015752) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385285) (lf 6567716507153875517452) (lf 5973385285) (lf 5973385285)) (node (lf 68727731871803) (lf 1107983372787761202) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47832447000599) (lf 6863008537417445982238) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 141303753916436) (lf 16711622809) (lf 16711622809)) (node (lf 1558312547588472923) (lf 6567716508253387145230) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 3547567)) (node (node (lf 14966579351) (lf 9297978763947629002798) (lf 14966579351) (lf 14966579351)) (node (lf 1515681) (lf 1107994370789785670) (lf 1515681) (lf 1515681)) (node (lf 1925349) (lf 1044926379994693652) (lf 1925349) (lf 1925349)) (lf 3227955)) (node (node (lf 7181033483) (lf 9150566947541339553850) (lf 7181033483) (lf 7181033483)) (node (lf 8560262142083443769480) (lf 675614718144200712) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577896691) (lf 9224254824853300346902) (lf 16577896691) (lf 16577896691)) (lf 3211625))) (node (node (node (lf 7527046286980976582788) (lf 7895918115857467949080) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1499191) (lf 747686058225090572) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716100) (lf 9224119711366920847372) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727732019261) (lf 1126007667170312260) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 819742003801809042) (lf 7379472340983537303592) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107765) (lf 1157522971909570598) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 9076545759876487626766) (lf 14832853197) (lf 14832853197)) (lf 3522833)) (node (node (lf 12148088965) (lf 8855419035764380090414) (lf 12148088965) (lf 12148088965)) (node (lf 125907571875973) (lf 141303619682414) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621361844068098088) (lf 107759387836436) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3547567)) (node (node (lf 1433647) (lf 9372062992111659581512) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 9002812823478508863496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 134706483601589) (lf 1107967979624972310) (lf 134706483601589) (lf 134706483601589)) (lf 3539313)))) (node (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 9372026969911710318676) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 1098953083654602760) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144050661371822294) (lf 1044926380397887526) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 113261375897743) (lf 8855401009271242670104) (lf 113261375897743) (lf 113261375897743)) (node (lf 135801968418983) (lf 747686058359308302) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 9076689873965052117004) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445881521099733975230) (lf 9224480031222948347974) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12550643859) (lf 9372080988917983051816) (lf 12550643859) (lf 12550643859)) (node (lf 4228243487) (lf 141299190448178) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 9224263827654508593166) (lf 17114587351) (lf 17114587351)) (lf 3522845)) (node (node (lf 12215189671) (lf 9371783759039157452854) (lf 12215189671) (lf 12215189671)) (node (lf 44535120453701) (lf 9224002615577585745928) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930637) (lf 135247849963540) (lf 68727060930637) (lf 68727060930637)) (lf 3359055))) (node (node (node (lf 900803498022609028) (lf 6346391609265000529936) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102816619602099) (lf 9372081028500401651824) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432137) (lf 675616911396077580) (lf 14027432137) (lf 14027432137)) (node (lf 136905775554777) (lf 9076680887656518287410) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013723795) (lf 9371783744745506291740) (lf 12013723795) (lf 12013723795)) (node (lf 8120639529) (lf 1157562552718147598) (lf 8120639529) (lf 8120639529)) (node (lf 14564384969) (lf 675618010907705358) (lf 14564384969) (lf 14564384969)) (lf 3227907)) (node (node (lf 14832345229) (lf 9371900847131911159852) (lf 14832345229) (lf 14832345229)) (node (lf 499761) (lf 1157560357318737988) (lf 499761) (lf 499761)) (node (lf 1826977) (lf 801723200399654932) (lf 1826977) (lf 1826977)) (lf 3162411)) (node (node (lf 128104447402121) (lf 8855355991966666555450) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 891787497707831304) (lf 128107132035271) (lf 128107132035271)) (node (lf 13503584176538449985582) (lf 8560090973405255712790) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 7600977371862391160848) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412501) (lf 1157552656710696968) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852499029) (lf 675616917167456268) (lf 7852499029) (lf 7852499029)) (node (lf 13946306040904549089338) (lf 891820485741428804) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1252047979033067543) (lf 9371765731446508404766) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4228341811) (lf 801729254424723478) (lf 4228341811) (lf 4228341811)) (node (lf 1827035) (lf 675618016679084046) (lf 1827035) (lf 1827035)) (lf 3293449)) (node (node (lf 8191210140627843072142) (lf 9297996778346138517550) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105505) (lf 1126008767151816774) (lf 2105505) (lf 2105505)) (node (lf 16443580645) (lf 1107976775717404692) (lf 16443580645) (lf 16443580645)) (lf 3375413)) (node (node (lf 1342130966160048138) (lf 9298239979323086733370) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 15772377293) (lf 7231871349203642138632) (lf 15772377293) (lf 15772377293)) (node (lf 16577880243) (lf 9002902903167637831702) (lf 16577880243) (lf 16577880243)) (lf 3244397))) (node (node (node (lf 25840603766799) (lf 6420241640352802766872) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638307680295) (lf 891801246301208588) (lf 34638307680295) (lf 34638307680295)) (node (lf 134155184283844) (lf 801717706734059532) (lf 134155184283844) (lf 134155184283844)) (node (lf 114852675792886373586534460) (lf 9076897070334237114436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 963870386419851410) (lf 8043618178033072422952) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107381) (lf 891803990382395425) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 8560090969007209201678) (lf 16980353237) (lf 16980353237)) (lf 3326229)) (node (node (lf 15369412781) (lf 9298239972726016966702) (lf 15369412781) (lf 15369412781)) (node (lf 1026932878649892996) (lf 141304022384750) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835670185) (lf 1126007667169984532) (lf 136904835670185) (lf 136904835670185)) (lf 3260741)) (node (node (lf 7449468967) (lf 9372026965513663807564) (lf 7449468967) (lf 7449468967)) (node (lf 13758931085) (lf 882780301003620360) (lf 13758931085) (lf 13758931085)) (node (lf 9298276040563618513076) (lf 7305712385186817523750) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3342709))))) (node (node (node (node (node (lf 1196164) (lf 3375481) (lf 1196164) (lf 1196164)) (node (lf 105015105872015) (lf 9371909873022863589454) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 8560181037701221892104) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 882796793678037030) (lf 2023543) (lf 2023543))) (node (node (lf 43433863667727) (lf 7896017195049270280216) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258007) (lf 88520082178060) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376054855) (lf 7305793435686459179020) (lf 6376054855) (lf 6376054855)) (node (lf 2089087) (lf 9076843028238220197958) (lf 2089087) (lf 2089087))) (node (node (lf 84628054252200188107210772) (lf 7822320299542938452008) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 91270270533670) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 8560172033800502018062) (lf 6376087639) (lf 6376087639)) (lf 3326231)) (node (node (lf 125355869667460) (lf 7896026217641687826484) (lf 125355869667460) (lf 125355869667460)) (node (lf 1468220762757857351) (lf 630578715964833800) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1117024664621220008) (lf 1107994367903711252) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3227975))) (node (node (node (lf 84122371432581) (lf 3506559) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686313) (lf 9372026971011221946454) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 5534662810227242549260) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 1107976775717978150) (lf 2039929) (lf 2039929))) (node (node (lf 26939175854089) (lf 9372080980121890029592) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010591510958326464662) (lf 891801246435426318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568621101206) (lf 9076842996352382992396) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1056893) (lf 1099005860212752488) (lf 1056893) (lf 1056893))) (node (node (lf 102265185861778) (lf 9297978762848117375020) (lf 102265185861778) (lf 102265185861778)) (node (lf 17114325179) (lf 1157562555134066738) (lf 17114325179) (lf 17114325179)) (node (lf 9371950412022486253726) (lf 9224416950041839468558) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162407)) (node (node (lf 57727112241161) (lf 9371873831031705026614) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 7305550239107557474312) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314407980) (lf 6567788570245471715350) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3277139))) (node (node (node (lf 106507) (lf 7822176171160722800656) (lf 106507) (lf 106507)) (node (lf 133603213631667) (lf 141303753916449) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174948497) (lf 1044912086343385100) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302812360888) (lf 9002902918560800620594) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46732801187861) (lf 9372026939125384740892) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639129) (lf 108862456250388) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 1044913185855012878) (lf 14564368537) (lf 14564368537)) (lf 3318163)) (node (node (lf 10551816850933027094542) (lf 9372026947921477763116) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1564833) (lf 1044943976006484038) (lf 1564833) (lf 1564833)) (node (lf 1777873) (lf 82470754238484) (lf 1777873) (lf 1777873)) (lf 3326251)) (node (node (lf 15637749897) (lf 8855364999165921312826) (lf 15637749897) (lf 15637749897)) (node (lf 128107668906181) (lf 1107960283042840584) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722695729) (lf 9224173760060007530518) (lf 62129722695729) (lf 62129722695729)) (lf 3162467))) (node (node (node (lf 112711552835717) (lf 9372026932528314974224) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025331) (lf 1125988426656464904) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327672045637) (lf 6567788564747913576460) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372081034555501002938) (lf 1044942873072304196) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 100615985504407) (lf 7896134291938117009438) (lf 100615985504407) (lf 100615985504407)) (node (lf 138001394393267) (lf 141297311383574) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369947) (lf 6567788565847425204238) (lf 8389369947) (lf 8389369947)) (lf 3244303)) (node (node (lf 1319071) (lf 9298086850338686091310) (lf 1319071) (lf 1319071)) (node (lf 178125984563269) (lf 1157560359734657128) (lf 178125984563269) (lf 178125984563269)) (node (lf 1876165) (lf 97863783038996) (lf 1876165) (lf 1876165)) (lf 3350935)) (node (node (lf 7315267629) (lf 9371864833728054919240) (lf 7315267629) (lf 7315267629)) (node (lf 15705260238) (lf 9076545756577952743432) (lf 15705260238) (lf 15705260238)) (node (lf 68727597867061) (lf 9076843001849941131286) (lf 68727597867061) (lf 68727597867061)) (lf 3342703)))) (node (node (node (node (lf 1155205) (lf 3473785) (lf 1155205) (lf 1155205)) (node (lf 855780697969049742) (lf 9298239990318203011150) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197523471) (lf 9076689871766028861448) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826975031351) (lf 9224254833649393369126) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 96217938927759) (lf 7822320290746845429784) (lf 96217938927759) (lf 96217938927759)) (node (lf 101717107957927) (lf 1107974028415385612) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839052823) (lf 9002893890470824935436) (lf 5839052823) (lf 5839052823)) (node (lf 69827243663455) (lf 1107994367904022598) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 828750302635278472) (lf 9298113868637915480104) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980091037) (lf 1157562554328760358) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 9076680867865308987406) (lf 6376054815) (lf 6376054815)) (lf 3490073)) (node (node (lf 1324087980348211239) (lf 9371864822732938641460) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118211393167559) (lf 7231754255613330292744) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255283307) (lf 1099005860212703252) (lf 8255283307) (lf 8255283307)) (lf 3375433))) (node (node (node (lf 110511187370117) (lf 8043465042451602014224) (lf 110511187370117) (lf 110511187370117)) (node (lf 16174686377) (lf 9298239996915272777818) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 7305550241306580729868) (lf 7583965257) (lf 7583965257)) (node (lf 66528306077785) (lf 9224471006431507546150) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 82209907429036952849055752) (lf 8043492070646436053020) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 141296774512654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 1107962482066817036) (lf 5973401673) (lf 5973401673)) (node (lf 2105597) (lf 135247849963628) (lf 2105597) (lf 2105597))) (node (node (lf 119859250970770) (lf 9371783753541599313964) (lf 119859250970770) (lf 119859250970770)) (node (lf 12819226783) (lf 107762944933956) (lf 12819226783) (lf 12819226783)) (node (lf 1056861) (lf 1125977980356362254) (lf 1056861) (lf 1056861)) (lf 3309863)) (node (node (lf 10920940896786848227336) (lf 9298122883533751631926) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 57730333745161) (lf 9002650693891923230728) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574799) (lf 747680008763654166) (lf 69826572574799) (lf 69826572574799)) (lf 3424597))) (node (node (node (lf 42333143932939) (lf 7527055287578597376016) (lf 42333143932939) (lf 42333143932939)) (node (lf 1089973376486105234) (lf 141296371138568) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 22683533396) (lf 1107962482066096140) (lf 22683533396) (lf 22683533396)) (node (lf 2056315) (lf 1044932977467654194) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 8043555122140730982430) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 10805428244) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 1107963581577723918) (lf 1794139) (lf 1794139)) (lf 3449251)) (node (node (lf 86441664369572614550765582) (lf 9297969756748374245422) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 141300532625478) (lf 1548449) (lf 1548449)) (node (lf 1712289) (lf 801731996492808212) (lf 1712289) (lf 1712289)) (lf 3506477)) (node (node (lf 3959791627) (lf 8855401027962940342330) (lf 3959791627) (lf 3959791627)) (node (lf 7969930299079227113608) (lf 7231799291609604079624) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140753663492304) (lf 882787997719232534) (lf 140753663492304) (lf 140753663492304)) (lf 3309923))) (node (node (node (lf 918828891648401540) (lf 9371648634557661675544) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16443187381) (lf 141296639574028) (lf 16443187381) (lf 16443187381)) (node (lf 102762974726248130400518164) (lf 747674511205515276) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2072701) (lf 107759522381892) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532435) (lf 9372026940224896368670) (lf 118208171532435) (lf 118208171532435)) (node (lf 16845856947) (lf 1157560354231730198) (lf 16845856947) (lf 16845856947)) (node (lf 6241755165) (lf 747675610717143054) (lf 6241755165) (lf 6241755165)) (lf 3440913)) (node (node (lf 12148121769) (lf 9371900848231422787630) (lf 12148121769) (lf 12148121769)) (node (lf 125907840344261) (lf 141303619682412) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129453998121) (lf 1125997771565187092) (lf 62129453998121) (lf 62129453998121)) (lf 3473729)) (node (node (lf 11879686285) (lf 9371909869724328706120) (lf 11879686285) (lf 11879686285)) (node (lf 59928551661581) (lf 8560090965708674318344) (lf 59928551661581) (lf 59928551661581)) (node (lf 1675407239156768820) (lf 1107967979624955926) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3457393)))) (node (node (node (node (lf 22541666230281) (lf 3244411) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703085) (lf 9371909876321398472788) (lf 7583703085) (lf 7583703085)) (node (lf 14966972615) (lf 9076842994153359736840) (lf 14966972615) (lf 14966972615)) (node (lf 1684415537855774774) (lf 9002902911963730853926) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 113260302041231) (lf 7896161310237346398232) (lf 113260302041231) (lf 113260302041231)) (node (lf 105015642841255) (lf 88520215658510) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415303) (lf 891789699281633292) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578889919) (lf 1126008766681956422) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10671595667) (lf 9298239969427482083368) (lf 10671595667) (lf 10671595667)) (node (lf 4228309039) (lf 1157552659529269298) (lf 4228309039) (lf 4228309039)) (node (lf 14967070927) (lf 891790798927478798) (lf 14967070927) (lf 14967070927)) (lf 3440925)) (node (node (lf 100617059377319) (lf 9298276004821570879540) (lf 100617059377319) (lf 100617059377319)) (node (lf 14362935495) (lf 630578722004631560) (lf 14362935495) (lf 14362935495)) (node (lf 1007723) (lf 134148204101652) (lf 1007723) (lf 1007723)) (lf 3391821))) (node (node (node (lf 110512261177481) (lf 7600761199080276983824) (lf 110512261177481) (lf 110512261177481)) (node (lf 168228903354419) (lf 9372081016405773746266) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448521) (lf 9002650696090946486284) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445145505848) (lf 882803390747803698) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674638256168252850312) (lf 9297942725255005323292) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639543) (lf 1157559254183215118) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 1125976880844750860) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 1126035154961088622) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020239958028) (lf 9298077842039919706156) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516153) (lf 1157559257807093828) (lf 516153) (lf 516153)) (node (lf 1827033) (lf 9076897040647423164430) (lf 1827033) (lf 1827033)) (lf 3457321)) (node (node (lf 15637749927) (lf 9372080996614564446262) (lf 15637749927) (lf 15637749927)) (node (lf 119310502125765) (lf 747672307484491784) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503584177088541573198) (lf 9224119716864478986262) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 9371765723749927010320) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864371) (lf 882780302412906504) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852466261) (lf 7231799293808627335180) (lf 7852466261) (lf 7852466261)) (node (lf 69827243499579) (lf 1125997771565678642) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 47832447049751) (lf 7600878300367170224158) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 141304022384660) (lf 1531963) (lf 1531963)) (node (lf 16846135515) (lf 7231799294908138962958) (lf 16846135515) (lf 16846135515)) (lf 3383707)) (node (node (lf 12819095695) (lf 7600896323561772761134) (lf 12819095695) (lf 12819095695)) (node (lf 2105529) (lf 1157560357452955718) (lf 2105529) (lf 2105529)) (node (lf 1990885) (lf 91266713174036) (lf 1990885) (lf 1990885)) (lf 3277107)) (node (node (lf 7181131787) (lf 9298140900131284402234) (lf 7181131787) (lf 7181131787)) (node (lf 8560262142083443753096) (lf 675614718278418440) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846332147) (lf 8560181045397803286550) (lf 16846332147) (lf 16846332147)) (lf 3309929))) (node (node (node (lf 1171471) (lf 8043492068447412797464) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 801729253753634828) (lf 31339772796967) (lf 31339772796967)) (node (lf 120960776315076) (lf 7231925394598193938444) (lf 120960776315076) (lf 120960776315076)) (node (lf 114852675792889672658419772) (lf 1098986069003452484) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 963857191877664914) (lf 7379508369780556333096) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094009373) (lf 882796790993436705) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 9224119712466432475150) (lf 16980353243) (lf 16980353243)) (lf 3178773)) (node (node (lf 15369412777) (lf 9298140893534214635566) (lf 15369412777) (lf 15369412777)) (node (lf 117111747289221) (lf 141303753916526) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621357445551554600) (lf 107759522054164) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178821)) (node (node (lf 3288719399) (lf 9372081006510169096264) (lf 3288719399) (lf 3288719399)) (node (lf 14027432133) (lf 9224173752363426136072) (lf 14027432133) (lf 14027432133)) (node (lf 139104933028021) (lf 1125982378402889750) (lf 139104933028021) (lf 139104933028021)) (lf 3178869)))) (node (node (node (node (lf 1188972293469110281) (lf 3416479) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879702701) (lf 9298276022413756923988) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378695822) (lf 1125974681821478920) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1144050661371822262) (lf 9076843010646034153510) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1187857) (lf 9371909843336049639448) (lf 1187857) (lf 1187857)) (node (lf 135801968418967) (lf 1157516373229092878) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976533143) (lf 9224263826554996965388) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153061709118423230) (lf 127550731681896) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14698127507) (lf 7527055302971760164908) (lf 14698127507) (lf 14698127507)) (node (lf 8523341871) (lf 1098976176418750514) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 1044913186124136462) (lf 14967038111) (lf 14967038111)) (lf 3359007)) (node (node (lf 12215238823) (lf 9371846809433940754486) (lf 12215238823) (lf 12215238823)) (node (lf 48933166964805) (lf 639585915219591176) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930605) (lf 137447141654548) (lf 68727060930605) (lf 68727060930605)) (lf 3539279))) (node (node (node (lf 900812294115631236) (lf 6715326490739862650896) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 100617462112403) (lf 9372081032898448162936) (lf 100617462112403) (lf 100617462112403)) (node (lf 16174948557) (lf 747674506507747340) (lf 16174948557) (lf 16174948557)) (node (lf 136905775554745) (lf 9224254840246463135794) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1466515) (lf 7822320292945868685340) (lf 1466515) (lf 1466515)) (node (lf 8120639513) (lf 141298384551956) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 747675606019375118) (lf 16711885015) (lf 16711885015)) (lf 3252619)) (node (node (lf 990895282853224588) (lf 8855401020266358947884) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 1126007667169984545) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810649) (lf 882787994900283412) (lf 1810649) (lf 1810649)) (lf 3195179)) (node (node (lf 11879653513) (lf 9298077849736501100602) (lf 11879653513) (lf 11879653513)) (node (lf 119310502125705) (lf 1044909887320129544) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856946281) (lf 801723204292198422) (lf 62129856946281) (lf 62129856946281)) (lf 3473761))) (node (node (node (lf 112710479126669) (lf 9371864802941729341456) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864341) (lf 141296371859464) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820693) (lf 675616917301673996) (lf 6241820693) (lf 6241820693)) (node (lf 140204578791611) (lf 9002902928456405270596) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1252047979033116695) (lf 7896044219945569435678) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 67624193450035) (lf 882794047717539862) (lf 67624193450035) (lf 67624193450035)) (node (lf 2056411) (lf 675618016813301774) (lf 2056411) (lf 2056411)) (lf 3326217)) (node (node (lf 270367) (lf 9371783754641110941742) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 1157562556476244038) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15638241477) (lf 1125991174495322132) (lf 15638241477) (lf 15638241477)) (lf 3391797)) (node (node (lf 1342130966965354506) (lf 9372026955618059157562) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 15772377295) (lf 7305658325498614562824) (lf 15772377295) (lf 15772377295)) (node (lf 16846315699) (lf 9076689879462610255894) (lf 16846315699) (lf 16846315699)) (lf 3309933))) (node (node (node (lf 43432789811215) (lf 6862963498122637312024) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638307680279) (lf 1044923633632083980) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098999269854716100) (lf 801717706868277260) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139105067245757) (lf 9224471022924181962820) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1253401) (lf 8855274917277769089064) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 891803994342080550) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 801718806245687310) (lf 14832803997) (lf 14832803997)) (lf 3162391)) (node (node (lf 15369347205) (lf 9372026949020989390894) (lf 15369347205) (lf 15369347205)) (node (lf 1026937276696404100) (lf 1157560360539963508) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1117024664621449416) (lf 1044943972181000212) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3293509)) (node (node (lf 7449468943) (lf 9372062994310682837068) (lf 7449468943) (lf 7449468943)) (node (lf 14832738445) (lf 882780301137838088) (lf 14832738445) (lf 14832738445)) (node (lf 9298276040563618382004) (lf 8560090982201348735014) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3211639))))) (node (node (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 104465417232550) (lf 9298140911126400680014) (lf 104465417232550) (lf 104465417232550)) (node (lf 61028331806791) (lf 891787500258377736) (lf 61028331806791) (lf 61028331806791)) (node (lf 69827109511255) (lf 882796793812254758) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9961448981879765196810) (lf 7896026202248525037592) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 34638307581975) (lf 141296640311308) (lf 34638307581975) (lf 34638307581975)) (node (lf 7986733143) (lf 8560172032700990390284) (lf 7986733143) (lf 7986733143)) (node (lf 69827243729007) (lf 9224416980828165046342) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 84628054252200188107210760) (lf 9371846801737359360040) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 141298385141798) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 882783599538503694) (lf 6376087631) (lf 6376087631)) (lf 3408153)) (node (node (lf 125356406538372) (lf 9371765743541136310324) (lf 125356406538372) (lf 125356406538372)) (node (lf 179225630408775) (lf 5534653800828964536328) (lf 179225630408775) (lf 179225630408775)) (node (lf 9150666052578913616040) (lf 1126008766681628692) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260743))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686289) (lf 9298276023513268551766) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 6124958620587021942796) (lf 5436448841) (lf 5436448841)) (node (lf 66528440393833) (lf 1098969576329035814) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44531361882121) (lf 6346391615862070296604) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 1044923633766301710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270018969750) (lf 9224416948942327840780) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1056889) (lf 1126027458379628648) (lf 1056889) (lf 1056889))) (node (node (lf 119857371906194) (lf 9371765739143089799212) (lf 119857371906194) (lf 119857371906194)) (node (lf 12819292335) (lf 891820489163980868) (lf 12819292335) (lf 12819292335)) (node (lf 778333) (lf 78072708431886) (lf 778333) (lf 778333)) (lf 3211559)) (node (node (lf 57728185999369) (lf 9371900852629469298742) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 8559928836122088685576) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429734148749316948012) (lf 7231871356900223533078) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3293523))) (node (node (node (lf 122891) (lf 6420241635954756255760) (lf 122891) (lf 122891)) (node (lf 837769598330101906) (lf 1157502079175065608) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 6107619413) (lf 76973061865484) (lf 6107619413) (lf 6107619413)) (node (lf 9445854497302812229816) (lf 9076689894855773044786) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1243039678521868309) (lf 9372062967922403770396) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622839) (lf 141300532297748) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 78072573493262) (lf 16711885001) (lf 16711885001)) (lf 3326211)) (node (node (lf 10551960966121102950414) (lf 9372062976718496792620) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 2105535) (lf 1157552660871446598) (lf 2105535) (lf 2105535)) (node (lf 2105561) (lf 1098960780235292692) (lf 2105561) (lf 2105561)) (lf 3375405)) (node (node (lf 8560118009301034123400) (lf 9298086856935755857978) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502109321) (lf 1125974681820758024) (lf 119310502109321) (lf 119310502109321)) (node (lf 111225898279995991998988336) (lf 7305793441184017317910) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3195235))) (node (node (node (lf 112711552966797) (lf 9372080975723843518480) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058227) (lf 1157562552315494408) (lf 12685058227) (lf 12685058227)) (node (lf 51132995510293) (lf 7231871351402665394188) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372081034554964132026) (lf 9003056050843736145988) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 118208171548823) (lf 8043735266125826129950) (lf 118208171548823) (lf 118208171548823)) (node (lf 16845873339) (lf 88520753266710) (lf 16845873339) (lf 16845873339)) (node (lf 8389369941) (lf 7231871352502177021966) (lf 8389369941) (lf 8389369941)) (lf 3326223)) (node (node (lf 1319069) (lf 9371873826633658515502) (lf 1319069) (lf 1319069)) (node (lf 178126521434181) (lf 1157562558757945448) (lf 178126521434181) (lf 178126521434181)) (node (lf 1908841) (lf 97863917256724) (lf 1908841) (lf 1908841)) (lf 3375425)) (node (node (lf 4094009357) (lf 9298113886230101524552) (lf 4094009357) (lf 4094009357)) (node (lf 1679437) (lf 9224119709167897591816) (lf 1679437) (lf 1679437)) (node (lf 66528305913909) (lf 9224416954439885979670) (lf 66528305913909) (lf 66528305913909)) (lf 3375473)))) (node (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 104465350049934) (lf 9372026966613175435342) (lf 104465350049934) (lf 104465350049934)) (node (lf 12322920488879407095822) (lf 9224263824355973709832) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1684415537923154006) (lf 8560181054193896308774) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 113811198713999) (lf 9371864807339775852568) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669491) (lf 1157560353560641548) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667543) (lf 9076680866765797359628) (lf 7986667543) (lf 7986667543)) (node (lf 69827243663423) (lf 1126008766681940038) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 972878685320454294) (lf 9371909852132142661672) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 9298010295745849426076) (lf 882803394304573490) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6375989279) (lf 9224254820455253835790) (lf 6375989279) (lf 6375989279)) (lf 3522841)) (node (node (lf 161631296618535) (lf 9371909858729212428340) (lf 161631296618535) (lf 161631296618535)) (node (lf 117661570236615) (lf 7305541231908302716936) (lf 117661570236615) (lf 117661570236615)) (node (lf 893035) (lf 1108013059601661972) (lf 893035) (lf 893035)) (lf 3457353))) (node (node (node (lf 110512261111941) (lf 9371630615761105649680) (lf 110512261111941) (lf 110512261111941)) (node (lf 16174686353) (lf 9372026973210245202010) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 8559928838321111941132) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445950943320) (lf 9224480013630762303526) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 79724190736521) (lf 9371720694350722990108) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 88520216395790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 1125976880844734476) (lf 8120901719) (lf 8120901719)) (node (lf 2105593) (lf 137447141654636) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 7896107278036934131756) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 141300398391364) (lf 17114325167) (lf 17114325167)) (node (lf 729169) (lf 1098956382189502478) (lf 729169) (lf 729169)) (lf 3326247)) (node (node (lf 11879653543) (lf 9371909859828724056118) (lf 11879653543) (lf 11879653543)) (node (lf 99135754527527676485877768) (lf 9076437670186895654920) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826572574767) (lf 747680008897871894) (lf 69826572574767) (lf 69826572574767)) (lf 3359067))) (node (node (node (lf 24740957921293) (lf 9297942718657935556624) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376620322962) (lf 801729253485199368) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 22683533398) (lf 1125976880844013580) (lf 22683533398) (lf 22683533398)) (node (lf 69827377979483) (lf 9076843017243103920178) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 30238650343447) (lf 6715425577628246376478) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416524441) (lf 17247879188) (lf 12416524441) (lf 12416524441)) (node (lf 8255152219) (lf 1125977980355641358) (lf 8255152219) (lf 8255152219)) (lf 3482023)) (node (node (lf 10671546511) (lf 7896026214343152943150) (lf 10671546511) (lf 10671546511)) (node (lf 2105533) (lf 1098987171535028294) (lf 2105533) (lf 2105533)) (node (lf 9445732885817342951584) (lf 882796790993436692) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162419)) (node (node (lf 3959808011) (lf 9298122885732774887482) (lf 3959808011) (lf 3959808011)) (node (lf 8560226109437932765320) (lf 7305586267904576503816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140753663295664) (lf 9002893895968383074326) (lf 140753663295664) (lf 140753663295664)) (lf 3342691))) (node (node (node (lf 918828892453732493) (lf 6641539518842936737816) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443220149) (lf 725162012774154252) (lf 16443220149) (lf 16443220149)) (node (lf 134704738771141) (lf 9002758782482003574796) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727732084845) (lf 1098986069003436100) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 118209782145171) (lf 9298275992726942973982) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126004373065261234) (lf 1125988427595989014) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8389369885) (lf 747675610851360782) (lf 8389369885) (lf 8389369885)) (lf 3457297)) (node (node (lf 11611218053) (lf 9150548926545760272430) (lf 11611218053) (lf 11611218053)) (node (lf 112713432342661) (lf 141303753916524) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500509225) (lf 891820483057057812) (lf 66527500509225) (lf 66527500509225)) (lf 3506497)) (node (node (lf 12684992653) (lf 9298239987019668127816) (lf 12684992653) (lf 12684992653)) (node (lf 12249052440094493409292) (lf 801715507710803976) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1675405039931916340) (lf 1125982378402873366) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3482023)))) (node (node (node (node (lf 40133852274697) (lf 3342715) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670225) (lf 9150666041026793046100) (lf 3288670225) (lf 3288670225)) (node (lf 13893165199) (lf 9224416946743304585224) (lf 13893165199) (lf 13893165199)) (node (lf 136905775308983) (lf 9076689888258703278118) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113261375783055) (lf 9150539907251877609496) (lf 113261375783055) (lf 113261375783055)) (node (lf 135802505322675) (lf 141296773791758) (lf 135802505322675) (lf 135802505322675)) (node (lf 119311441649815) (lf 891789699415851020) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118619870) (lf 9076897071433748742214) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12550660253) (lf 9372026945722454507560) (lf 12550660253) (lf 12550660253)) (node (lf 4228309023) (lf 97867340283954) (lf 4228309023) (lf 4228309023)) (node (lf 17114587355) (lf 9002902898769591320590) (lf 17114587355) (lf 17114587355)) (lf 3473693)) (node (node (lf 100067236446375) (lf 9372080995515052818484) (lf 100067236446375) (lf 100067236446375)) (node (lf 14362984647) (lf 9002641686692668473352) (lf 14362984647) (lf 14362984647)) (node (lf 2056427) (lf 137447141638164) (lf 2056427) (lf 2056427)) (lf 3457357))) (node (node (node (lf 110512261243017) (lf 8043483056850111528976) (lf 110512261243017) (lf 110512261243017)) (node (lf 168229171789875) (lf 9298276037806919712880) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948559) (lf 9076437672385918910476) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955257345633878072) (lf 882803390882021426) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252833928) (lf 7896026204447548293148) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825639449) (lf 1107974028549603342) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 9076897039547911536652) (lf 8120901657) (lf 8120901657)) (lf 3195139)) (node (node (lf 85837127663781805736230924) (lf 9371864818334892130348) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516145) (lf 1107993268392067105) (lf 516145) (lf 516145)) (node (lf 1827025) (lf 9224480000436622770190) (lf 1827025) (lf 1827025)) (lf 3506473)) (node (node (lf 128104984289447) (lf 8855337977568157040698) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 801715503818244104) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503584177088541573166) (lf 7231925400095752077334) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3375457))) (node (node (node (lf 9887797121270329483274) (lf 9371783738148436525072) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 33538661834773) (lf 1157532865501102088) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973385237) (lf 7305586270103599759372) (lf 5973385237) (lf 5973385237)) (node (lf 13946306041455445884986) (lf 8560181070686570725444) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1252030385236410391) (lf 7896026205547059920926) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124083) (lf 747686058896179222) (lf 4094124083) (lf 4094124083)) (node (lf 1810651) (lf 7305586271203111387150) (lf 1810651) (lf 1810651)) (lf 3178761)) (node (node (lf 14966579343) (lf 8043618181331607306286) (lf 14966579343) (lf 14966579343)) (node (lf 1450145) (lf 1126008766681628705) (lf 1450145) (lf 1450145)) (node (lf 1990891) (lf 91266847391764) (lf 1990891) (lf 1990891)) (lf 3309875)) (node (node (lf 1342104577880981514) (lf 9371927876426256826426) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 14698537165) (lf 9076473698983914684424) (lf 14698537165) (lf 14698537165)) (node (lf 16443662515) (lf 891795196839772182) (lf 16443662515) (lf 16443662515)) (lf 3342697))) (node (node (node (lf 17043571204107) (lf 8855148807692109463576) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424767508531) (lf 1157522970164740108) (lf 65424767508531) (lf 65424767508531)) (node (lf 134155184308437) (lf 7305712370893166362636) (lf 134155184308437) (lf 134155184308437)) (node (lf 114852675792889672658288700) (lf 1107993268392411204) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 963870386017198226) (lf 9371765736944066543656) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107757) (lf 882796795087323174) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 7231925395697705566222) (lf 14832853149) (lf 14832853149)) (lf 3277077)) (node (node (lf 15369314437) (lf 9371927869829187059758) (lf 15369314437) (lf 15369314437)) (node (lf 1026937276964864197) (lf 137449758998638) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1621361843598065704) (lf 1098986069003108372) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195205)) (node (node (lf 7449485359) (lf 9371900864724097204300) (lf 7449485359) (lf 7449485359)) (node (lf 14027432077) (lf 7305793433487435923464) (lf 14027432077) (lf 14027432077)) (node (lf 136905641074869) (lf 9224480004834669281302) (lf 136905641074869) (lf 136905641074869)) (lf 3277173)))) (node (node (node (node (lf 1188989885655154697) (lf 3473789) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879702697) (lf 9372081013107238862932) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 1107960283043577864) (lf 5436465229) (lf 5436465229)) (node (lf 1117028513516011702) (lf 9224416963235979001894) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 9346855575561) (lf 9372026936926361485336) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 801729253887852558) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 1044912086612508684) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061708849987774) (lf 1099005860212736104) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14698373277) (lf 8855220876281263800364) (lf 14698373277) (lf 14698373277)) (node (lf 12819325111) (lf 1157559256599134258) (lf 12819325111) (lf 12819325111)) (node (lf 17114587343) (lf 1044913186258354190) (lf 17114587343) (lf 17114587343)) (lf 3408159)) (node (node (lf 1384489) (lf 9371864823832450269238) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 5534662808028219293704) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129722466349) (lf 1108019656671526932) (lf 62129722466349) (lf 62129722466349)) (lf 3162451))) (node (node (node (lf 900812294652502148) (lf 7526983229984559317008) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 133602945179827) (lf 141302814277665) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027432081) (lf 801717702841499660) (lf 14027432081) (lf 14027432081)) (node (lf 136905775456473) (lf 8560181060790966075442) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29139004497941) (lf 9371864809538799108124) (lf 29139004497941) (lf 29139004497941)) (node (lf 94300641405253634983526424) (lf 97867339808788) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564384921) (lf 801718802353127438) (lf 14564384921) (lf 14564384921)) (lf 3260675)) (node (node (lf 1302559) (lf 9150548925446248644652) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 1126007669787672644) (lf 1564861) (lf 1564861)) (node (lf 1810641) (lf 891795194289242132) (lf 1810641) (lf 1810641)) (lf 3244331)) (node (node (lf 15637815465) (lf 9371864826031473524794) (lf 15637815465) (lf 15637815465)) (node (lf 128106595147913) (lf 74774038609928) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856946257) (lf 801723204426416150) (lf 62129856946257) (lf 62129856946257)) (lf 3490145))) (node (node (node (lf 112711552868493) (lf 7896161305839299887120) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716799950966136882) (lf 88519813742600) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7852433477) (lf 9002686724887965515788) (lf 7852433477) (lf 7852433477)) (node (lf 140204578660539) (lf 9076689904751377694788) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 87421443301523) (lf 9297996769550045495326) (lf 87421443301523) (lf 87421443301523)) (node (lf 8254906427) (lf 1157533965952270358) (lf 8254906427) (lf 8254906427)) (node (lf 1810525) (lf 9002686725987477143566) (lf 1810525) (lf 1810525)) (lf 3178765)) (node (node (lf 270365) (lf 9298077843139431333934) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 141302814310504) (lf 1613893) (lf 1613893)) (node (lf 1908965) (lf 882803388063301652) (lf 1908965) (lf 1908965)) (lf 3424565)) (node (node (lf 1342130966965370890) (lf 9298276008120105762874) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 14631420108) (lf 8560036922513145774088) (lf 14631420108) (lf 14631420108)) (node (lf 1126035163149394098) (lf 9224263832052555104278) (lf 1126035163149394098) (lf 1126035163149394098)) (lf 3211631))) (node (node (node (lf 43433863553039) (lf 9371720692151699734552) (lf 43433863553039) (lf 43433863553039)) (node (lf 65425170161715) (lf 1157552656979132428) (lf 65425170161715) (lf 65425170161715)) (node (lf 1761367) (lf 9002812825677532119052) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975676) (lf 9224480030123436720196) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 13745439023113) (lf 9150422822457658785832) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 1157533967026012198) (lf 12685107357) (lf 12685107357)) (node (lf 16980353229) (lf 801718806379905038) (lf 16980353229) (lf 16980353229)) (lf 3211543)) (node (node (lf 15369412741) (lf 9298276001523035996206) (lf 15369412741) (lf 15369412741)) (node (lf 1026937276964839556) (lf 1157562559563251828) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1117024664621449384) (lf 108858899480596) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3342661)) (node (node (lf 61026049777679) (lf 9372081008709192351820) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 9002893888271801679880) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150688575524852891828) (lf 9002812839971183280166) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p31147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23dc01a8855006e222c0178fc10a96150408d840306d60db433a899b124e013c77fcf991171266e35586b113621abc4d9856b11ee1ab477f816d0c0519d635686ab136a1abc4d989a70bc61ac44d88a8315161674301816d124d046e35586b1136210c40b086ad136a1a8402480ad0dd61b2c389881b1f4a22e40338927000a02f408d859d05ee3cbc58c899b05c219d27d2c6ad0d563e944da49a58d561ac44d886ad136a152c2a089a50b3a166c493899f1f8e3f147df84030092017c03388551172058c10d84ef05f23eec3758fcf8d961c4c09a4fc78d561abc4d9854706b60d5415e8fc71f593f1635586af1366269c35689b50bc61ac44d889a50b3a249c7e28a5b14c6156c3018fcd82da15fa7e2c6ab0d5e26cc4d384b30d5a26d42f186a10c6e2034367873510121b3437686b1136226942cd899f0b3a249c2a585411f823eec201836d07922d8c0d6860302da23da7ddc04900be21540b18fba934b1aac35789b30d6226c435689b50d4229745af83bf07923f044d287eb0d9a20247e38fc5134e178c25986369f8b1aac35789b314ba3f1c5af83bf07922cbc5a5839908a23f142578fcb87120d9c7e4cee30f013f1e15d82bd11ee00dc4454fc594ba2d7c1df83c90d561ac44d88fc1134a1fac36688090d5e26cc35085470a8218dc7e1c5e108f9269635586b113621a842a585410a72172c21484230862267c4d28855080602bc20e4fc18432086c47b803510a93efe35586b113621ab44da836b133e166c52e83c916bd3ef610d8fbb886202b27dcc36b08e93ede45c806702793cbe35586af13661ab44da85470a8217842f18f2e9f6b0be427786370cf63ece4038fb1903a206a7d7cfab10aa00547d6c11311153eae2a5835b06b2017c05b477d8f6a1df27d4c16d130d3e5e03a820a9dff1ab435589b50d5e26cc4d385e31f2e3bfa7d3c6d30e1d3e9627782f902692b4e569862715913e8e58a82e116cd236e4d2850f11b53e865bf82e1163d3e7e7ad88069f3b0d947cdc5510eea20443e24eff8d560d3c2a0835b027a22e45688eff00093e5e3558f991f2e22e27ccc54106b60d3c09e4f978d56151c1ad8355069e02f405c8271021e2b444c380bf11153bfe355854706b60d5477f8009134e044c060888a9f2b2dac0fd8b029f27158c76fc5d71dbd3e461708f0c8f4b113c35fc0010f4a1f8c35f4f8f85da04927c6c14f024d3e2e2a58547001e001c1ea46b38002008c36b86b28e4b1c9436bc8110dad3e2639381929f0f18745b74f7f88763dfa7c2c11b00091efe29887bf08d93e0e0b382ff063e0d727c0c21d03e13dfe1b583cc9efb130423b4f7b886a14547bc854f07ae13041bf45d18d6217427bcc4f109e60dfa7bbc76906793b162a88ec503b53dd62de85b89ee709342eb84769ee30a144434f6f8ba618727b6c2811ab53dae36987c29ed31b3440447bf8f7220743d547998da21efc298474d89d616840f583f30e9a1f043cc46ff90261bfa7b3c4c70c913d962ae837c8af715ec3254f6382d204442a3835c8ebf04dc130871510161d7a7b0c5d90ab104360b4810c9e733ce437f47418fc61d027afc5dd0ab104460b481109ebb1e14372c7ff0dc9120e24484830a613d6e40e87129eb31aa42e4876d867a1fb43f7876c9eaf20743f447a38f463d563ff88148fcf158c2ac479b8fce208c3cd47d990221f627a9c6b50fb2168a7a8c727031d1f1e3e385509e9f1cac380c7e30e01283635886ad0d56284c2d78a0c91ff1ab448f895e91fb1ac435686ab130625f42cd896091f30d641a382068f131ac435788ff11f215a447e472f8f6a1e22364c72f089e1b243d44f4d808e07e40ef4f4b801a00127a4c6c90e893d1e364872e8f071cbc1c586c90f151ae635c878307151b8e40986e29e073c0c0c94efd85063bf477b4f458d621abc2be857f0732067c1c3818f0f121ed439646c18eaa1b047a1c6bf00013d0600580049e7f0e2c79ec44f1e771e0c79cc8130f413cde1b48f358eea1ad4799c6b300013cc62c585509e5f11dc4d34f2d88be3c5a795c5931d993ca676381d89e4f003c1fd837e9e4b3b8c3cf46f590221bd2791c25b159d3c862318ace9e3f17942f18f1d846e3c2c2264f1b8f6a1e9a3e5c7cb0aa13c662f48f178aa211343e5c7cb1e2b1f8c3d24f13876e15f2788c1fb03b53c3e0c687278aa21c9c40987c69e1b113c11c8f0b8f4e1ed43ab4f0983fe064a59dcb7d08be2cea783c2831ddf154477782389e0b003c0024f038e4e1ae43a882389e03030c5684eff8a8e1504008847c9dfb064c77dcebf0ea13be611a87510d721c9c0c84ef7850608e277ac7cb0aa11b7e40886de9de7096c778c551046e3bbe3e58eed8fc61d52775c1e11dd33b1c0ee4ee78c1a2602772c60b14213b7e35786ad04d617ea48fc6b10d5a3b7c48f46bb8d760002771c8110ee93b8605780969dbf1ac4356859f0b4225ea76ac19312433b54393491f9242166c48f46c58aa21f34361c6c50d86000276ec0bb00093b6e00380049db30e2c76bc7831dab1ae435bc6b700013b4e2a8838b1da31f1c767c8130f053b362a88ec503bd1cfe3ff873e8d7b1af4765c7c90aa13b2630d829d09453b1e2a88ec58e7e3b0e3ff87c89d831cf475fc8130e4d3af60fd8ae89d7707ec5b04eb9885a08642b685c89d6f152c2a3838d0795) (ReplayFast.packedGroup 6 0x27fc17986b113f6086c0b18201001a1a841aa8347096e050405f88bf0e621b2c3ae881b04be08c408b833d0ed61b3440486330c0a3e1400289bf017208cc154811a822f1aac35689ff0d42261c4718117023226fc4fc82dd09ca19da4c3c6ab06223e144df47318d5e1aac4fe82b90d5a27fc17986b113f6086c0b186a10ed20cf47c28005137e045418888e282831abc35589fd096e0ae435689ff05e61ac44fd84310436058c10080490d4214e41ad834704c21d7436586eb0e0e1da40548105067a01d4066814102b6238a100c359069e07c435586af13fa1ac44fd82010ad227942b5890911fa217435689ff0a820d6c1a789370b3a2a0c027873091fb152c1ad8359006a02da100c6ab0a820d6c1a78201130e1cc609e88be84031cc435586af13fa1ab44ff85470a820804399c5e308ee27da100cf2f0d621abc35589fd12120aec2c28fa504011cc67978fa50d561abc4fe86b10a820d6c1a785e1027a22fc4c389090b0a0aec100c6ab0d5a27fc1a7854106b604f445f82f909de057c2a383551366217410080131349080635886ab13f610c410c86ad13fe1a841ac8347035a1cc439986cb0d9a206c376876b0fd619ec055833d0b9201d4100820d11f926ce35886ab13f6086435789fd0d42152c1ad8359016e004c01981ad111e1cd425b86cf101a18da4c3c6ab1366263479786ad13fe1ac44fd854b06b60d640b68173038a24dc05b898710b93e962af86b10d5e06d42bf49b39e5e157c35786ab13fa1ab44ff86b106aa0d1c12885e513662db47c985fb1632174c2bf8b6f036a3e5e7cb8b0293671aac35689ff0d6227ec1ac834f13653e5e153828302353cbe1a783590d561ac44fd86ad13fe2d7c4d9c59d03e224da4d8cf9b06d11f163e285508be71aac56485f30cea27dc4d3c4611655269600a899c92c32dcc3558359068e081c58481fb12c1267e389881d0e0d2676089888e933712dc7da4987825e07842ce804f00e62a0a493c6b10d5e15fc01b857c91ef1ac43578b6311b707142c246038c6e0ec440685fd8fde1e3a2c3c6030aaa17f2273c6b10d5e05ec0b685868237046c27388558a8e150423b411b90aa156c35786b1023615f245cc54706b60d5476e810e90ab178435586b113621abc4d9811b133a15a425a86ad136a152c2a08b5f0b3a166c493899f11ee100c024805f00ce215445c88db130d23de35586b113621ab44da86af1366046c4ce856916be166c4cf83fb0d561ac44d886af1366046c4ce85690d5a26d45af859d124e222e1ac834f03e1139e35586b113621abc4d9811b133a15a435689b5134e178c273801106fa3d942b08b6289cf1ab435589b50d5e26cc4d385e30d6226c408d899d0ad2152c2a084e7133e100c024899b111623dc5b6499b8a82152c35586ad136a1ac44d8811b133a139c4cf840300921abc4d9856916be23de2ce892700be019c42a88b91336236e15d82b91f5223da445c6b10d5e156c2be44e78b360d84597411b8d561abc4d986b113621ab44da84e7133e166c08d89a70bc62db433a87e9965e118456546758ac20fce008837e8237152c08d80130a8e222c1e985670af20d7c35586b11362139c4cf84290d5a26d42cd84eb0d5e26cc350867500920fcc3ca87970d961b3c3f4881f0b960cec10a82190cf6249c47b85e51f51222e2bc835f0d561ac44d886ad136a139c4cf859b148210a4275811b00261abc4d986a106b20d541a383b716be15ac47b81c7033a19d402483f3134a1e5436586eb0f7214c4445885504363e5c054488b8d56152c1ad8359016a023c04688da8ceb1aac273899f0236004c2a5835b06b202dc33a88548af3151c2a0847489cf046c00986b10d5e152c2a3854109ce15e41b583d50afe156c23e45798d561ac44d884e711ee046c00986ad136a151c1ad83550af216747d789268af31ab435589b50d5e26cc4d385e30d6226c427388f70ad60f9c5af8b6d0ab63e92273c11b00261aac2a5854706b60d5427385790ace0f541b78acb0226222c07f8ae51dff02e4002457989ce3bfc5b683e716be15e47978fa587321aac35786ad0a8e14e430185f904a2174c2eb8b6f163208d43a786b50eea0d9459783b71696128424589ae9e5f151c2a08fb89dff1aac35789b30d5a26d42a385410bc2178c4d3836b08f9139e08d80130d561ac44d886ad136a152c2a385410b3a3f1c4938fab10aa139c20183d50092019c2b388b91336269c4d28fc3130d269608d80130d561abc4d9854706b60d5425b8fac930f1ab435589b505f213bc0b186af13661a844c3499b8d5a1aac4da82f909de058c35789b30d42178c25989878c6e3f3c40344e78d561ac44d886ad136a16744938fc70236004c35789b30d42151c2a0835b06aa0d3c1af836b134e178c25984e7130e159c31b88070d961eac2368113111603047db49878d5a1aac4da836b134e1abc4d985e306da1ac44d8859d124e05b43018b630b7a2dca08dc6ab0d5e26cc35889b10d5a26d42a58547134a159c2b588f7023629741ea859d0b361594493899f02da0dac4c386030bca298a08dc6ab0d6226c435789b3134a15ac47b86ad136a3f0401b8035111621540b084310236267c275859b0cea012405686eb0d961e541f846758d561ac44d886ad136a166c54180511dfd046e35586b113621abc4d989a50ad6)) (q (ReplayFast.packedGroup 6 0x1ac451c80e301c22894305811a805b00b401588be81df0ae40af84b7017e0412075c6ad0d561ac451d86af147201247d4889f02c212dc15e80ef132605041568141001a1aac35880eb11da3ea444f81611f0a07ac00289dd1032047418886d5145e1c74285814883d71ab435586b114761abc51c80ef13261794179800d0d423e1400289dd023a28bc27286530ced050635686ab0d621abc07780eb11da3ea444f8355068e033406880cf144a046c0a082a90c321cc40f585610bf5050635886ab1f52227c07588ed01a2289406681410a8e14e410884a481df03bc7c980ef001a1aac35880eb11da3ea444f841f000a02ec11e8fb515d5107e35586b10d5a28ec3578a390a8e15042f1847714350c6e5698ad084231abc355829b0353176c30e40ef82823e941aa834f04e2050435886ab0422152c18d854713ee0f4c0cc819b1ede245c07588ed0d5e28e47d4889f057a12dc0b086ad14761a841aa83470bc2158407782a90c0a174c30d86330bf20e34404836b141e1b3408b850f083e1eec7d740ef8282062c35586af0d6228e47d4889f057a12dc0b080cd01de219400a8217020e06a438587ef0e6903be56c8f0501de0e5a4fbc211001a3ea401c80af042205041ac834713ed3dbe108831b001a05047d4854b0a8e0d641a383d5007202bc4fbc20b033125f60b089f6863700347d4803f0e8d084635586b101d623b47d4889f06aa0d3c138816d0bc22514108811b019e1d7c18d876b817203ca3afc6af0d563dba18dc6ab0d5e1ac451c85470a722bb4252875e84231ab435586b114760bdc00680eb11da05043578a391f52227c15e84b702c21a841aa8347032a25f418d8211067a1dac36688090c66181477f82a895b3152c1ad8359011e02d2075c0eb01db02f47a540eb86aa0d1c0768ad9055203ac7a54ad995b23d2a0f5c6af0d5a151c2a081eb0e612b6635586b10c0a1abc51c8fa9113e0af425b816100921ab451d86a1022a231439884ef05f2178409a8f9f0c6503b635586b11f52227c35780ed0c3a174c398c6ad0d561ac451d86af1472151c2a08355069e09c423b873081db046c0768f4a855b231427780bf026e267c08240ed8d561abc3588a390a8e14e4156860b144a03b425242ad8d561ac47d4889f0a8e14e405c8aed094a3eda0a0c00d1dfe003435586b11f52227c1aa834f15b200140a082ad131b02f413842ad8d621aac2a3853906aa0d1c7c982ad054a046c0698a25131a12920a0c6b10d5e1ab435589930282158c15685fa82831ab435586b114761abc51c85e5017a0502156c6b10d56151c29c8355068e174c15684a51f553ede0698a249f6b033c08d473194361cc44c94ebd8aba15f256cc8f915b21aac3588ebd12f93ebe27585309f5b058408480ad0e131c2440586ec9f572894069811a9f533c0405c8f5700093e5e0fe8b069eaf151c1ad8355000e044a797c0b91e030d6c1aa8547021d3aee75d8b0093fb2bfc0fd8b4c93f72ccc0fd8af8911f15b444749078546187209bc2f9026d050658f8b0906aa0d1c57582a5028122fe35886ab117e15a448348bf8d621aac45f89f08d9f1b3c37749f990461c724fbc109133e04da4f2c6150ea21ff640987fc937f06cc47149b38d5e1ab435585d30c3618742fd847f04e609444d2c44b1e1608d24cecae516320d541a382a916de0a1408d498d8d5e1aac30e49878ac617ea3a4cb4b09162dba399c6b10d5a1aac39987491475258658c8b6f06aa0d1c7cb4909816e2192483c56f122d238e2b18186917f15ac483488f8032296a40fc8a30c1622723afc60b14491d2e35786ad0d5628f43058a2a8e93167c4a447338d621aac39947478d621abc2c286ab1472227c48b89f10ade006c52d47338b3616844a247318bca3c0216ec3c906f5080607f8aca82830a0408d41178d561abc4fe86ad13fe1ac44fd8201001a045c484856b028224dc0c2859d0abe2d7a0a0c141022e1abc358817b0afe0b722f9ced10aa10b7635786ab13fa1ac44fd8117121215ac16e8f930be62c54355834f068e2d9c17782e1137d17ce35786ab13fa1ac44fd8117121215ac16e81410be605ec375c5970ab1149e26e866085bb1aac35789fd0d5a27fc16e85e310aa27da16ec6af0d5627f435889fb022e24242b58b631f4a25820a0c6af0d5627f435889fb022e24242b58201001a1ab44ff898d030e17942b1855f16c5045e100800d00921aac35789fd0d5a27fc35889fb0d42045c4f2842d0ad2050449b816d02e226341bd85e504be15f45b1425f8d5e1ab42a3854103d711d42c34141842a167417b81eb0b963d5c3a441178402012435586ad13fe1ac44fd8141002600d442e8163043610c405686eb0d961d2408b898d02da24dc2ce82f703d5045e3558141006e223c01a885d0d5e27f435689ff0bca045a0a0c6ab0d5e27f435689ff0a8e15040a085e10e650506100800d00921abc35589fd0d5a27fc2a3835b06aa050442e825f117e01c427782f902da263415c82dd017e267216ec15f0ebd097e2a5835906b602d403a820100921aac35689ff0d6227ec350854706aa016c49b82150b3a0bdc5208a5d03d61d1c3a586d50d9e1c7440f8113159619ec44780ff0a4e2b940a3814f11c50506100800d013a05040b6806c82831aac2a3835b06aa26344ce81178d5e1aac4fe82b90d5a) (ReplayFast.packedGroup 6 0x57c15e80c10212029e4cf8132814300b435886ab014e28bc01585470a8202847a084748143033435886ab0a8e150429c835b06aa0d1c00180bd0242043c23a847711da227c2b080cf01a2046c51282a9094618642ac83b907b60dea016c6b10d56029c517802b019a03ac2a585470a820d6c1ac8355069e0d1c05b8f6310ca227c0168a1b014202f4090873108ea23b42b080cf01a2046c51282a90c3215641ee83db03e2283c04a81170e6601f455640a18d621aac01680a1143500b635586af0d6228e41ac8347069e0d5401580cd1ec6227c15e84b70a960d6c07580b710ca1ab451d82f909de057c35085470bc6030401681330d961c5438388070d9a042431b87ad002e159c23689f106be0f52050c00508a21aac3588359068e0d3c1aa802b019a3d8c44f854b06b603ac05b8865014e037c4f88017148e014422681170f3e028435a8a570eea0da2071c5470a720e4c25140df8a8e15041b88474814f00ac06686ab0d62151c29c835b068e029c283850b0a0a283c4768a2502b6105c25140a7899a04bc35686ab0d6228ec05389dd0256194c05e80e2814f133401580cd025e03ac35886ab0a8e14e41ad8355068e037c07780bd024e056c08780a7113e02fc0608993143608ec120811b01a6289435786ab0a96151c2a085390c3a12a420b83df072600141b8840281df0d3c1a382ee814f00ac06680eb0d621aac2a3835b06aa043c53680a7113d038e35686ab0d6228ec17c84ef0d5e28e43508355069e134c3d786d5103219dc2f085e504e2264a06fc4cd0056033435686ab0d62151c29c835b06aa0d1c17685970cc2176415484a50236289406980a4814f1aac35786b114720af425b86ad14760be4277815f01d61a842a5835b06b204cc38986cb0e0e1ee408485310026029c48440a5821e227a051cfb30c65028635886ab00160dbc1ba89f11436028c06f402b814a0284004802b0d961eac35686ab0d6228ec27780eb0d5e28e42a5854106b20d3c071840306be0dac2b28a1b0bc612cc23680c1113e00dc073c1f10309038e08b80eb06b20d3c07380e31505039e07586b10d560d641a7805501cd038e0f88732814b0284004802b0d96206c35686ab0d6228ec17c84ef01d61abc51c86a10a9615044f880a51436178c33d80e10806045c1b08733166a161c0b680e281c315941be40a58142002435586b1014a038c0708993017e227c797800481cf07c44a240e38142002435886ab0d5e28e445f85851dfe2b82070c02b0d96206c35686ab0d6228ec17c84ef0d4205b44a288550bc219ec01586cb0e261ab435586b114760be4277815f03d204d2052c0a50bc22152052c6ab0d621ab451d802b0d961abc51c82f90eba02944c980e109ce05b445f8ac881c31ab435586b114760be401586cb103613bc350867b02be1c4c09b81e9128902962f282b904c1028635886ab00561b2c0168a1b0e26038405086ab0d620d6c1aa85470226227c05f89930a960d6407580b710ca27c43a380a502da013c4a240e18d561ac42a5835906b603ac05b88650d5a28ec277815f0a8204dc028811708060dac4f880df8d561ac42a5835906b603ac05b88650a8e0d540898a4d002e227a016c6ab0d62152c1ac835b01d602dc43287ab0e261ab451d84ef02be1abc51c85410bc612cc051813708da01441af802c81471ac4355854706b60d5406080a2814b1aac358854b06b20d6c07580b710ca151c1aa8a47002e028e089889e81431aac358854b06b20d6c07580b710ca00ac36587950d5a28ec277857906be0dac08b805108560fba016c403022d00ae35686ab0d6228ec17c815f01d61abc51c86a10a96151c2a0835b06b21c1c403802d132600ac44f84b7057a041c0828013018202dc50d8865002a005c48b89f102da251402780a307aa028423e40a384260d7c1b5811708561d32050c5e10ace18da015c54706b60d54087880701d61aac35786b114721a842a5835b06b2028451284af0056219405b80e3006200cc48b8585057629fc051863480571aac35786b11472028451280a5057600ac48b40a58d561ac4016899301422894403854706b60d54089800906aa1aac35786b1147212bc350834f000a22e407082710bc218ca015c35b06aa151c08986ab0d5e1ac451c84af0f721ab451d84ef02be1a8401b802b13e210bc298850d11da037c00240a18d561ac43b486ad14760be40af86af14721a8407380e911da046c15a8317067a1aac358802d13261c7c0af80eb0a960d6c1ac80a110ca02cc03a814481431ac435582170426245c0b68944805b1da438f87070d5a1aac3588a3b05f2057c07586af14721a842a5835b06b20ae4077889f005a14a425784b5144a27c478080e701d223b408d8317067a053403a80b310ca029435886ab0a8e0d5419b82170142245c0a6803711da039c08840a58d561ac43578a39005a12d44f884af144a14a438380ef113e0ae43b4871f0d5a28ec17c815f01d61a8453880e701d223b408d8317067a053410b80a5122e00dc523402d8d561ac43578a390e0e03bc44f82b90d5a28ec2f288070d42151c1ad83550c6618dc089810f005a038400240e3806200cc45f40a38f721c7c35686ab0d6228ec277815f01d61abc51c86a10a960d6c1ac860b02360394476850d0a62051c03a80a301662192070c6ab0d5e))) (q (q (ReplayFast.packedGroup 6 0x152c2a380a701c604141e680a303d7003477f410581c6029c77f836f06e219d2071c0a70d5a1aac3578a3d0bc20d6c1aa85470226229415e80590ace1a8425b86371012202c3f58563020a0edc15680e3071a284c015842304be01642b386ad0d561a840da816d129208542e485b111f2260a071c059020a029c1db86ab0d5a0d6c1aa8547022622942b186af0a82038c2eb84750bf1041635686ab06b60d542a38113114a158c76f85470a72128c35786ab01c7038c2e9861a81c71ab43558355068e084a053c6af00b2158c358857c80b31ab435586af147a00ac1ad85470a820d541a780a7027a041408988a501c627d42b48ac914b6005c07f886715c2016477f40e38d5a1aac3578a3d06b60d542a381050226229425b82bd069e1504053813d0092158c2f0802b0d42152c1ea8f8b06be001408a811d017202f44788a3501c618142e986330bf2201c1b5881d13fe1e5421484e307dd04161a7854106b6029c09e85630bc21ab435586af147a00ac35085470a720d540098007000a3e1408a811d017202f44f188f1146a043c071831102ba142c45286050ba60af425b86330bf2201423a882306be1c740f5814913ea03441dc836081cb2d1c2468ae0814f1aac35686af147a00ac2a58547014e03941ea810481cb029c35586ad11921abc51e802b0a96151c2a0801305ee0af425b80e50ad215ac4fa891b079600d405188670092086c2188fad018211d450f40e5814e039219ac3ed080627fa17bc0a70d5a1aac3578a3d0056229417b8037123615ac07242f78d561ab405386af147a00ac082c9f50ad2039635686ab0a8e150423a82f7143d029e35586ad014e265c464815f0bc21abc51e802b0d420d6c2a3835506be04144fa842d0ad212d41ba801303d60ec419a82b5057a1e343c889b5114a208c3e0810f0e3a203c06680e901ca18bc51588f1090e05221bac02b0d5a1aac3578a3d0ad20d6c2a5854706b20d540898a5b114a006c00b891b10ce05b405b817307f601c2082c35f0d561ab40538997119217843578a3d00561a841ad854b0a8e0d54082811307a6229405182bd096e012400783fb13fe01c421484ed02da246c2b58637100e20743ca83ee820b1ab435586af147a041415cc2bb057a246c01b88a4820b0ee400985e10d5a1aac3578a3d00561a842a385390572229425b83750ad6246c01a8867043610c420f86330c0a1284515842b13fe0dac50f80c1020a2b1a215c15f09da014405686f30dde1dcc3f787c30e1614c42488106883f00ac218821b0d5a1aac3578a3d096e057c404880f10161f04376870d015a042402880c113fe0dac50f43758d5a1aac3578a3d0572229425b83b90026057c2f0802b0d42151c29c8ac90c6e0304404880f143e202c3e0836b0f761c344ff8107085213b4066848306c3128c51542b98772004c0af85630bc21ab435586af147a00ac3508033006e219c48d821b086215ac5a3810516ca18c42e988090bf2202c1b586ed13fe014405641058d5a1aac2a385390c0a122c2508a2a814f1ab435588c90bc21abc51e802b0d420d6c2a3835504a20ae412f835f014e2294089801303d604144fa41eb885a15a425a8602820b097c1ad83550a8e044c005803711c5029e2b186af0d5a09442fd85d30bae097c2c382f10d5628f415c815f005612dc05f8ac90ad227d41b589ff09da07ac06680a70209084e1548212866f02f400242f7934e2b22109c2131369051e2e981458ab61562075c88f13e9038e35686ab0d5e28f42a3853906aa0d1c25282a91456046c30580d515d9028e44586ab0a9615041ad8359069e04f405180b901c6045c01680eb016e001400582f681c7037c0a3402d805a045a06fc0110009028e44580df0146046c1aa8347028e0cdc15485d3028a1abc355861b0ac21ab42fc836b07b2038a19bc5610d5e1ab42eb80bd0bf20dd400240df86b60d542a3810f069e150409e86ab0a960d6408b873315962b9454180df05ee158417c80b714ba03fc41742f980160ee41bd42f78e662b2c35585470a8211d459784611182015449d41478a9604ce2a08402814709cc3af835b06aa151c087834f0a8204f444585e100561abc3558539094a028c10982f70b3a04cc463814711850bde35786ab128e25040a3c60b028d04ce139875f0a8e14e425285e111160d3c2a0835b027a0d5408780a304261abc35581331452034c57242138d5a1aac3a58147145504ce25b82b302c200ac35586a10a8e150409984ef05f20cdc060867b0ad615a440d88210d961b4440387190c6604d43058941142a243c4f6804f00aa11d447e836b10b9028e01586af0d5a1aac350887f10da228c452889d04260bdc27782b50b3a12bc051867a826713bc17c867b026620843e08718866f0af44cd42f38ba61562156c6b10d5e15fa109c6af0d56207a0f5c02b0d5a1aac2a3853906b60d541a384a5133a043c154859b02361d2c51588a5028f034c57641458a9615042ac8561080505062b08558826f1b4c39141118ad60aec3b685ca81df00ac35786ab13c215ac48140eb81be20e402a884a81bf014402988ae814b2c045b28283162900ae35886ab0a820d6c1a780eb005604f446240a1877200ea016c733150500ae01580cd0d5a1aac3588a3b05f213bc3578a390a8e0d6c1aa802d0026028450d80a50966) (ReplayFast.packedGroup 6 0x28e1dc801114b601645b186ad0d560d6c2a38355069e2b2408988a501fe2b8476e8271162a096c4cb40338d621abc1db8ebc806300c402c86ad0d561abc51e802b06b6152c2a3854106b200cc43380b50012028c4fa856911ee03ac056c47701c1028e02c86ad0d561abc51e802b07720efc01a80eb123615ac5b140338062016435686ab0d5e28f4015835b0a8e15041a780330012028c09e88c9015a0ee41df847d01d6287c5b18ad1151603142b5804f132e246c0b68948815b0d6c0198009013a151c1aa803b1dfe043a051c013005610c410d816300620e0435686ab0d5e28f402480ad0de61bbc3b987ef0f861e4c38580a313ea15a425a83ae8147004c01880590d5a1aac3578a3d00561a841ad85470a8214e41a383b9077e11f450f84b300e603ac55a8b63166a15ac233891b0a6200dc4528eff057a028c08340eb8d5a1aac02c85470a8211f450f846300e72b4422f8ac2806700c402c86ad0d560d6c2a3854106aa044c45280330092003403989f501d629345688015123604141db847d1586117c50f410580b22b4435686ab0d5e28f42a3854106b20d541a7831b038e084413889970bce11dc50f40eb8d5a1aac024807300ba27d2039c6ab0d5a0d6c1aa85470226229402c86af147a00ac00b810514c60bdc52640338d561ab41ad83550a8e044c4528059005615041a7813d00e6232406080bf143e265c23e85650066013c028894913fe05b41b5891b055a03aa019c35f0d5a1aac3578a3d0056291c082801513ea246c1b5816d005900c635686ab06b6152c2a38359006202d4433803303560f4a019c0330d561ab42a5835906b600c405a88670d5e28f401589f50ad206b45548a5b013e29fa0d6c6ab0d5a152c1ac835b006202d443381ab9f4a0832039ca6d149a027c54b40338d5a1aac1ad8539068e00cc47881eb02b501861fd806a80671ab43558061119201242a5835906b600c405a88670d5e28f4015854706aa044c452800d00e60d7c08289f507a615740d58015123600cc54b8ac700f601f47a28fa5157906ae0188a4b14b2097c5304105896e10c410d81630ad2005c05683b10de61dcc3c940738d561ab41ad83550a8e044c45280590a9615041e6847d13ea287c00b80c11499018635686ab00e60014007806300c20bd44a440738006016435686ab0a8e150429c8eff023a11dc2518a35143e111c515405d80b21ab4355835b0a8e15041aa834f0226229400280bd1efa09c402dca1f0186265a019c6ad0d56232406080bf143e265c1b5816d00e500c635586ad00561abc51e80310ad227d42b5891b006a219c0d9820c80631ab435586af147a00c415c8031028604141e482150d561ab4019886702c6004c02d87c10de202ac056805d0fe61dcc39c81ad038a246a02ec04900561ab435586a10a9615042e485cb04be0cd4594405b8d561ab40198867006204140a180130d5e28f439b820d031606ec48d82bb035500ce01881050792050c00986ad0d561abc51e835b0a960d6405980350066246c45282bb02c212dc02e8213143e0bd44a4805b11920304084870d0f821cdc0d642f58d561ab44ff80590056167c5b68b2f05ee2b2a109c0590a8e150423e405d8d5a1aac3578a3d096e012402c85470a82017c02e894911920bd410980c109d225f210ac01300b21ab435586af147a00ac1ad854b0a8e15041ac852f0a5610c4214886713fe02cc01a803300be0174024891b114a252446482bb05ea25f40608212820b00c40a1802b0d5a1aac350835b0a96151c1ac8aa907962d1c12f81050b9210c4214886713fe0fec05941058062050c00986ad0d561abc51e87ed0fe61fbc3b98739020a229401b891b057606b2082c70b101a28fc5a386ad0d561abc51e86a10a8e14e415e84b70c6a041c3028493019a04120a1c02b0d5a1aac10c821b123600d443340318026016435686ab0d5e28f401586a113ea10b425a8143114a08545b18aa9168e2b2417b83b10f221f043f8825f0b923ae410d891b0062219a12fc6ad0d56152c29c840d04bd0bde02c86ad0d56151c2a0835f08d6084a10ac6ab0d5a050c45286af0d6216140dd803110ce08362a5853906b20d1c10641438d5e1ac446d86ad0d561abc51e86a1057a27d425a8013028603340b08107005610b438787730f260ebc3e1854b0a722aa410a85310816097e20e8a12842b00ac35686ab13ea10b400986af147a12d40668161057a041c38787730f260ec41af86a10e1a1f04407863700b2151c2a084650425050e35686ab13ea004c02c835b0a720d1c0ad88f11e02229410a8b631552050c57042158d621abc46d41438286057435686ab0d5e28f425a802b0ad210b402c86a10a8e150429c82bd01a228ac25486050c6a2024406880f10161fbc3e087bb0f1e1c3429883b1021211a41af821388fa287a106c41d041a1ab43558a130056260c2d886ad0d56284c4c1807f1561038e3f887c10de1029e10d84310151028e0ad814311e1016602c85630d5e1ac405180e3014e084c10a825f11fa15fa12fc1c50071085602c80a30ac6249a109c0590146158c35686ab0426249c45242138092028c00980590ace178435686ab0d5e28f401586a102c20af425b86371012202c37682131f7a219a109c6af0146016405385630d6200d42bf4105895228aa071c0090147)) (q (ReplayFast.packedGroup 6 0x1e0e35b87759d9e0e223b9c44b0ee33c941b447658baa1f9a10cc615089e1a14266866a80e7057c039411184320442248c491005515ee357857a8c6f1a9c31b46358d4e18d209ac15f02691a4635186908d271a8c34940a982c602a2084c1610211041e0b081068cef1a9433b46798d4a19e22e3c6a90b8d1c6e3b9871a8e431f0439040018eca00023acc7650eb11c163b287048df71d9437d46dd8eca1b72381c7b50e051be63da86f88dc31ed437046db8f6a1b6a3b7c7ef0f2d1db640e87b08ed3208c3d742bf8fc60afa3b3c7e30fed1bde3f186f68ec71ffc3ed475d90261f4a36cc8130db11d5640887f48e9b20443e845518f9a1542298c7c30a611d2e3de85308e8f1eec29847458f7214c2363c7b70a610cf63b7833c857f1d8c15f40018d8e00020a4c15d0291052e0ae814a8157058c055414d82ba0532374c5970dd106ae35581aa8e831abc7b340a38d5a028a0d6c16b03590186007806081c30044070473985fa3e02053c163014d1cde00489be8e6b13047bf4733842a283205bc16b016d02d60b580b4816705ac059415b82ca056a2e7c6b10b9d173635885cc822705a4089410f82d2043a341c6ad0d05192e357864a8d3f1aac34f46498d5e1922323c6af0c8d191635786448d3b1aac34e469b8d561a6a34cc6ab0d311a5e35586968d031ab4340467f8d5a19fa398c2390e260772391c33d0a623dac3b8471d8ece0cf238cc33d0ee61dc238ac23903be1c4e3a087548e23053c04a42f78aa23bbc3e687c90f6a1ffc3d3881505ee113a107c5511d861f82104c2090686083a1b7c59106dd12be257821502851bce3798b068e1f09cc11c43d18d5e1aac30e827307a1183635786ab0a8e14e4306470d8796002c1e944af82361abc35584ae89e71ab43558a031382194450243d18aa21f3477787b505ba0f4215dc5910d0e13ca15cc2b905ba0aea385c66f16c50aee35686ab05751c1e0a7800509cf139c09346f396360a0c5ba46f18d0e00aa377c58d0b222daa376c0071dfd1ba635686ab09ba176433046e79d9e1d4236ac25b15a91b4e2f48a268da30b5478146cd9dae0e1a365c7650dcd18362ed8ec90c390db62a5854706da0f2a273c4e701e513962728b0c82371abc355860d1dca046a306c6070c1a268a35ec6270c251ad633785ea8cf70e2c30987870cb71f8c40046558b263d42257c4af140918ce2bc8b748c632d742458b808b931724585462f968e122c5b246039d8e3d322e5c1f91f2d0d6e1ad854706aa002408980f48b93122c57f457989162d322b7c6af0d5600ac519856b122515b635886ad005628b432889d08a5f162c77a452b8b2219bc79886591eaa1f22294c7ff0fc1143675f877689e7196c274c6bd102900967ab835b0a960d6401244e79eae3e62272cb2505022bc2243c47d090e2d5223ec48b08f912d650889630b5e282a257c9a10c122802248c6b10d5e288430489aa890f123c56f4483891a3b621bac3750d621abc17a86510f1227642b789b685eb1ac435786ad05e911f62468aec88db1cbc1c543758d5e1aac01588bf06ea15b44f944698cb61e8c22744678172053c07d44658172053c0964447842a1ac435589c50b5e2722216c2731ddd10ae3a2865b0eca205a20fc7cb089d009601280b688171ed41e8c7a7089d0f3e393819087632564328897a86eb1abc35588bf12310dc617082811ddd0dbe34385ba82871abc355814306de1824303894e86df1aac35781430236182c4b84361829e026a19dc8130fbd0cd65ba81fb16150c6e3c1819286231f3c2a842f78c1a196a17aca37122a15bc4f742dd8caa194c01642bb857228243288a0685731ab435589c31392193c4e3425f950e07a45b542158b6616c40154213909a216c042883e841b2c1c0d98a60837715447688386835b089c05941ab8a2e1a7a0a1c9511dce25ba09ec5b70ad61842099c28305c2064c082cec103b102b61e7854507a1028e186868080e7052c38e88230dd21c44054833b0269017621d84f30a9d016e35485c880b3059c09e4037844e07c2018c00b0aba0b72017c4bb0a3210d42a7402d805a003401880750d5a1aac015802f002602bc0028867006e058c10d8431015623243748f85022a047441189e311e228d438e83110a16052a017c05906aa0d3c35586ad0a8e00bc2a0847d143e1abc51e805b0bce265c076827080b71aac356835b06aa151c08988a500b200345318ad101fe3bfc575402d805a002435686ab1f32232401bc02f00b21ab435585470a820d541a7847d143e00dc06280c1132e229445c8270806f1ab435580590a8e00bc2a0847d00e6287a016c6ad0d560d6c2a58359069e02dc433803703e21aac35689ff1292014c01640378a9604cc017c011000a00bc02c86ad0d561abc51e8355069e2b440568a1f0bce06aa017c02f01460f2402e402f806201d402c86ad0d561abc51e802b0a96151c1aa834f00b602b450f84b3020a15a42b589f512360f4c01a802f006e004c0a1800510ce22940b1843101560af437787ef0e16042406181ab931a265a082cac90d561ab40568a1f00b2118c5b140ad80b2215202dc01100b6028e02c85470a8202b202dc6ad0d561abc51e802b07720044051856b123603ac00280590d5a1aac1ad85470a820d541a780b9021e0414138847700b62292075c0bd01bd) (ReplayFast.packedGroup 6 0x155435786ab0a8e14e40668f011e5e12945b78f3116e21bbc343802d14523bd478a844b0bc62db42b087e89e6315542a985278d5a1aac2934f2f8aaa3c0435786ab0c3a1ba41398b710dde3cbc1e88b189e5f084458187c71d7e3e540c94f018d5e1aac23f848f0c362dba55ac6af0d5609cc1428f8691bb123c20f48d3955a2aec55c8687005600b42de866f1552156c55a487191ba234c06988709dcf3b8c1b4494b888e252a772c3fb07c1167e2cf859d13793b7e5a58b2f0742297276cc00f0a823b461bf8f7d06f53b2630687489d8718cc4044ebd85c23bba0d4c6af0d5606a275ccb251dea3c5418887590f8e1ff411a8eb915e20e5423f849f0c262e0275cc2510d5e1ab45a38b7f0b0e17ec22885d30896123c5c04b478daa2c92594c27103112bae2e58ab08f5b0a143d64a119422113a570c4cd0cc92b7e004891095b31a1c5b94ad3826e14c2564c47f089d28c6343860e93a722bc2d449278eaa1f12488c1b3030924061b28ee30e751c362a585470e1923ee0c787d79e8e1f5a2b7c19f124d03be47d80ef05ba15ba47dc6b10d5e1ab447d82dd0c9e276c4ef856b120123ee356856d13a615ac488865111f5274e35786ad146219444e94a13869e0d1c5094ac786b20d1c0cd8206958720041c54abd96c20e7c5a64aa38c4e183a54ec593140d2a5e3978386885710ac0ef4a7f87ce0d9251cc405082e28e41b74a7188be2022531c1ff031d179635786ad0bc92986464836694b7117c2244a599f360d9a091c12300090ab61568fa5033e2c3452bc1fb031d0ec635886ad076128ee356856d0b5e28ec4ab4179800605e41264a4d805202da51dc5af1475282e22883f2936717e422889b2896b282c35886af0d5612d2525c1fb1f11291e0fd8192947f16b44bd46118c4e1a1c3088a3d8cb63bd251dc65112e925665868b8105062c9246ccf1b0b55222644480d111b1255622f8b629297255435886ab12b225723e9c0430fa517964b4896b0bca252a51cc1fd156925662d68958946b2d9c3438b648b5716ac2a84a3385c201143984a2f893e1882515c7c70eba15da512c921032128860fe81fb1539287e36e878a943701143614a1583f63b12509c0bd05dd284626682d50cc9283e0d98198941b19447664a0b842a1ac435786ab12f216b44c04a07808a076a502cfc9070d22961c388a50f01280e1cf8f9c94030b1c32449ff80220dea4fbc30903e127d611185ce93e70824105821f03350e3e26084b9071d27c62de89ef915e169a4f6caa11546153a4f1c6270ae5277604d809513b3088405b4181847a06023e1c1f30f8527461ea853709492726245838a8dcf1b9c11a49c5836a24240cd81870582270e19382a89383123c3ff49bf81f626de07984bf022526d60fd8f50934f123c22548ed8b7a15c430385b4877f157c0e283bf11da06141c982291139268e1418190934310b40ce499f8aca07840c4825107ce16843cb84510be1266e1d08c9290270784409499786960d441384993844a07c24c6c28504711e6e181821d06b9016e3cd805a9307189c2bb497d850606324b7c45f0be1258e1418234929f189c2f6494983b607840c2819f031d251622f8d588e27061c0c2825103c208d438981da92831314087493b8452173a493c251030d246e14189198322227e0cf889e922f196c395489f913e061a48accf707422e82489c48b071124260da8198872311fc1c8490384d6092a0e1c1c311fb09b447148f7899a1132478c43f0359015e0f4805691db157c0e283bf0b01236e22588c9873211fc1ca470f8e1e0672425c3c91095231e139824a86ef10cc1bb46638cd2198c19581aa918b19ac33083010d050abe0ee8713046d0aae15783410555230e0cf8f5091830e7c1b248bf850a3bba45cc1a5032122be3ec87c4914b3b8c1b248a39e6a0d920dcc1b90522066a44fc2510469227621b85ce911f09442c3488b8b7a15d20dbc1b7033121fe6b784631cb921b609381670276153a433c463089505162ea814490cb0e641b1485d87660e4a333c3b70725199633385570cc9216e0fe81da90ab3c54225484d83fa3b12425c00b1ec920fe144819290731c8419e478f8f1e200a417c1f9032520961db8394904717cc1c4482188a20dfa40fc4bd0c8d2076266844e90370b542324817873211441be47a385aa09cc127469383f2076a18cc6130c1e1a8c18c87a30d2520561d283889027067c0c2481184e620360cf819a9017189c2f748098f1e154239bc737036609bc0cc819b064e0d72403c37b06fe0e6422888058712200679d844a8fff03fc3fbc0db0e023d0a3fac6c30eae08d23f9c14f01251fc622f83688fdf0b0c15447e185ce1f822fec26d0362238a1d7c74b0bfa0eba3f6c2350186112a3f5c25b04691f9e2b2878c8fc710fc05a47e185d60d723efc1af03311f6e3aa874e8fa7027c02b47d184a208da3e7c39907111f3612885fe8f930e841c447c384e60672370c6e10e851f06231825b13491ef61cc87bb880a0e4a3dcc4610ee51ede0cf81f3033105062ea81408f6b08dc0ee82510f6307840c447af8c4e1eb63e387fd0c251eae17e81f08f4f17140f285a68f471e64412421985aa08623cbc56506fd1e5613587908f2700340c443f38aca0fca3c8c5dd05da02f4126478f9e36112a3c6c01103111e261cc83e706f5)))) (q (q (q (ReplayFast.packedGroup 6 0x7a44f88b7a8c630ab436a863116cd1b5609186b10d5e152c2a3857f0afa07141e6463196860ab45ae8b710b1e13945bf85510efa0e7c36a836689cb2dc42c782ad09ca2d9c2a88f1b0e5e0c443ac8f93164a1eec533863111da1fa41398959126706cc0cd47bb96ba0e941c4863191da18c2272cb710b1e0c447a384e48ebf0fec01844e58d5e1ac4091857f033e3e947c98b0d032209cc3af8958855b2dc42c7812309ca2d9c1888f47055a2dea36ac46b15a913965b8858f16f61eec2728f9316fe189c5c0821103522c341398a4a89cb1eec5b884e516f616f4015855702461abc3568b250daa2e04313860916fe17ec1288b710b1e0dca3ddcb7116f616f42c787ba8dab2c945b884e50aae163c35786ab0c3a09cc476831116fe1d645a3823489cb2dc42c78933164a24f447683110aa22dfc3ac8f1b0daa1392319c19f030d139659286af0d560d641a3823504e618cc31084e508fe0674227820b099a24fe20b83e4927b24cc5928b7116f616f4015858f170224f449f86070c120c442a887591e361fa635786ad08961fa411a493f92662dc45bd85bd0b1e048c1ac83470f8e1d742b8839907263ae420b827312b2082c0ce493d9266048c2ef855892672dc45bd85bd0b1e048c2ac85d70bb62dfc5c086270f773b2c3e385290eba15c41cc83930f76105c7ba81fd157524be1f283971253133456448ab891e2dd206bc70101ad21a612d83728e2f1f1c3ae888a8d9f22ac0678868807702bc01d40a7826a029c36787168e1f07cc387411791a6045a378c5bd0de1247e0d2818e921b00440c248ed82461abc35685d3136519d622886751516118c53648d987320e1a447ca2115d51fc65b781e9151d1d2635886ad005625ec32789728c671abc3558a2e8c1b1b8c04445ab9ed21d1a2cdc20f06dd15a60f981991f290f4622f836686eb28f451843739dea3bb411a417f8efa0d9a091c1230aaa154c35686ab0aca158c5b5817f16f619842668b3316e6163c796417f82462dac2a0817f0aca151c2b1847302e2157c091836d8d621abc3568b3316e62d8422f866f143228742b5890c82ff15940918b6b0b1e05fc2b18b3314e22dca0bfc12302fe155435786ab0a96151c2a08359068e11fc30d8b75072e0e5420b8ab1041615942b1855f166611cc5b98b6107aa117c3138a0f0b9625a20bfc1230aaa1abc3558b6b0b1e05fc30d860d0dd211fc58d83d116f505fe09186b116d6163c0bf85470a72128431987c51dc60dcc49e859b12660db42ae855b16661fc45b9436d8d5e24fc358893d16c20db42b4892e86e72dac358854b0a8e16742b2855f07962ccc55e89ea82ff048c0bf855f16c105fe2b381230d5a152c2a385410aca158c599847307962dcc55e845f13cd05de02380888247048c1b981770b16154c1ba85bd02fe3b2c3b185291eaa168c1f383e307c2101426685b9039219620bfc37302ee0dd42de802b0d0e19bc0bf856316f905fe2de802b0c9e05fa1bac55f06e9102e01686b10d5a28fc4b2437586e605dc2c585550d5e1aac1ba85e10cde1c2c3438b650c36187423f827307a22c54108860d16020c447a38f0903262aa420b873286eb158c5b1412386e605dc091888f06e605dc091802d0cde234c2aa86ab0d5e1d2430d847f0aba156c59a87b915a1048e3a4837302ee162c09183750c9e274a1bac6af0d56155430d847f0b16102c4f742f58ec6169a091c55307ce0dcc1f183e1099a155435586af0e92186c23f81770b5615942b1855f02f605f40b88eb702460bd42de8b2b16c6236452d42f58a82151c23986b10d5e1ab451b8a1913220bd44aa85e71ccd048e2cd866f16c6048c1ba45ab8aa60f9c1b9864d07c21d240bb86b1069e0d1c2d5859b0ca224a417782110c1a23e420b8a21123d16ae2a983e707c613342aa86ab0d5e1d2430d847f0d621ab44a1840b881616aa3a4c37302ee1d2446986870ac62df4337855f115f162c5b285bd115e1692469c02b0b3600b23a4c7490d0e157c447c5630e151fa612884510b0d1c2e015802d0b7a1c2a3a4c58b0f8a27c43ec8b650b52156c3378b7c86e705dc2aa85530d5a1aac1b986610fd21d245c047e98aaa1aac357861b08fe0dcc0bb86ab0d5a15542a986610b1615942b18b4314e22dfa3a4c6b10d5e151c2a085650ac6157c5a1847316fe2d9c22f860f8b7a189c50b43738c1e13340bb858b1e622e043e287c71dea1d3419d8f15089e113423f8631091e2bc405c8005072a0e5c1b98399080a2d0c476845f16ce156c5bf460f899a05dc0bfc58b0aaa1abc355861b08fe107a0bbc1771e622dc20bbc6ef0fd22b942aa80b902fe2c640bb846907a22dba234c6ef0d5e1ab434387c706223bd401687fd0eb23c54307844f0896178c16e845116da223c11b41778dde155435786ab08fe186c5b787490d0e1f1c4b08397000a0cec20285bb03e605dc0cc417f8fd22b9405c86ef0c9a1554797846908fe3b241cb8005082e234c0bf827305322c0c3938f0882ff02e42aa817f049511a62aa87e915ca11a4797c6af0d560a7430e44698fd22b9405c86ef0aaa2dbc3438469049e09cc51e861488d314e42a387e915ca19343778b6f0d0e3cbc250855305aa11a426683e50f8e101420b833b0b7607f44694f2f96de0d641a387c70ffa185413984670416234c0fe81428fd3) (ReplayFast.packedGroup 6 0x3b6c0778b03001a3b1c7a8820f90260762077c2ad04222dbc7828b2f05761544266877d07be0f9c1b2839907263b7a076c0b300b62dac156834f068e2c6417782e1088e00140768045001a2a0a076c05b055a2c6417085951d9902ce02d8b6b055a16541a7834701662c6417782e101da03bc0f989a081df048c2ac83dd00b60ab417084050d5a1aac096820f008e2ab404880ef12b5083e02d82ad05c2165435786ab03be1c5439e8273067618741b78b6e81df2574327895681db2dac09186ad0d560d641a382071f2a25744ad864f0ab20f7451d40b3880a016c1568595016603b47ca8ec5008a3d2c54140ed9f262db45b585950d5e1aac7d2821116be2dbc3438627128e18442cd82730ad205b412540b380b63e4c5b6840516d60ab42ca80ed1506011405980ef1f4a08445af8b6f0c221f0c2cd40ef96d60ab42ca8f9501de083c2dd40ef855a165450640b39506048c2ac83d9080a2dac35786ad0d56152c1ac802d0d0e2dbc30d861d042211fc13988f916063e5418d895f1696014c20b80b3109d016e156844900b603bc12a844900b60ab42c68359069e097c07681f084bf3e4c5b9812306da0f9c4e9825f001a0fec0c48b3304a22b3c23585f106d210a63be87f886db3e4c5b981230d5a03b4543825f008a24d40ee83ed0e762ccc3aa801106fe062422882510be10c7620782b9829604dc3ce42558892048c02d82ad0d621abc2a3854106b20d3c16a80bd049a03bc12a81f102da3e4c2bf84771e4e0db212ac0bd04aa09667a5825e84ab1ab42a385411f262dcc23b8acf08c624e2106c5f1089a079678d87f881df19bc7c98b7280b71124156805b0cde2dcc58d86af02461ab42fd8251055a0b842c68ef080b711241568b1b05c20d3c1a382ef00b6163407784e90cb103be35682ad05c224ac35789df0d62276c0168a430b1a048c35084cd0a1207944de84e30852083407785c5062205b47a485fb131607645b9825504b20c743168722841b1ab435889db005a290c09186af16c215fc7d2816d11f22c1c2fd898b12b607d45b9825504b20c747ac41e5855a16341f389d280b7048c35886ad0a96151c0f0847d16360b8412f81e5001a061424389db0b3e0f641ed83fb05722754599850700b6062c7d28911041a2d841ea83ab1371016e35686b113b6108c1ac835511f2256c2e5888f1dc2071c207856700b5121e358859d0b4200ac4dd864f07b615b223ec1230ab111260918559055a112416e858d069e0d1c23e864f0056045c2ce83d9090e0bbc2238f28890f0ab422482dd08fa19bc327811707b2121c7c984af0559139e7a481d8890f0ab42c681230d621abc1ac834f068e081c4a582ef1f261c2c584857f03f6230a23ec2ad08920b742c68359068e11f4243820708160f6447f81e11e51121e23e86b10d5a151c29c848709ce19d436484a5144519d6156844905ba163409186b10d5e1ab4355834f068e1874108827305de256c4ed81950b7a15fc7778b1489cf11f4156844905ba133435786ab09ce241c36444e7855a1ac43568359069e0d1c3a489db04160bbc5098eff029e0a64273448788fa0ab422482dd099a1ac435786ad0d560d641a7834708fe186c364874913b6082c17784870532119a243c47f0d561abc30d8675072e121a364c02d0b7a3e9451a46758d561abc23f861b055a0d641a387490416105c243447d855a00b4343844905ba163435886ad0a8e14e41a7834703e607ec2d781fd042a1ccc4ed82ef0cea084455c841716aa067414c84a908fa288a33ac6af0d562c2c447861b082e11fc7698afe88930ab409186b10d5e1ab43558359068e11242ac86750daa186c30e821108fe09cc1038f930d92102c1ee89750b5e28b2205c73308151b26156866f161207ec36481928dab11240918559055a19d434386b10d5a0d641a38f9316fa19bc36a8a2d017a0f74399840b040e3e94457870d800a00343f846d58d5a0d641a385bd0b5e16b451a8fa5040e25941ee89748ceb1aac1ac8347022e0f641ed8a09042a25dc7c98207095f3e943854449855a12bc337802d0d0e0d3c1a382ef0b1a1abc355852b05c22c8430d861d08fe11242de85af162a048c35886af0afe067c15682e104e60c447a3818d1f4a2bca224c2ad0cde1634091856d1d9615442ac87631e360f6c52d85a508922c440f484511e4e19d2257c34f068e0bbc156858d02461abc35686ab0daa186c38685fb04a212bc59086f185c23bc2257c6ab0d5e186c091835906aa0d1c3788687022e1eec1538207095e0f642ac47bb82461aac2ac83db13ae0b847d28b148dab048c35786ad0daa1c342fc85fb08a20944156858d10ca1fa417087ba8fd3151c29c8b2116221bc43f48b1490cb0ab42c681230d621abc3dd855105c21df459086f10d0e2c5446988650af91fa601984a08f770ab415d831116421d6411b470d855a2df47d082ba8dab11fc15686af0d56187413986d51f222c7a1d8c3b100551b5635781230d5a17e4228847f055a163440442ad96e2163c09186b10d5e0c447a382ad16ce15fc0cf86d51f4a2c3236ac18f03f62dea318c405070d13962ba88130b4d0ab61ac834f0ace0ab45b8858f09ca18c436a87bb0e1a0e643e3875d02461fa42ba819f030a3b640f847e996e216f45bd47bb824627fa36ac63116e2163c1f383fb1526)) (q (ReplayFast.packedGroup 6 0x9142ed80ef0cde2dbc0c682bb0b36080626681a9880a0f920c6c1f3033a3e52077c347069e039401282ef0bb60b5415680b3005a03a4377855702461ac43578b6d16fa1c2c2be82bb1d961f1c1cc84cd0a523b3c1f2840514720e1c5a840e5855a02cc01680e900561bbc09186b10d5e03945b688d3022e1674385857d07323b2c3e2873f1dc603bc0fd8fa5161103be5038a8b06ca0fec59a40e5855a02cc01680e901ca0b74377802506b20d1c33782e11632176c5b780ef031a081c7d28b5f0c4e166c1ba840508fe0e5c764418d855a02cc01680e90cde1bbc012855702461ac435786ab0a8e15044c085e30c4e166c4b68b5f080a11cc2be836b07c103be059802d055a19bc01285db16de1bbc35585470a7207cc7ca819d047e0a642528ae5091e3c644c740e981de2daa072c0b3055a1aac1ac834701ca2db43858fa5040e2c240fd895c81cb1abc35580b313c200b42a385410bc611dc4e540b3855a1bbc01286af0d5a0d3c1a380b30ba6176c17780e516322db417080e901ca0ab401280b30bb62c6417085d316da0d3c1a382ef0dde1abc1aa864f1e3e3c64138898881cb0ab437787cb004a02cc2ed85d3055a03943378b1f0c9e194437786af0d56113c23f842d0c4105361f380f1880a0f82072c0f108fe039415682dd0dde107a078c0250166176c07282ad01e21bbc2ab814d1f4616f476587630a52168c2d283e707c210140e48f74829b02cc35586af0c4200942ed80e5055a0b74078834f068e0bbc09186b106b20d542bf8fa5040e0a942058a3b01720f5c0888a21000a05bc47f41118172053c1ad8efe81cb0ab4078868f0d1a0d3c1a380250166176c17781230d621abc356835913b616bc2d685bd12b6271c103820b031601d420b809111be044430c81950546273c2bf80e482231ab435789df0c0a1aac2a385390c42266425182b5019a0a2c0a687210ec103c61a78347004a02cc2ed82ef0ba60ab437786af0d5a2dac5b98b1b0cde0b84074c9df0d5e1aac777831104e61d64310823708fe179c40440b3855a1bbc012855702222dac5ba80f10166175c0d4866f04023b2c2668763017a0f8c1f382590b5102ce0888b7501e2182407482ad0dde3bbc05940f181d2044401286af0d5a0d3c1a380f116e6175c177818d13bd03c60888b6b055a1bbc33787c50eaa3c842f540e9855a04445ba86890d161bbc01282d505ba194416c82e11636175c05e81a9040203a41238251124e17b2074cb75004a1abc3568359068e08fc4ca80e9144e15e44558ae905320e5c1038417111e25fa074ca430d5e1ab435085470a720d641a384a501e203a4066829911de22841038b0702920adc4bf81f510710806303841e831b04445b58025055a193c337805b0bae2dca088c2ad0dde0094343811116fa175c05982e1031a07cc0fd89a11615063629c82ad031a193c1a78347004a1a1c0888b7d0bae0bbc3778b6f01660b84100856d0d62151c1aa82110fe2003477f8005094a0aa4576810f1dde04844e680d510e1084615686ef0d0e00940888b7d0bae02cc1708f28840316742d78f28831b0ab4012868702222df42eb80b305c20d3c1a382ef16de1ac4356835904210446156868716de009435886ad0bc219bc2ef80bd04020b54088818d04821c344a1424196de048c35886af03c23f34457418d804a17842ef80bd16de0ab433785470a823dcc12a4111855a080416c82d5004a17842ef8687017a2dbc347868d0dde048c35886af0b5e16fc2e081110f8e1f142bf8ebf0eaa067c120824704e606347d28b0a848300942f085df16de0ab43378a4502461ab43508359069e094411f85f10bda11442598b3b08b61c8c79382b503e21fc44924201804a17842ef82ad0d0e2dbc33786b10d5a0d641a38201048208464ed85af0d92081c4ad4201855a1a1c0128b6f0cde17842ef820104221abc3568359068e09542d786c9040e25342f285e712fd095635886af0d5a28dc4c885e71431084609186b10d5e15f42f08b6f004a155c15685470a8211cc1b583e3099a14aa100c2ad0d0e2dbc01281230d621ab408888af13b607843f882410f2506a656c8b7c822316f451a40b381662c6a077c66f16e503b6791823481671a1c590405b8dde2dd417b8b1a804f096c565402580b6009405e80b3163202e4572899d15962ad44768f01004d02ce02d82ad16d6009405e8b190d5e1aac3438b6f0c36187423f8273159623b4013c7c116d9009602d8b6b055a1aac05980ed01de07cc7ca81fd042a15a41088aad16de1a1c0ce8005012e0a64012802715ca224c1008a5c81df03b4059805b16d60ab42ca8a410d561a841ac834701de0b5416f82d9049e09cc0d48207160612d41d8840b0ca2259c21181111e1d06a65b582ad0a8e14e4108829916de1a1c0d484a5072d06a60158ae516de290435786ab0d42151c29c8b4b0952124c2798a2912e2108c0ca8111121d03be07680b300b62dac156859501de077c39e8ebf0ffa06a41088b6f0d0e10ac266825515ca0ab402d821116de1a1c12f82730c2a11fc24983971695097e002824b02e6066a12ac359068e0a640ce8707041506a60918b6b0d621abc1ac8347040e2c0c25a81a915ca3cbc1b08b6f155a1a1c531802b033e15ac2bf8b5e8353064c139828903522dba077cb6b055a165409180451506) (ReplayFast.packedGroup 6 0x17960b5816502ce000c03583d70129178e14081928bbf19bc4e945d1847603ca2e6c6d71e65172e2ad86390b05172636082388b8b0b24160819a8b3f11ac1d5862706ce167c2bb45c380560b8c15445c1829e119405c84f7824a13dc02c45bf807200fc22181ac89572104067882a820f10341cf838681570af425b81070e1202aa253c4ab0a6a129a2d7c2c3043e06540e345ad898212e41ca45a78c46187424a864a83db07b40f7802a8b43112c79283668b3f1df43ea459d882e0f82017c38d005e27fc27c80e08af70e4c1cb84bb07a915e636b80208adb1234225456b8df61dfa2b4c4370b99153e0d980090abe24240c38adf0a97066c19382c10049151e2b2818689eb19fc341853309ea1a7c335454187aa0e5229cc173033114ae1d088a48a4f06d4163819a89e7158c17944e988be0b7a265c4c7098603821d8c32f076112f6289802d097612e4070402f805e146407084b9005912d6008856509671e5c1f189ff09821454278843500590d662898358895f16f42d344a98cde17c2250c50100b1124627e8058890f0624164818488fb00240e0818488e700240e0818688d30eac1b2445b801206cc22344559c7e0e84719444989f200b2223c1850606061a216c49f01ed10ae0da819a8847187431184bd0c95107e28f869c88171b743bf440187420d921d8c51f0d3d0dbe16780f286db03fc011435d889611442ff435b861600aa1acc4bb00b90d561fc83b500590d3e1618347844a0bf4015433588d60d9a18cc1b50b050bde0b58169001206cc01c42df85b20da216ec04700010b66792844c85770bbc09242b782d605940b48891105601f443942b5886e088c2e842ad88821732153c7050f150a2e007855307720be41be83950726100421984b90a3200b213fc5951d7909660018ecf0db23afc1c48023032211fc07e827301ed09561358248848b0a0451242418b2e0f8a11fc4bd0c910856168857a8423163c503418d86161a020a1c4cb05a6044a091c1a50aee1f5c0c8411b8976132407b41178996043a088c49f072d015e0f480570dc2281a077c4cb0c9503b62af818281cb01c4035822701690096012879a8167009439b40a7804a21b2052c0250fc10176012805c805f0094017405b804a3dea019c0251f0500b6012854e805700941ae402789160e12012c025005a17540158033163e1ba45be8b730d5a1aac02d802716c63e9458484dd03f60a0c3688664804f009401685d500662dcc013858f0b2e27c41f383e309ba009202dc35500560d3c012802d0baa07840918033004e07a4545800d165100ce013858f004a00ac37486ad0d560d541a3803304e60a9c7d280a700b6029459040a7804e163c012802b0d5a1aac58a80a5814e3bba02dc02b006609cc013858f1dea3bb402d85bd01da2c6a02dc03304e600ac013858f004a1ba43e387fd0d7a11fc1aa8347054e0aa43ae835913c6067c0cc8111041500ce013858f0f8e1d7435886af00660294072862700b616f44f18979033e2b1a02dc0a5004e0394313805b004a1ba42c785511e361f1c3fe864d0a8e14e452180b309423b0c2bc845508b61244551844f0b86142418c405b804e009401586e90d621abc47c897900b62542072c0270b1e00942cb86e90f8e0cec5ba8f75080a03a2052c1f3014a067407240a583e606740128597111e029420b80e989ba0f92052c02b004e163c01286e90f8e1ff42a38539094227f424584910d7a016e2de86f28067009c2c780250dd21f1c76781230d621abc02d80a5111e3aec2be839901ca03a4583821500662bfc2e483848067009c2c780250b2e1f1c767888f02461ac4357857d073203940748b07042a154478d8033082e27ec1f2811b099a296a074c0250b2e13740fd891307ca105c5a640e5804a1ba419a40a580b6009c2c780250dd2048c35886af014a2c2c5b288c30afd016e01580250dd2009c2c785511e363bd435686ab0a8e14e47d28b15016612843178a1100b502ce012859706b20d1c0ce820b082e24ba052c02500561ba4013858f1dea3bb42a88f1b0d5a151c29c88f9028611fc25080b3162a2c04052844b12c617a44a940b3804e163c3e38ebf02461ac4357857f0066067c538802b162225f457c4027816600ac58c8b6b0b26009401685d516da3bd47768027046d02ce01286ad0d56029e16a84dd0cc9016e35786ad1dda3c5411b844b0bce1b4a016c0250b2e149a015c0250b2e048c7af4025804a0ab435786ab0d420d641a783470dde02cc015802d01ca174c2eb82ef014e2dac5218b751636045c2ce86730ce20b8478389e1125a2c1c0f8805f1f4a215c5b0821b08623bbc02d86290c5609fc2688722814f0394059802b01d216f407780a7004a175c7d182ad1f4a07ec1708af2814f0ab401280e50bae02cc016802b01d203bc33886730b3a045c1a7834705de1aac1ac892d03e2017c03381fd0092215c05388ba81d3009407285d3055a1bbc5b783110eb203a2077c02501ca174c15686ef1d960c443e2873f0eb23b8c07780e916dd03be01280e50bae02cc016802b055a1bbc09186b10d5e234c08b85bd0b3a076450382e11f4629dc2be83fb07320d9458840e9869e0d1c01280e50bae0bbc05982ad0d5e1aac58c82e108d208e430589e081cb02cc01682ad0dde00942ab834f068e03a407282d505de))) (q (q (ReplayFast.packedGroup 6 0x2446086810f099200f2487c5330a7a128a46dc8db06cd1f8e03487e300e1241e0b3816b00d1234e1cf88d291ff0a6c0cb48f98b2a1f12477c39f14b123b6785844a91d7164c18848a38742228a472c32f0c390ff618f802a87ef0fdc1fe47ef833a1fbc0cc436f863e2342148c29106de066a468c3210339233e11a888581a60322441c985119e034444146c18d8208da437c86f11a2033c442486f81aa034c43748df865a056a46bc58b0aa1235644e858491a70e845d348c5880a214245dc39f05b30b641b348b78efa3c6c457c3690f271e4c22648ab8b1e21ca3edc7db0be121ce2a8877d10e52286168864a81c70a6407148738aa621cc3a448798b2621e244dc51f083918d631a85ea912720f41ca48918aa220243be8a60911f122c40448798b1e349a439c4cd0f2d21c626683e290db03f40114865899a3cfa42bc5531dea154478a872f10a70e2c40ec405103a0f92428c39f109f28141b3484587423f2a420c39f0fa920f623f880888f7127c1ca447988f614f423c45a98cde16a241cc48d0d7119d62aa85530cea0f8a3f0c45f0fc10ff61fe802c8fc312343f0482b86b20f9233ac3fd0ce920062a987f08fc3154c3f042df87c20f941f384cd05bd1fc678b89b10f2713343c947e988be118466547e188961e843cf8ecf1dc60da40a6838a8cb3162c32c43758b220dd238bc011133d170e18f85c280af011402b44b58b161c5a099c59502650af60b082bc869f158c1a7402f8aca00ba1aac3b306a910c625a83e0843710cc21840a9843602a201dc00700751e9e2c787a68d17158c3454737843a173a108c1e904210c662af831884ab175c12a465f81761cda2a7c3250cbd019e184806685a70bdc2a74215898e0852077c2d301dd045e1698116831b13fc0c645038aca27fa051c50301451f5622f87bb9226122c400479d87560d9a3cdc2cf021d1e5e1b4879387ce0f8a3b5c30b0ec313ec34045c78ac609bc0c144318a7e151421a837b06f2158423b40e38176092a054c4310152038c2e3474988c63c5a39ec49307111cee151819c8e6f176c14e824a8e67175c2ff465f8cbe145e28b869c8e2b1d542f8470d8b262852385cecb0e7e1a4a2e3c21b0b8d1c2634386148e0f05940b381288de71da426946ef82d6059425b46e9838a0612370c55b0c7215f236ac55b0c7215fa2dbc33b0b6d177e2458ac28b5716342ef44b783e6024a15ec6a7057a12dc2d5863489670fec00784b31dc91b4e24588668da30d8c3bb877b1d9e3c541c38201089916861c98397073211fc2d046c98d7e1132171c0bd05c609322a0c6a10a811a4e023869282bb05840ae848d01b11ae61cf88228d63131408946af83fa164c2dc406780ce1282356c227016d1aae237847100591a861ca8435072d1a7e1f1843307c91a6e1dc83948d1f000c7c6468d8b261542345c26b0bae1802344c3fb07bd19d62cb88c4869f0c7c0c4834f11c519ce1da837c8ce3118422646658b161f1232ccecb0a523dd2328c3b70aba1602327c0bd1f1d18b60da8580856f000c03540f98d721e82039c62d00e60f5c20284cd056e13a40228f3f02d605941ab834502d211fc246848b14de2a3404980f90546081a316c62d09d217b4303462d80e60f5c15bc16b02ce0ada314c357068a082a308c845002e21e2303c04514f517960228a88895709ac471407382d6059404a807286270b5411b407389d2059c0b584ab00d2078418983e107ce01cc0238aa7155e2aac277c58b13e112ae00684e8862705ac0b383db0c0e13a415bc00d00d508ee0228a6e80f305940b489ab11d6033c44d4073856e12ac11d862d0a9214ec25284cd02ce1844314855b02ca0d140a285590d36175c215807315c62bbc56d8ad70b1a0a0c783807905aa2a642f2812480e70124247844f1e3601cc1cb8b590c5e2d22039c48f089e1ea43ac87a11d9e3c6c1a685430d0205ac0b281671e7e0e24210864f050a263403c885311ae22dc4d789ad0626143c27780728c9f2c8c58b862f8b1a1542316c55b06a60d1415485d70ab108ee0b281690ed61844255855b017205ac0b380610a9205941a6854309ba0494340862d0bae08ec23a86008c5b0d341a282ee8c53181c0238ab680f305ac0b2807910a201dc46a407982d6059403c8081107912ae255861182d6059404a84e9808a011c53444ab87c20f9c0b5816502ce1334030809509550ade0a382b70abe1562255c60909d2011c55942b787c20f9c0b58167099a0adc03084ab0bda0e4c1cb839908fe113c3cf8ee306ca18262a4853b0a9a150c02389ec895713341f083e70bb605ac0b385d9056e0184308855502ca0d341a286090956179415d4611963a13a458746098bb2176c0b28167069a0d1405c82ba8957059c1a98165069a0d141778125000609c40c381b5008e2a943088a9a856f17642ed816b02ca059c1a6834509560bbc09280b9012a182402282b6895717b4088860909562a245378629072e11fc316462984e60a042158a728957010c54c84ab04e60a042158a9a8957010c55984ab08fe0e5a255c7c115290ade3148a69151229bc02185490a7605ac0b28169019a123425182b70c5a12ac067807911c918b63e08a6a8c5329ec0218aa48c232acc54c8a95091a0a043e0460994ea010c54f460782d6059404a45ed82d605942f4c4170129) (ReplayFast.packedGroup 6 0x250a47bc9ff1315215e05c820110ae158c6a3845f133223dc6a24857945a096c5068a270eb208dc3fc896f0cda080405c82d50aaa154c34682e110ad28be2aa849f0c3d215e42b8df4945b281410080b90ac637c2514c2d5047123de2c588f6944f11845084a2585021fd22e4c2810b91288e235879c944303fc0644a1d87560db220dc49b08360e5a50ac727105d233e09780ca900313741f142019002233c1004a05941a1a32100c20d0402349c2c982011126083466348cf9002233c100846113cb0de46c9459b8b22166a400c8010402041c2a988b70d1a3a22400c201020e11846bf42018b1e2004100493985ea0da2400c4611001233e16e8a10841b154c50b4201919e083405e8abf040232fc2a989e48403163c2b18d6908be157c6b185531ace07f478b82010cb1233e106810710e302f46b0459985c208e216fc0d5047108362a9893908be0b7c12d878f07ce21c422f825b0f1e19c41068f150b323bd23c7c7b906d21dfc37d8759119d1af6247878f0d7923de33288091dc629823cbc495077a0e5216fc58f140a24e422f82df082e24e422f88f70f2e3322509c627091e1eb2502c58f1272117c50247978aa61e5a502c1070aa61e5c6c049398ac6284c49c8a15082e27fc5028d2e942b284c49c84050ac6157c0838e830b1e3a4432c81f303f6275470a83ab141e302a509ca130ac6154c50b8a14943309cc1288372942f17b44f24a159b32162c18882dd1995284e2b181071b0528463d4877f11b52836230877d1e36236a504c0c901a6112a3cbc6650f2e3c5a502c46111ed27fe2c5889388c2224c4ea49fd891e2022449c399112527ee0cf84b493e307ec78149ef8c3e27b6195841e93d70a1438449e7892a0e524f2c59d082e0e4c415839693c7118c22642c7858e192a4d6c0bd1359278605c8dba93bf02e469c49db8d521a9c2b949d785c2165477849d588c229624e7c4611011273676b892a93971cbc49549c78aca32224dec1e903b926ee0f488649373011400049b38b1e164c6c949ad817236da47dc9571b7922f62b28c549177159471a487398ea137c71a481988be15b233cc0b91b790e1605c8dc0826302f46b141078aca04c408380450aca0e141e584df8b1e26521e5c0b91b950e162a988fa820f041c2a98c890b1e15443c080b918a904c62a988730aca158c2af8107070211e44ca85930b1e16544c082df080a364c74e839f11760d9c266877707c61a7c7678403070a137c29e84ff0a0212141e588bd13ce04c440c8678932b011436248c592563cec2b648738ac6157c083893d05be231443949918dea1d3a47bc04711ed2606230845f1b2925fe23089ac927b118422f8c4a90e7041c2b18ca308be327c62288730b16328247bc5531e6e00041f387a911ee0f8a492c4630ad923ee246899e91830fb446048a5891a0e7c4928201132920663798818898b3bec11a403b8982131401d48658b1e077242bc4dd0cd120762de81a511f615d2342c58b0d8919d602386c481e30f9c0788386820f02e408345a38cd2187c73f43638c4a15da083c56506c6041c2a9855f0ac61de440e8dcd1b9637246e785bd08c63c5c33287c7099a1f6419d83e507c610141f385b50b461a1433786751ba5207608387790aa61f863c085508ef3163c2c98e6c86f3011c3bc43638aa60d8c77283fb10ca10141f184cd06f2163c6a1437980061f1c78b8ecf08a20de23c0c48d0e5e3c6c40e895286c7041c69e8d73091a163c42b4107820e118449c840510a20d8c08384610abe21cc2c785931d391b4614d893286c7041c49c840508c2214408384610ac6157c2a98e9f127a3a92083c55306c60f841f383e5020e158c2af8781073e1b442b18003199636544c08d990aa213bc3be81e108022f0c08e8793815e01a23c0c97f1b19041e2a9836307c20f9c3f0839f020e1b4622f86d0820f158c4c08d990aa21cbc08343638ac61f841cf8405070e1e1c78a87811dc63b3c2a987c71302117c3c983628fc3157c4c887e1073e24ac3c38f15091a154c40e8553132a133445283e2935f10144a947e18ac6157c3f08d8c935b117c6c649ab8cde25ba4d0c0b91a750ace05c8d468213036406e82b30211267e000899d8f161ea442949998172350a4cac48d1e7a24aa4c8c0b91a81263e05c8d44931702e46df49898b26165475749858b1e164c72849819b32162c6ca48a587ce22924bfc45f05bd25ee2c787c691b302e46e7437991b20de216cc2d912f311844bbc45f1ad125d614289e492db000c1f183e112da10e408e80e492e70a8c0cd48bb88c222ea4b8c25b019125b600183e3023a01aa4b4c3a10669259e2308366925b0e8422f892c92cb0e84230892c8e3b068438e479b815e000c3cd496187420e1a4afc5f312a5257623186c88f3700ec3cd803c92b7244401c47798b261b1217ac2f50ef12566110802a92af163c362494b8b1e252a205c0ff07561e74205802292ab0a6c30f4953891a0e2a297c52f1ae525462c9858f1bd1253622f84611b05252e2c98e88928f3c542c78ef481f3123407c856c8f2f1334771879692873cd43ce493d8b161fc249cc46105bf154c16f4865891a3b941fd840510ca0f8a331c6bf0ad913d627a8662926b118c404492f88c20e7c496c3671f9224ae2468388924b3cfc1c584cd0f020f8c77183e71181)) (q (ReplayFast.packedGroup 6 0x74e0ea81d31e052906128819f1df1227e1008003113e3d0a51fc2e11df926962c98a3e917f0a1424789a48ab316442ac47d18172352a379c4610de60f823b8c461082e1674379c3e507ce13343b844d7808a3cda130c593105504ee26b82610b12285c09d86f3144e1d642c4859305ba2acc6988765050a1fac697475b85063c2209dc2610b12285c379813b144d1bce13085930272364a130caa714820982284c045187109864498aa70fa2033426b8231027208041308d55138a3622130c48f050a27f450988bf0aa23bd41b9827f0f5a116416b8f1b0cb618ac227861504c21424379875a8fa32a9c26b80cd046208041af80031ab6283c4e28d9b0d1a0c4478d87d1082e0b746664abb8b2e1d923b8c7710ce12ae60cf81908e371c6c09a489f9dda227c1224ab781fe036a55ac0b91bd9271600189c493e306d40c244d789ae080454689f10b12285c5138ab38b2a164c16e8d329563174c53b4991932203224f8c89309ad279614089f089af04e46c9868d13ca1df426b8cc6955b117c46d49f185c227c2549c0031526283c4ef46038b2a0b843014aa989fa11d2553c13911262662551c25b15452a962c985951b392a8e17082368277164c09d4a9f8efa1e72544c417022129fe28d869c89af17b420b841b07260e5c1cc84bb06ca0f9c1ef84d7024200b422185e894ef18e454585fb14c313ec23a4a3b817236ba51ac45f0fe124a649483de93ff02f465f49ef882e0e5a4c5c451131526864f7861a913b18e43708583045a22724c5c6250bfd25b66a280bb1acd23de2c58a34915702e405e8dc2905711843f847cd817a262a382c0b91a911b7605e8d668c5302f46b545a18c4a1f322accef50cb61c22272c4fd01c904e62ac81388777165c1f24139817a0eec51385a1082e04e44ff82dd19dd0eee09c8d4d0402163c27283bb0b1e19d465e43bb882e0e5c23f88090402277c228845f1ab2105c1c983971056165c6a98d5d077623dc6ad43bb882e0e4c1dd83971056155c25d85ed083618e401685f909ae13fc1ef44e59aae163c00186650b7a1d343ec8ecb1dea14a478a84e5080a105c3578cbc89cb0e4c1cb839908fe1394544844e8ad725b42b5879c827304e451385a1082e10440018201141e18a445589a10dba0b745d346dd8e0a1bec36e84610402000c07f80010192031c128812f030e067c1b6801d0732012c1ca847f0f7203641f3807701ca30ba4d0c6fb08c227fc4b682dd175525b6100800314fd18a62a58629121122ae51385a1082e27fc09dc2dd14e504e6100800314c2163c09c835f000608045078d670d1a1a1478d80470fa2105c65f41398272000c1008a0f02760c423e8c393072e15ec23f843b14ed04ee1af82dd0002331402284171476311209cc0030402283c09c8bc10b7a3b2c4d08529033e12d41cc8393080a105c3578b9c8273000c1008a0f06be2a7c1d589fb0f3a0d94228845f07ce0fb46cc8c491156104420b80e5199225b409c813b008e155c2cb86c31b3a1a043ab82e10fa2180254fc35f0efe3b8c33282dd00023324022841714763122549c0b917652a3e24788ed131927ee2c5820100060eac4fd89a0941f0bdc5074a6388c2298a53fc0ff081615bc0644a358b7a1392461c00314ba290a413c5d31515156651a8559131e15644138a7305ba289a413c4170b42263a2ecc137104d168623085a08ab308042c58a7f0bb215642cb89ff12de07ec7658ef50e7e3bb446145d98b16080476589ff1dea1cfc4b78eed03f62a3c2ec88c39186000c0c3818504a2078411b869305c202e46714a8f8f8e3afc0018f510326067c141818503c21a4c05c8ce094ff105c1c98397073211fc346877d1e36113c2668a7f07bd2a2626683e707bd29ce05c8cdc946b08045398a89017a03340c580030b1e28d2546c5971ec12a2e31c85fe905717b420b882b0b392a2605e858b040229cc1888f470aa23c6c765873f00061c9c0fd883f04223d440cf818503c21a4c55f8cbf1ad630fc20b841b07260e5c25d847f07ee29de22784cd07bd29ce4ff8a73017a224c2c68a771ca929ce23082010b2e29142ac87650bb213741f183e70ee6123c7298a731d652a1e05e8d6c950709440644a778402000c1408a271e8e1d6448c4a738502289c3ac87ea929307ec4a44a6d88be27f2533c6390c35298e12d878e94c324242a5834506ae17b41054a418402290251dc393147622aa387c6c30e861d5c3874a5d800606d40cd823d030d296e31c81890ed717fc3b585fa94970fdc01684d707bd1c3e38781de948b165c7af4a43836a152c0cd8187030a111c1a2854d06a609c449d86d50551283e22d8a0f03662b7c0cd8187043a0c9c2e2802a9483000c3934a3f8f8e0a2475f8a468a9724240da81870a96061251ec1b5134112a612d84a8947710ec2bd4a39850628663e383731d7e286251bc633032128b62e2802493db187c30d89ed072d1c9e3938a2c946b0c447a38d451aae359c516c28106e628662b781909343061c50c819a91ef0a1413f48ab80060f7c1c9857b023a110c035468b8cda1a2a42bc2811da902ce56f8a0f043a02ca100c0b9020e080442b8d3f0172041c10088571bae02e4083820110ae11842b188ab1bb5215e100885711ee25be05e89a091ef02f405c88f710ae08046de48f790ae080447b494388c2) (ReplayFast.packedGroup 6 0x1e1c3c58eed02633d1c48d41098916083a080c7a90efe117c45740f982020424230804d0b2e03e2084c1090b120574080804d040203e4452845f026229140a28d6882bb04040ae8589070a0ce40ae85890202123402680f9114a267c1c1845f0eae0e740ea898c873b363c0a28d9e870716243c04339840201340ae85891ec10576080848d139e042209bc597100103a62cb80e882130404246804d0c9a202477a85510d8a116422987011e2a1cbc0ae844f12a624ac28384210742134c3d987691f4e04dc3638109067202040a5421985021f1c3628eef1d7e045e0e781928203013409c8597020221c423088b7017a045a080c04d0b2e04e410c838309ba0f8c1f387b9091e04041cdc59707350e0e09c8382843301342cb882b04310e6e1008f608707164c6c04219809a165c09c8201062215443e387f10eb23c6c3fe845f1b0617547b08d85091e0a1410c898c86d32d4c2a58e84822f1a3472141019d1a162c749404d822e162409c804d02020c543e8846113aa20243e28f171d960e741cd8383090a1bd4771852902be0da427184d30ed21b1c35486a30b6a2de21b8c84f044f1014379420f841e112c3d087a91d7e1d641f58962822f04e40268101062a1f4423086f3080a214409c804d02020c5410087d108c210144278399074202e40018de717b2071401f803d030a045c11388d4862b02e46ef4101862a16240268101150e118405e81390c66392218ac04d02022a1c23080bd027203e47244101862a12341b8846102020c541b8838588c203e21b8c315091a013410083710b121ae46c880030e4e28f46ae4371809a0c541c28d5d114a033402680bd0402000c6c889c506e2051c4968da0870b08040018281113d0dd630983990c4a160a1b8ca0f14ca2b3a18ac139009a361c230820100060dc42c483150e4e38621b8c04d0272361c2308201157a20241b8848f04b63a6c1798e9886e31f1440483730dea221218acb590402000c507854b181e15ac74342798e7e3bb43da416185022462026c139017a01340b0823904f2118410085951056155c33c87cd0d1a1f144048f170efa1d5423f848b099a0da41b388ab07ce0e641cf83df13c2268444e86250d6a0e1211cc0b91b7107d60fd810482c309e423086290b120dc418886fb02be0b843ac823904e608dc12b825304a23d240268201000605840c481e103b207cc18a819d147607dc4ea8ecb10123c5c1ce839b1eaa121426783750e45058613c84610c5216241b883110df6057c1708759046e095c12982390402000c13d89d51d96202478b839d07363d5424284cf06ea04140fa872282bf057c0b043eb84a208cc51b416182c2031a1b8c629009a04e417085890402000c1b8827f1d963bd4139873f1dda08dc128818903c207640f981fb033a0faa107c48b11da3bda082c10504a208dc3a887531d7e1cfc107818e820b061c0c4819f03c204140c743eb817236a21d4c0b91bad0dc605c8dd8809b09e4230804d091a0404314404d809a18a42c4827908c202f409c820100062c4c72183710c6e37ea1b8c1fb0f8e1f144048f511d7e1bd40cf8193030e034c541404d8c5209e41b8804c874f12e430f437188c21234080c5891011013631485570b1209e423081390402000c1b882e1151e04042b5804d141e3034604868d0efa0c4413f88091e2e0da416e827308fe13341f38ba50c460f7c1d7841e809b09e43148371020204e4230858915f62bf4709868d13aa0c4413f88091e2e1be43be83a70752034c24484cf0192031c1b485310002095c026871a820304e423086dd05c22a3c2c480cd0402000c0808a0f11862d147428c0501fe1c3c02380451a22324c1d783e904a21d3a1f4c187031206c40f643af853e08140ce410188c22a3c09c820100060d7c57d8afd1c2e383c276878f046e3c741f483eb0eae134437c877d01920d9c08080ff075d1d3e4c8823689db155c128825b14ee13b236ec4610272033410080031c22230c5078e810ad6301a1b8c6290b120dc231bca0f0a962fac2b58e3e8c671234404462984f2165441544ed9d0638545a7854a857b118412d87c114c61fac24487570e9e1be43be8755019603241b385ef09da109c15e42798b2a0804001827912de0b8413f8ecb0f8e0c44139873f1d7e1d6411b82510c52277c0ce81f30f620762314c96f05c21d6411b82510006263c0fd8633031d09e62ca89fb017a080424686b90c6e358c36e868d04f220243978f1b0c52117c4a9892b089e35a42028399099a18e41ef86e10b06195e21e822c8c6f27ec246859505c209fc2a88ecb0622202413e872f0e063c6c7aa82dd08b2114c495815d089e0e841cd84d106ea14c47d38137029604221bac6a30d4a195a13cc48d0b2215644fe83750aa21ae446e827908be116422986a70c6e1cbc38184d1101e0e240ae839b0f31290e1cc892a93f704e405e8ad51aa235fc0018201141e2eec56880cd10e236044fd8a431af929de31c8a8b14ee13042a286e115af160c116c22d0b9d2b56568887113ca3602568c0b91a7d2b3e2a58a0f182d2b2e245844a81f312343b9814d01f12b263bf87a9115d2b1e2e986390bf12afe2ca86c4957b16542c98e94827302f409c4aa7845602d209cc13b02722a9c6b24ab38b2616546fa43d588860f52553c139140a394244fc727113e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c0b3816b00c217b427487a480cb08ec07f80bf01820192121c9bb1691075e12887e68283050434140d387b60fca03cc23b02ca05a4069888900f1034e11d816502d201e406a80d310ed019678e8a4e809f11444624017802e0194027854d0a86100a067c0090dd1005e0678017099a1c1c16a823b02d605940b3834d068a049c00180bd0c120bbc02285ed0126165c53c8b2703e62cc4034848d0b260784273899c819f1b0c59688d71661005e2a1854d009e0aec0b2816705ee049c53c82f7002e059c0b288ad02d221d42a48543158211d406088e6802f05a40b582f70a92059c2a180bd158211d45878017105a20dc0608860802f08ec00b8aa105ee1c1c16a80771e863bb40eb401785ee1c1c16a823b0426152429d816b02ca15340b485ed164e128c2468863113223a406789a91e1a2c3c1218edb14a60f3400b89e885ef2cb403986c309ba18bc59f404f826e013a053c015010d01562c886c4809f20cc0b58167009e2cfc2ca805514f201bc05381e100e63ba202ac04f10662cfc2ca80450d761cfc0ee81e91659013e4198055009e011441a8ecc809f20d40f984b700aa0124419853b069a0d5c1a282f7009e1a7455781f1155607a41f689310b6624da027c0451dd6013a17bc1f3096e015402282130a9214ec2a6841d0b9a07f40fd8a9b033a09cc17b89090fbe11fc2a045cd83e62abc0fc8b050332067c2e682f714bd173611d809f0b9a007407f8acc8b9b01142e644b780aa20cc0b58165106a12dc37748358b2616545bb46ef808a3b3202ac83300aa05940b3884900ca2a4453485950dde3b340398834909320cc032804715221654028c6c30e8601440ef483380aa0b54398c16502ce02f40924055869a0d141778055056e20cc398804d14f11cc638380730e6207840268b3f05c216547744731809a2cfc170873090670134587473184761c1c039816502d22cb459f858d03d21cc446580cf10f920c61f381368477084c419823b1061211e1778835817a049a418c21315ce084c41a8a9903fa084c418483b8d861d0c1084835842605ac0b2809303e620c6419883114dd20ce109816702d601840328adc90631b0c3a1821115c50196006806490530e6407047b587ce140a3d9c921031d039e2b280e6857701242014213842605940b387b4842720a405d816502d21ecc15d407b9d82077a028c1fd1509013e0b5816502ce0144109807b123a013c458407b80f601fc470482f83d22aaa3e6c7cd1e9920a605c84dd00a901960b58167120e0194035480f8abe27c2400c7a50d8613343ab8a290e0d1bae2ea86ea8f6711fc07a46c98ac6062215dc4cd00e61e9203ec4cd0d9101560b28167069a0d1415d40538b2e0502028c16b02ca1ecc028805300aa20ec042884680a705ac0b2816710660214418405182ca059c029807d00a2229a3d9c80100a21eca400c16b02ce212402a88348fbf2a6452487ff15291f4634987cd9d8220ba3dcc4cd0f491ed605c81268f6705940b388b300f622a23d8c59310b50ade0b58167056d1e6600d882880cb019438d40a78e0e152429d8165069a15341a282ef017a029a214c79d0852202a11cc55f04711e3e2ed824a8f0308940e3476d8bae240a27cc4f908ed1da60d8819a86b700442a38189035e0d6a3a9c55d0b05129628c84a48c93132c324474f8e4a0674196802a8e6709ac2b187328e8b1bd451042a7854e0e2239bc29b0e4b066c10f819c8e4708ac05b472182da05c430046e98abe1ba2269c7450eda134a38dc04d00091c1619389588de7047400246e58aca0612244c19905490d3e2eb826b069d0ff611289f685bf011435b427585820ff20ebc2df0f49068610187de82ef07e4023809f0e161b0c35d84890e5a1d0c372882f031e075c0bb808704ea09ec0d082d7067b143c19e872102911b7645c81a50e4a2872363c5d70499135e1f684d68d730a640cd46b590de220a2a3c0110a8d1aa60018188886f10dc4fa46a384d6158c0c1429181760a4233cc6371c12118c6a7463788c22512319c4a7094a12ec1c945dd8bb6177434c434f869e0932289c327044600aa278c1b50abe060c39b8908892f125c08980f2897313c425c851300590c8e1778323024d11261be837b09721122314c3fb06f5177e2308d668b93105c07445018d3e140420145a987da16a208bcf47022d134603184a084330a0426881d304310fa600683e88167158c05940578b1e015a2dac59514650efe00483be8ad7156c563454b8b1e2622050c00b014114360fd85931f1113b62c9884c89a31b14244c5c903a2215a22cc18914820612229c8b90a1a1e721c1c45f0705107e0048bba87d71bdc06343a9888224ea1cec58f18390e6e22084bb07990e162af854a8707000450842b38b2e051211cc1c5044f00240c341398cde33b207cc4170725013615980f9070a22ac09c8239091625bc230844b0f423b3c0268597044e0e2a0eac48b03aa1bca11cc0bd04710ace1c1804d0b2e0acc379840508c2177c159804d0b2e03e4415858f156a0e161cd804c87070acc026859701f204e4415858f07510ce6141882e856701342cb80f90272080456883391ec21c14549876509161f24159878708be215219cc13901f22b4402685970402000c1cd8705041f0a0c245899f03a628e2078c72f01e107562028ac282bb) (ReplayFast.packedGroup 6 0x8be222822e8d5302f400b46a1802205aa34cc5370a8a128a348c3f500591a3e1cf833486d7165c77286291e4e10d41b541ff83fe1962341c76d14021cca33dc7b70cb10c9630f861d064a29fa2eec2fb06de1c942ee465d924e202a2f3c3f907ea105405089e7005917762e2802a8627032c09783130255153e2a985570bfd13d621a8443012910f61be86e1087a0592236c8d7081a11b21a3c55d072a0e4c1a3855d0a3112961ca84a507250bfe290809111bd016629d846505fe01621d8c19f0a8d0d8e1b1861e85cb1b5c37e421d891619ec1c58ac30bce1b9a103c24b049a0b5413987cc8357066c0c38199058a06120c0c3af0e4a00aa0bcc39f12250096012832f0bba0a340bc869d14fe1a6429a829b12aa10ac325856304d61aa43b6417982f2153c19782070cba1cdc1d883e482f30cbc14685dd004a05e4133826b00560604127829b0d3213d45224181847a1c920bcc249049a06540c04025865e0a3410e802b0616039c39c80250bba05e4124829b032a06ac34c84470aa619a2103c2e50056081c146c28d0ed113d62a984f48303000c0c044e7872e217427343218642031211dc2fb0475194626386468a33146415a438d8c72156c2e989a1071a2272161c31f0312061c16180c48c9f159450743a789860e9a304c6bf08950dae2cb816506d613641f14607802215943c6818504a2067c510836d0be7114441445ed825a049c17f84a088030fb420045e58c4e28aa2ecc1fb153901fe03f818e8b9b00fc4a080e08b870a0c45c45b787260e54219802e8047287c0114439812610e404d417f8e5e1df41c3814d06c9048e45c81230e5a179c0bf44b7816201aa03fc07f00410d6e2cb835a84170cfc1a5820a87af0f5c25b8d388b671574789865105a2153640f8824802f005c3b64549878a3d922a1c2e11cc114ee3478efe887710ec01644bf833a0cb42e2819b01e603ec25f81b30225145617d83210055144e0c48187048e144646880c489d300440cc819b0a8e1b94162c3270589139e79382430d1113561fd8078897b17cc489443988721c8a25cc975131912de1428f6c8967081c04b445589360e5a224c28505022f92218cbe9073e2faa1fbc3e917d22fac1cf8bec87d311541ecc3a5075638c21ebc281050635221e0cda9091636ca0a4c2db0a220b840a485d90d210e164bb8d5e86b713541f14359930239bc2318d7286af0874103432385f60c8a117c22f0b9d0d561cb86a10a2a00b21a9c12705fe0bba1a7c7510f421fb21a6c5bd0b6e1f1a1a3c433068b0f041bd42f7849e092c1b782fb0055005e00b834e858b005c51642b7802e1c1215ac01708910a2e00b835a84eb005c2894243802e12e211dc01704e9084e00b874e83db005c1f4416b802e0e120b4c017149502ce00b80b282cf005c1fb4165802e1aaa07ac0170965039e00b81ec81a7005c2e140d1802e0d62017c017005d031600b83468183005c25e40a5802e0a2a050c01706a901e600b8430804b005c0124073802e029202ec01700b9016e00b805a805b005c016402b802e00aa034c15713b901460a7846701ea0b140894017802e059c0b5806100a208ec03480010f1612340398065935e03a2028c0690d861d0c0b2816700ca133409482d500a2090c028816b02ca17a403486c30e8602840ee8079105d02862c9858f16d101e603486c30e863b340ee81fd03d22da2028c06902ca059c540858f00f2019453d84cd05ee04a416a805080f308ec03482130a9214ec0b2816702d20e0424684a30d861d5c03c84dd0c9e04a453a82d50cc6200411b8a6b018a1b3a03cc23b091a01ce03487b902ca059c1a68345108e04a2034c16502ce0d341a280730252049c05e806904820bba034c01700d20fec03980c102ca059c093816b0126025415a83d9042614ec2a480a1094602f40948353069a0d1430382ef020e3d841548079008a29f454085bd150903060b3801702d6018427480170aba084c29d816502ce01cc09385490142128c05e812904760d4c0b5834d068a05a404a83fb07b20bbc7b082b30552179413886b5008a29ac12d8a74814305940b585e902ca059c039812700d20adc274406980d2005c1a6835707f607c2034c07302ca059c093800302d601a427440658182034c039816502ce049c05e870705aa005c11d816b02d2039c05083d701a222b4421804b00ca018453543d780e605940b3816b02d220b443a886b00ee012c17bc01702d6059c03085ed14d1039e0b380d3002e05ac030860681a70304073801702d605940b386bb0e7e034c58980bd00c229ec092864f05aa2d642ca81dd03d22d22069c0010f52113422880c101ce08ec2478b5305ee005c0b28169158a118c5a7856107ae1fd406a887501a60bca1ebc0c101ce08ec2478b5308c62d3c2e980170ac2114417b816702d20944062860110d613743c6818d07e50bde00b816b02ce018406080e7047603441a6835714f61aec39f81f10182039c0b28b4903d2219446682d509ba2d6439882e11625039e23f82f7002e05ac0b480a108fe0f5c412835706a6071c00b816702d601841a680e687af004400b42f7872a0e5c2f6801704260d4c1a6854306ae0d14105819d0aca004400280bd05522a34177870707ae0f741bf84f31ef90aee2b2890c8183030400b816702d6018430387a48183)) (q (ReplayFast.packedGroup 6 0xab42b4839283930fec09b41a98172374206ac1c90cf6011c06a82010d8615442c78e6c820f163c72c40d5817a08042aa85530d361d4c06a88eb0eb2041c3f540d58dc203542d1858b0b7a3b2c2948591035216e22d1c2010ee916460e481fd0cf506a6202864e820f164c139846304b61d241888ef5101213343ac876708fe08dc2f885ef05aa19b432986250c16168a06ac201020e164c0e4867b03fa011c2b18e5d0ea6118c05e869b04b6154c2c887490e3e0dcc40486cb099a03540d4808a8b23080408385530aaa1d4c05e869b0ac63974231825b03921ea43fd831113c617c42c884cd0cda39841f2869f113619823bac5631cdd083619d85b88393083410081070abe395c72c85631cba02f43a9877508c6096c2c782c31cc203a409b840507ce396c32c84ef03923bca33dc1070402340c370864f080a34242b18d0b1a0e1d4c23186590cf6145a34dc201020e38c471a855f0d36158c71c84310f3237e471b867b8b161994404874d08fe0e541cb8399080a19ec44547998402157c34d8e350eea33dc0838e310c9e10140ff8e368eeb0804083820d1c611d4e1008d7504021b842c98d730f8e0cec2de8201020e35bc327820d080a1abc660471f8402041c05c8dc68dc3157c34dc201017a38cc05c8dc91ae21b8438f8d050d36118c02382dd1e861fd43d486f714111c7e1008107041a395a38ecf430dee2882370c25b0d37158c733464f8c9e0e4a32bc0471e55193e2a9839707ca03441f0457d8b06195c2be462995ae15f228bc5170fb6339a28bc1f903fa381a261c6390a36187c1958516892f17ec30084c3140103ee24b80fa8a33036c7a7819285870b843378798849b0934161878e893f18e42ad86d50b0611041e6447b80161a6c1dc82630a320e4a131c21b10b9046e2b18555053a11ec3c7849f0c3e046c131864a8b9b002c2e641418aa60502297c55b156113b602384ec886317843e643d987b210c2028c0b900a101a629b806885171594145452d8ab6227228dc5d314cd143e005864e888b011c3d8443f801e18a221ec009141d103e2af8a5c8747156c413438b8b26252218ec6390ba6156c2fc8307104d0c5e30f851b0c3900d62218035154d008e1d281a500462052178c0bb053203da15cc003068d08b61bd843d0dc218e429b822d0ea501de001809b012a01dc3da89d881073b3c15c838880971ea400087a1091a1bfc025813f01ba036407f808305e2011461e8281017a30fa178c0830f421bfc246804b027e036407f87a900023b3c40a800302d604d60228c4481071e8437f848d009604fc06c80ff1e2a013409a87a1091a3b3c0418388856304843444083820e000c1cc8628809712343d08ecf0f9e012a040c047008a308a03bc4f513b9012e04080830562012c3d4800100ee0bc404040778006041c1bd801300ee026c04a8287887e276203bc10700060a1a025c7a900021e84767848d102a1e7c37a86ff0db2041c00180ff01b60364139877507320df41788451018e066c0cf801d013a01dc025809510010bc608380030c510ac63d08ecf135d0a1e02380450fd902063d08ecf135e020c3d480010f423b3c24686ff0db20a1c07f80db01b20ac4178808112a50bc63d0848d1d9e2054026800302d63412158c273012a0274406801c850f3c5402681358a5e35d2041c48d0f423b3c3e781350f5200043d08ecf091a205475f8013020e0134143838905720a041c58083080a02f47198915013602540f9818f033e160422289f4850f1e84767848d102a1e7c37a86ff009a353c70180ff01b60a1c05e8df8850f09cc0668107070201341428e0b050e1b8431c85d30c3e160c34c822c850f353c33c89711c1104d63d08ecf12a604d420287a9000212343d086ff1d9e0ac41c483a305720a1c04182f101fe0364287831c81073afc37f80810106036400d818e85e31e842468ecf07120ae414083990026041c40f42b99d7e1bfc06d801b03210ac63d48001091a355c3d086ff0db203fc06d80d90a1e0204158840f0746109400f42b1862e0ae209ac405081a102408380030f423b3c495839906fa114424687a9000220543cf86f51d7e1bfc4058829104a03fc0638a2102be036c06c82b105e20a1c0a5871f13f23d6c09a8a570a5a1c72412c013020e209440fc00306f6207c4ff482993721ea2412c7a90eb21e8475f810700060582405c00306fa11443cf86f50f421b644128cbd101603fc0638a21009615bc00e482580060dec009881f81360254110843f0c5202da405c0030c52309c400c6a1185d1fb63148c228fbf01346ba405787da015a3edc1fb1a111f4e0fd8d748f9b118c1c247b988c2223a3dbc14f08391ed621f837a87830f04247848d1c2d072e0e585508f4b07a43e947998fb608da257c58b095d09a614f829300550996132826900551e36001851907290f8e00183e30aa60dfa3b4c77d1e362ab23a7c58b0cca16f47a947378062212c1e480cf0472071402f804105962502078c39f140603c42a8473188c234e2383c16506fd1c161cf888a8dbb0a0436e46ef855200ac11486d4897f0a6439284bf00551ba626d86888dcf00442b287268dcb295c76085d8868f0edc1a346cf87321ed235fc6b51a8e11846e746b588c6117c69e4015802a1e6442c40158032005444646ab932e060a268c30509a1) (ReplayFast.packedGroup 6 0xe2e39687430715091612283b114491e060c3878103111fb63f689a3076309441d848498e16204c27343fd830e0ff40c446b381fe1aca423ca9f0aa11f5e0ce819904e6067c19a41dd8eae1d0c17081dd046e075e0f081d68b4f003400b45238536169a1cdc2d3073512fe05d84be8a270a3428944ff8ba61f5a03bc0d500ed09362ed824c86630cc4291418d89fe06321e5c04d079521162c98f108c5b157c31642c9843e0b220fac59303e9144e17b85128faf157c52d422d8ab608b2380ca570fae222a1a7c7871d9e1c041a7401d81fe0072110c2210c65210e63c8edb17d9001e00380af12b5146607f8518906f172c1d486d48443053c110483581961bdc77a48338ab60f24005822c905f011c49083388f5f336467087af19bd20b67a38824905307ec32c4827874a209a2bcc3ab104d14ee2bc8f3280c73bfc031853a904f069425a45d983d21762412c58f06210876141821c903f315418dc281091a0c6a176c0bd05d91ec605c8f408f1b04dc0748415014210cc06a878c85db0bb400243bd83d21ec202ec3bd00b9205e2a88f1b0e5e122c429480d874205fa3d1c1fb0a1a1e8c79546cd80021a921f2c1e909dd05361d088a3029a1b321adc59706b60f841f284d902cd0d6e20c853302ce0d6a405c6551b9920067b08c8e8ff73d8473d47ed85061fd20eac46103a907fe20681fe8fd72b2c40b89128fb71de436246cb8732260a32ac1fb0ca90f0e7a083c30d951f560268eda8f9f0a0c50a47cd850a0dca3dec2e10f7a09fa3e4c0bb04bd06de10181b68f8711843ce47bd8f863b323dac75d0f8d1ec61888f4910c9042e1e4810a8f57176c192824e8f3f122c42245a7833a176c01285a68f330e9425e45b78b6e140a07bc0f7033e21b23a2c7450f3d185624586148cf719ec38445f3874229622f8c269005623940ce449b9396235a12fc5db0536097a1dcc48b0f91099613286c6827b067c0cc819b03e609cc09e42638b5619bc1f388210be1057600583b902b9042e005803f021605ea011c48d004505761ca826309360ad2084c0110aca05740088565021217cc489477b94421bdc37a877b0f3e2ab23c8c3ed13611dd61d087d48e3f18e438f851a8ec33e6c4b4439b836a15fc1cd83188ea709cc215402381fe008a392c011068d1c7e30f832b03860a921e3c48b0f5d0f0e1e383c28dc3118c447465783fa195a367c3a507563212350c15501350d4e1a9812c8c470d0c177410f8a8a043a27bc4f7025915a627786cf0969131614184c503250b1e30d82c70c4511be2b0846f1e4d10461d9841107250c0618087608a67104c2b443f38a060fcc28786a109820f4a23bc5330a6a11da161c25b05851b2e00180d506f50c1e467812a831b063434083070fcd1af64cb8303860607c2291c5230d39089611287aa8d3f004477f469185f23c12172cab705ca0db233dc8030e062ada1b5c53f0a8a11dc1b54669876e157431440d186fe03441be43c3878600b227cc00301aa0df21bbc1fb09f10dae42e83b306ed003e2b0800f06d519861fc869086c338f43438e3684433bfc1b080950442293230ac809102e12f2304c40d152d16c655b8f3910cd0bd62c782f48b3f319c5c681a5190d15566d38bcd034a372224ec45f09ad11d61f6849c85eb0fb417a438f871e11d217ac2f506c913e6144883f122e185224ec901042110ee1c98397093a10ea268c1f9123d10b60d781b10055102e0d781b10ac607b41eec26f00550d8e1cf817e866b179446487ae861b0ffc007806c8397175433e85fa82f70df427c837a82eb00240c241719256205c2b641419bf2247c5f4411b8d0e0d32010c07f004103be22f86bc8043271c33d8b93023603bc63d802118da0f7465686270abe158c14686450c16316c1af8c47021a11ac07f8479112d048e2478608820311fc1b140ef81de271c09187590236154c08041238236134411b411b8ac632aa077c0d50aaa154c16a82e1195e04dc26e869f0cd204ac18684ff0282100a054c009000900860108b9300ff002406a80048043158c65583ab00421cb43be83d080430eac0d285630ace32ac06a891f01de31ec623846b0b3e0cd42058cad0eee316c08d8ecf0db21d7464a8961004215d42d8807f015103be2b1835f0ace048c0bd8175117209cc48f83ab034a004c65589a3050232b462d80ef192a02b40e588f281df03540774123917209cc0d285670ac603542aa824b18f6268c1408cad18b6048c077c42d01de28ba091c5631956048c48f83ab034a004c1af8567192a02b447a81711246072e0e5877d0cc1048e1d585631956048c63d84d184b6311a176c00305da1e4409b84dd09a204aa353c47f08cd1a96245899c8d37123406e467b8abe327a330cb930ca70e841e8464f8d4a1a9c2f5460b85320bda164c2c90a29017e02f88f08bdf0b2c08940298052110c05b412381aa155412888c70245128e25d84a289cf011c0fc87b289cb157c74043dd85360bde39280d50aaa0bdc2e2824a85f3035400183fb1e4e10fc1ee83df05f216b41d98417082a139401643dd81aa03d41ee84e68ad3106401644558ad20354001839308aa02840168f7907bd0d3e1a780da81ab159406a45b9834a295a156c19b033a067c0f982ac8b47251c43345918df228822b4c3b513cd0d362c5834c855b19643de84b48403))) (q (q (ReplayFast.packedGroup 6 0x165c4478f61173105460a883a106e226ca0a8c08905f621c40a842fb8742275410c899518761b14023889f18450bbe7cd840081130224177859505f50bbe044815110e226545c54089811216242ca82ef08c20dc456483a113722e6a044c08906460e142308219132a2e6c5c382e10c063bbc5c186a710110e164ca8b8486470e844ea83a104322654627862318760b840a78eef14b205fc1398451127a153c0a180f285f7218c27b8bf482a3265461f408981120bbc2ca837102a20e845cd42ef8b2a16246278bc7008a0532044c2ef011211840a885f3171505462308251008a26e47a187a90dee19c406584cd025e0c8c095408985de2edc61f83a1008a273469d8089197e0bec137826d02a10bee1af838514b102260fc8089081a359a177c25104322434230891712320bbc16a82e11736318c3b085c104de32e2177c251046e3c743ab84cd0df2032c097812b024e0bec0aa82ee9233246461c808b196924661708603046e1d644128c30922f118402289b91e861b043d486f705aa0c1c338490d932a313c17082370eb2209462346239846180c62744f787420dc20a8c5c10c4600ac0a884f7047626fa483c6ed19a900e60c28447006e00e2481c4410afd1aee66f88391a4109e67a186bb05c209e2329c5510d8a1df40228c5f170e194c62b4901985a1e4468948f59dfe37622f1ccfd17423b6c61485d919fd15561888f47031615547a845799bca2f5c6f985791bd915562f185548eb737346e8875b19a90ce6361872d071637cc19c8cdc91e7011c0228c2a91e3039c0c245738b1619942de874d0fb215ca336c273143115ce2d285730cda18944c348ed9cb2396c2ec8c8491d3372c6e685d918a923864708d02876301141d848e784a208e2470c7cf1cbd12de1ff84b68f6b2fc40ff8bee8f130424698452587120e1c23f84050a4916ae3c485aa8637101418d45758f6a15d246fcd2505c233ea46ec84919f123564248cd2919f379c2778df4919b0b8443548cb85c207d22e6c1c507921732464c7c711923bd2085c565038a042a464cf151d9e05c20b0c72d0eae0582409cb9b034a329a131c187030a09440f082628e1707e42c7870b10263d422adc5450ab5148e14685228737157c1cd44c38ba6130a096c5630259229605c88a4852302e4148445588221152435c58f10d51c76231871c813f16343c840898086258404f8088918f07cc419473d8916000439e86c491871b3c64348b98b2a163c65748b78b26163c65448b3932a31d2431c5951ad91b7e00086de8fd7163c2ca8eb08fcb2e4c2c68b9a8f4b165464146df8f161faa2ddc5490cc103c65dc80f1177907f62c787a50dbe1f120a4c40d12c1022e02386b70dc60b743f2878b081a164c0fe865710c6120c2dd8149011522c62c587e0860f133418348af891e27aa280c0430a0114ee36189850aa1140604f853a867b252c36241e38b2e137409b85010255021e04f80470c1a076c04381e306791b2e0cf86ca915b013467b48ab81aa03d2454c04d1cb9229e0268d02914b053c09243758b260dd244dc58f11352266246855110121cbc44c48a3808a1e0a370c6e11919227e0a782a2913b117c423489b8b263ab2090c12107bd22662288a4309f10ac601880d5087e3c9c260847102ca14cc15884f4912f122c2468c6090470e845cb473d8b122672328c5951329190e247887481af03fc06b8f428c7f0e94411420d841a1f1a1bac5951ca9099624983750e79034e0698264854f0a9c55b45818ca21602314c99518f9156e2ad8642878b151431f83c50c5118062458a30825b09bc3004033825a00cc09342878136025414383de911b118441ec83d13dd0dde247837691170694273471d84b61c72444c461108d22162318970910701143cd487d88f603547a0434587fe0d1241dc45f0f21200e401883a8c1b010c30644b9892612e20bfc3a102fd21de0fd8efc8bdb20ec48b8a46854704dc26e85ec81ef0a8c07b89728a5703a409b840507ce14aa43ac2e1097121c61d089d48d4f09cc3534063826e1374031428989260a22148c299029e119c14889b681133d74044460d813e183435b486f85c20ef62c783bc90db14cc1dd46318c621a22435c045137911160f4844490cb14cc03446438c8618a241dc48b0e110ef602283bc8d0b01143424833808a20ea40ec3a5103915f61708ef28953118c254404f887e3c9c1cc804e88330e6421f403188321ba2005c55d00160f2401888330afa18fc0bd43258c720c92431c40d1391217605e825e86e3162423083708fd71ea43f54853873e27520bfc17f0aa11e0e1d287828f370a144e0464b8cea30a21a0c4630681075e0fd85650506075a319c7271ba5131e004879b015e0e64445819f10b90d0612d865c82af1c441cb809502ae18ca098c759026108562638341042a214a1a0c2c70682192a422c0450f450a26144867a8fff36d43ff8d5c86ef1a1c1bb472b8b26165473c472983d216aa389c1a51ea1168614283730b421eb20ebc713033e25f4394872b0e7e3bb442281d7046921860de817490bb23f44ad406f823201ba42dc19f10b30e6425a44b98d0e12e21a0c3410d39215623584d690a7061c223864104e11d6e3ad8f4711d51946328857e8f7b16543de485185c2195a427c8eb17f92136170810490970a0c22c43b18d86) (ReplayFast.packedGroup 6 0x442cb821d008a3d84183828303a62862183c011195a3bfc2c786e718c1087600882450d861cb41c587ed151a3bfc6f940a7843a23cc074857d080a029c62084011981029e12d86c105aa029a10ec21d188235bc02280e909ba35d43e9840509063cac40d8d3c843b165c07484dd080a15f41838045190a0874400430784b61b0c51286c105aa11946e68307071515f62cb8c8d1cba011400086a50ff5029e12d86b70dc63ccc37a86c312ba118c18384cd12e2032c1c5812f025204fc68481f9014e139a183c0031e661bd44ae8463060d156e7b08e5e85470a8c02b855b008a31d43d28c7700223bfc4648c528ab70a8c26144f786ea212467f43398b1a249c25442a38546004419c80450a963bfc373839c867b04140fd8cb11de6312219cc2a30a960c8a151c0f300ae0a8c0228c91188232342ca857c8547015c39586c4828b39bc5518e7281e70cf419c80f3028a011c02282a2828b015c0798339067a12ec00886c30e5a0e2c2cb85c9028a33fc2688e4c897731d471b81fb106638d219ec0f30672015c2f084f70976011c02285c9067a21e46198c2f0a5f07ec38944f78fb61724479433980ae03cc19c84f7002214bc0238045190630a477f835d18a631f41bb8c808a5f015c0798339098513de39588b286bb105c22a800486af105c2f48097065a0d5a116c3b704590ce608880110a960ce4191884909ca30e41ae8c3289cb10442a58011082e0d1c002845509ca041417081cd195e329c65a88130ad113960f981fb012e32cc356884a86bb07ec4264339808a0c8a161c011048a0ce2088c72b0222324464582e10c0607ec4f28efd185631545448c8e81e70b0c02980f285870b0c1ba80f3002213940228c83187e31dc77f8c53004631e41ae8c81051231f21aec0110ba618e4116839906ba208446244e580221b0c1c5862889870dd436242c381e6014c161446b88d632546238281091a0d3c4a944bb80221b0c1c5824512ae004477f8de8893f3bfc62e446b9dfe316a201ceff1bc90d760c687350bf10b0e07982c30b1e0044191804506ba0f4477f839c87a300440b0872f1e3605c21cecc63119631721aec0450b1e3274170810503f6325a191c011048a1b0c0ee838b1dfe37d2161c323008a0b0a191c011195e0b840fa8ca88587152c00882450d86077477f8dee81e72aec07941d1991201143ed40f380ae1cac07988b282e73bfc6e941538ba618e40a9853d0a8a156c25d8403098626841ef41538a5e05cc24f40f380ae1cac0a98c9105c21544079814383ea322a079cf1b0c0630ac1708003191607ec4f28f031dfa31541398c8f029e119c2e980f308fe12640a185ef06b9054e02b872b022301143618743022239cc2ec8e788223011417088cd1d9a07ec73640899dfe37da02bc0570112157c2b1811102a600845c28b970b1e11ac448415380ae265408bc58f0b263062088c11100422e3c5c28b971722163c23588ee8223011408886c50002163c3bf8bbf18221a3c60d41119776302c42a8c0680af022402b81110abe158c08b80210b1e20942a882dd0efa054c49e879c82a7172461741178ac60d7c02286c50002163c1ac8a10822302242af85630aa60444010858f0aa21df44068c431932288c64941118ac60d7c02286c50002163c3bf811107420d641b3411189ca35fc5118e8a80af02242b1805702222fd45c58bb717e6045c5f741118ac6044208bc46b013d04460e88b8517362e5c3f2857c80af02242af856300ae0dd44bc8847136231e41f68e4a80af02242a980570a961b1402286f7142e188a02bc0890ac6154c02b83a1022222e40bf4111808a0004362877f07a21faa02bc563129a015c0108c9d18860b0c64c40578ac62534022832309ae250c272401983f607a423a805700321b92044c11702a6044408b8089073a2a342ef84f7173220bc2e48b828bbf2f1441785c9173913de2cb8771132a164c262cc1f105e2eaa1cecb8f008a1b142c98c088223045c088815397162edc23084d717dd0446044811702a60e745cd8b9504320b8430181fb170e2e0c20b81111dfa2e621cec045073a2afc5e3439d808a118426b8abf1839054e6078651171d045e1ce8089022e05440a98c7d0b2619d4151c5c91851054e02286c300021a343d4877f0bbe236a0a8cc77008a00044128e40822f0e740a98a8d0546054402384c509ee0a0c0e98eef022e0c4227bccb3189a32942c98888898b165c50b833d184630cc219cc3704b607ec26241518d861b1439687570d1a0544659433d8b2e285c0a28c3485472a3402286c300021b1439687570d1a05445138d9a82a70e74044833d009a086462b80e9026e0a8c21981530f6d0cf6044804506790e76044839d09ee1e9461f8c7708c220f432544f789ee1bdc627862318920864170841703f630ec0888efd18991bde3538a0519691a9e2ca889289ef0d7c64e859505c2180c6168c9703f6279438981051e06315c6498efd000609cc233814f193611fc24c80f314e217bc2978c98873b02241ce440183f218321cec045073a10040008a2688032a944ca4323808a0c8a1cecabd13290c8e55f8d8685f723e42358ee683a326542ca839c80f707ec03d8a4681130134044415185063bdc0e881928113054404485930b1e16245e08b9308c226e4564408982a202241c28461132a)) (q (ReplayFast.packedGroup 6 0x31242f68c4c829b00241c28995189214bc6224059810200040aa81dd000600240a6815300b216242c9872b157a075475a405984d61b1c16a876d04e6175c0af82071922016464e414d8002175c135808102aa077400480030eda1b1c16a8273049601140af821d0f46162455e814d1841092e6488b9b194e118422941dd8d5200020aac08100021654354800300121db413981dd02a6165413586c705aa1db4139815f02aa092a02cc46104ba291c3968f1b0ce2112c56584cd08fe225c61b805180b214f4028425d972a1e7c659415f808a057c16f424b990a322c2f68c8e82a700240a941dd81d6055623087c70d8a3c5c4d88ecf1d7e011426683e703260f7c0fd8405172a258464b40eb83160f3c36280450b3d0206000801980221aa2000c25d0032000455280eb010226546274081957e01140408c4b1882105c22f8a5907320e4a000c01902aa03ac000804505f6324465a8593111900060aa80010d8620943468eae82ab2afc07585950032055444988f282ab00640758a170aae01142ca8155112632320aac463008a011c23c85950316202423f89ef041230cc61881e703f619bc33f896a80330cdc00881550646055419b80110b2a0064362804518822e1449e85f2803335bc5dd8c431b0200646bf4155866e00440aa8307008a32e464e8cb50b26077210ec7a31cf105562ca83370022000c125821d157e0114175828902aa326c64b8c99029e07ec796859b099a1014143415588c2055465b879f172d0a262ca8c8f0dc2321210ec0110006197c14e8267157e011c022828905860abc10e8c2c85870a7432f8003043a30d2144c29d0cbe23cc10ec467043a12642f7424b84962afc02282c305120ba464d837718ad0ba6230889702aa208c402424b8bb60ba402282c303f616541888ef51e8e3d243b3819304e6092c128833d11da32544d58c98867b154478d83111e920cf4230856d0ca50cf6474892519190ba62ed87a305d10bae023804505d50c8e6d08c4f1af6117c26b8d96860f00043bf83110e561fac2c78abd12d2307217dc0470a110bae61a8c2d170630dc3ba8c2a85132e346478c5505123212174c595132a0b0e6458b95192e259462e42af88c20552151c3db1ef23b4213dc00d0d510976004833682bf3ba475f81e115721a8a0aac59505f623e45388f2d111e296437a8755090a12042678427073e057c32787470e963da43b783f1135619bc12e863481270554049427980221594464425988c61d1449242258fce08942a3424f802215941fe8305048b1244250837e843b17040a785d083cf099c17141dd99221d845cd409791862e3201bc1bf0d4600dc7c0809683af3414685894f1a19026608c809883a7340c6888847174906f601580e710c1068e337871511f105d6174824e821316443fc40cf8016008400480cf0f4a31dc002804d18ea1ec444c8c52819f002c02284c280bb165c20b893f0b3a133426c805d0722113a01cc009038a033c11c8447007200dc1658910820f071441b80ce815300dc4ad400b8016021e06a80a90041002e010808710fa021c010800b04321ec44a8403d8012071406783c9088e00dc01e400b8212021c010800901d21014362804508d6086402280e9080a1ec400481070016127c4148c588213021c010810904321ec45594109810e008400487b10d8a01141ce83d1193a279464b410798ae042463040878042041c0438a8d02ea08640048eff0b921d6a0bac021020e002409d8004820f05dc3bc8107010e05dc0108995191607ec00480e91dfe101440f410782ee041c0bb8087004200244248d030432371c0ba81e1037a17040d182eb04a2061c23980c4837b0b9c0a14175801211f40ba8189037a01cc2e083051149068e64280450432371c42482af1a060b542e0418f873e0dc20a1c3091149021e0108009010e05dc64882e1028505de01080090e3503ce12889d6810f008400483b10042011400489b900ae209475740578b2a09e2010c02100ae021c5f48b8b008a00442b286c307162fc2043c02100ae021c2b280f2810f021c010805701e605dc0d18b8f0b92063c0238b82834700445ca81fb1dfe03a418d8b86831f004454685c9098a164c42481d7175d05de022824500221b0c1c5869f17a9044677f8bce81e72e340228001109d021e0108057010e00440798b9b05c207d45ca40f3810e004402286c301e60e2c61040f38b2a0772043cb8d180601142ca82e11dd207a45fd402180ae021c2a985650042285c3bc88f30d890086043855f0aca015c01088bb014f38c471988271c6d00862b2855f031608643ed8045004222f4642859f190e25ec1d282591dfd021e04380a701e600440888177008e0114614417780221b0c396838b18fa33fc0fc860d09a210143338e4c822317241a3854b03a503ce043805710e5021e05380f300ae021c0888177151a063c0238045184630cc2198c34831f05dc546811100223bfc1614177822200442a58323008e011461c82e1067904462e4854b0646011427240878316087447985170d861adc42b872d0e861b8c0c7819303460a0c13d8111151a343473b8c8f166e2ce40bb859303ce021a10ec5c90221029e07982a3014e165c7b081510a76011461f8c7f18f6320424585a283a71b1418880451e8e31f42dc8c78814f015c07982a3014e) (ReplayFast.packedGroup 6 0x72407481a509ce21e4444811081d3002c0e4828717462ff45fb81ff17f5029e01180a70a9603a4005800d003e158c00088491a3e237c0fa40e9803e002c2a58023031603a409887131112145a098c00d021609442b1854b1e4e10fc237845107a6110c030812f106904460c585171a06342440e8d0681d3029c09881108047029c00581f90392008c10e80e9001607242cb825d129620aa12ec15502fd03a600f800b0392165c30285630ab639940fd806301d20c6c6e4421d8b2e2fe41308c12804707e412e8287001607240d2800d043a008c144882707963d2a12ec1f904ba0a1e00581c90b2e0554415425d803e002c0e485970ac618145fe8bfb17ee22c4031829c83f3029c00f800b001a062c2a5810b04a2026412e81f9050e21c4151c00b001a007c2b18e6b11963992143c00b001a007c2b18c131196305a12ec01f0016062c006810b013209440538111034a08bc36e83ab03bb002c2a5800d0de23bfc0ee422f834a002c2a5800d04573bfc10fc00b001a007c2b187271015087632a8e5a8223007c2b1800b0a960034058872710a60442058c00b001a007c2b18c0311962ff204cc26d001a158c21f846f01320f4c07380b1061907e63788e8683bb37bc3808df4819f300c5e689e517f9029e0538001130a033c09883e913aa0292098c01f0ac6002c00683fb087e11bc1e9821b08860f7c379806a819f00040988bea814f007c2b1800b001a00040c581dd090e06140cf81c7043e08ac03687f307ce0fec05280cf07b2029c1b287770db23afc1b681f9123d077600f8abb03b907e60fd8dbe819f38fc0678bec814f02940008beb125e029c5e541dd8016003400f85630316042c13680e70132027405240cf92ca36ea053c1eb001502662e983fb1e4e10fc23784710bee0f4c29981c1096e02c404c83de814b000471a80a717d1008600f8563000213da005c001001600840008d6509be30fa010c0a50002033c0ee8985004200240fc8ecb0e7e1c6c0008e370bb238d20fcc0010042002400f856318ea22344248c2883bb000443e802083b30fd40b285ba819f007c55d80ce83ab07e40fd8cc8838b011402b41c1864e23920ddc5d304760c920bdc711000d042e2e985630312042c3c041778ac620dc0c24145801a070c2b180e702a606240df83dc82632fb43da8ba0821718f43b540e5803e158c42540a58002002a043c1c111f901060e282390792042c16682cb0b0a08bc0204071878a0edc0bd401f803e087400f8001010d007e00080a5001602740728001014a002c00f89b3001a1c9c0ee83fb03923c9c03c8ed108ee01c2072c001014a002c04e8001014a002c00f89b3001a1c9c3e38ecf02ee0752052c01f000235946b4858f014a357c026883b1e9630fa052c01f000235942c780a51ac2359c76581fb0e7e08443488c3e814b004400f80011aca163c05281c9004230fc02281e90e1a23244b68f40814b0e0400f80011aca35b4317872f02ee033a00fc0a50002007c04e800a814b007c000800b014a07243bc8311014a007c000800b001a04c415740a5803e0004005800d050e029439587271dea3bb40a281bb03f6097408240a5801a0fec79380791da211dc2a58071854614fc27e868900e20784052800d0e4e3b2c39f81d8814b107405280e483b3105c47a8f0503f60c5417081d8850f000400f800b050e07243bc800d14320a0c157c001001607243bc800d0e4e165c77f829d9ec23742144ceff1b990a1e2a58001003e002c00687270f8e3bd47678eed02ee05140dd81f504bb0b840b941bb9cea0ce473c4177801a0fec21f807907320a8c31840bf9b9a232c6e9408f906226c200fc01f011e0276006871a811f00040bb801f80020974006801f1c6a38e42c784311012212423f8cf713de38c42468eff1b6d007e12e800d00020fec0e48f27087e01e4768845108ee0e64151853f09fa13ec344806103761a4404e841d1c8239147248e43015e023c4bd866f034607ec5f586d9116a02fc00f41bb84ba00341fd807905461a24202843f073200044c281ba84bb000425d8001004221f40678597130a3b2c39f825d18ee39042ec8e4284bb000400489950fc23bfc629424b8c120e2a10ec0d51e95081e3768ce283bb07ac69e41d59dfe34f20afc351132e1e02067c0cf00030bb400041559296164c3bc89b30b1e0dc41d08c1882a700344784039838a157c00380388217042c2e6414d8abe06fc0c282290b0103ae0cf856880b309ac2b185d7095601640c4408184d61b1c3b685630bae125c18086810a7a1a0a03dc56300221f9c2a380598f020b443b540378d32128c15a4001817a3d2c000826b006e2a9435480030eda1b1c13982d500b2011403d83bd1b25016662481fb032620b462340378102000401b86a900061db413985d700b21184075804509ae1e8c75740eb8a1a32d202ccc91108a39e201bc0590102000435486a70b2a09ac00186c705aa00242eb80eb006e01143d18ee903d239b201bc0030eda09ac363831f05aa175c0c58c8b0cae30ac0f38417006e0e4c01484b281d71db413980ea80b30204000826b00b205346278d7b1b0e0114026801700122f1c1d089cd1a96197c39e8da2829b016404080010bae16543548003029a054c0aa8d81108a310a0aac0030eda09cc2eb8155008a211439e8d9a82ab)))) (q (q (q (ReplayFast.packedGroup 6 0x7c01d80230042002c006805c8077008c0058061007601ce09d8f4a8077007c00585630076162407a8778807700c4011800b00760724103800b0392062c01885170046003477f85548077008c01881dd00c2002c00680e903d600ea030c01f1576018401881f9004501862a5806100620084011800b001a007c2b1884914320a0c6668889175d018600580610b121354395406180620084011801f001600342b1818b041201cc1fd843f08de01e41e985570a6e086c221830d00f61a5c1ef806102da09b408f811902a619b419940738a9600c4011818b0a2e1c4c0584031803e2aec01880730b1e16547514073804600c4010800b001a007c02ec5630e4e1f1c1888ebf0eb2246c20140318062172400580310046003438d869100e500c600f8abb0016017476d804d00460174005801f0ac600c4039c54b01290176005854b001a01cc77f805c812b05540fd817e80e7002c00f800d0ac63c9c21f846f08e20f4c29984b70d120474782800a80bb008c010800b001a007c2b1803b0e4e1f1c2bc8ebf0506170c2868bd48077008c10f81a5019d008e005800d000200ec011871b1c65008e00580010076007c0068563130a008c42487c7062233fc4568ebf1e9207ec48f85e280470004011800b130a00ec010800d03161c6c71d8e371c6a1f1c2a881fb1d7e3c6c1a6814100ba0d82011c01f15760004005800d004600ec010801f0ac60dd44248cbf1a0233e43dc8cf68047002c04c800100760f6403980a513aa008a039c0010b1e390471a83711ac900ee010800b001a007c2b180011e4e10fc22883990076393c3dd80e91c7d00ee005800d01d200ec00f8563001610fc1cc8f2708a20004010800f130a01cc0fd81311c8e390408d8e4880e7394c4478e428077002c00f85631e4e11c423785330d1213340008451130a3c5a010c18b0016003400f8021007602542b1815d00023b6c0268a8d00e638cc73586031a0901ce0c5800b001a007c010803b012a158c0ae8edb009a13cc2c4820700e5025676d8417015e02541ab81150f2501ce00f8563007600840ae800100163b6c02684f30b121e5c006810b1c6e1f1c424875d19ee131c06689ac8077002c00f80731366008408880a7029200ec3ea820c829300840398111014e002c4d98edb0fbe07ec0ea40a78016007c4d98563001e00c40de80a6822301cc010800b000204443ea8d5e82230084005801f0ac600c40a440a7936605ea039c073003e008400580a70392044401d818f0faa164c103418f803e002c010803b0ac6003474e870b1a3d00ee2b1800d010e174c01d41118042004c005804900020442053c073014e063c010800b1db60134151418f803e158c0058021087e00c41cc818f03fe3a1c3018d1083ff002c006801f0ac600040fa88df008e092a0c7cea70c06347a053c00b0042004c0248001014e0446719804d1085029e00f85630002002c2a58021001a00c4088407380e6029c00f85630042002c00681ff0b2e07240c7817b041a1a344248363114e3b6a106c021040f002c006801f0ac621243938906831f252c0c7877883ff01cc05381f9004107760de81dc83f307742a581bd83f6002c006801f0ac6212439381bc83bb152c0bdc00b001a007c2b1884902f506f6426820682f71c9c539800480e7002c010801f001a021c2e9856302f600ee1ad863b007617fc13781bd06861a542cb84dd00e619aa0bdc021014e152c0bd81fb003e158c00580311db60756026817f803e002c0068563020a0b8477f863282f7007c2b1800b0a9600840188edb014e01340aac00b001a007c2b187270511042e0268e34814f002c01080a702921f540854149803e158c000800b130a0034793843f08a20e6446e81318002002c006801f0ac6231477f88d48217000400f800b130a00342b180f1909233da053c00b0042026676d804d003e158c0058031015e00044c2800d010e38d471b85bd03f61954106819f080a05ea018c3fb1e4e11c401883c28043007c2b1800b001a00040c5802101322a34053810b04a203c46b18cc50c063642078c9b301e204c40ea871281e300045db888b197d026600f856300160084006809901e22ef46628d8b1afa011c206838b0e5e05241c384191ae103c60058021136603c4005801f004226cc011818b001a042c1288131034a19543788d9c8133002c01089b301322ef46be81550b2e07240bf8d7082ab007c00580210132158c6c581fb0002358c4d9800d109a364204cc00b004226cc04c80f18b2e072407881a502aa097432a8d8082ab1f4c6b98d75103a35ba078c0f11775026600f800b0042008c4d9800d0316042c12880990262069411783ab04320772098c6f1178d008e0008d651ace35844138bb68043007c2b1800b001a062c01184f3151a16240858251014e0084098801f0ac6002c00688490de23492098c01f0ac6002c00680010223212467d4021803e158c005800d0046062c0538a8d0216094427985890042007c2b1800b001a212408881a51112002c00680e9045504463788bb081d30be40024021803e13cc2c48563151a002c00680e9034a26d401040e98016003400f8563000221245d040a7882e106c1ae89ef072612541ea816706ae01b2011c00b0046029c2cb81c901d2002c006801f0ac60554424882b1a0903a601180a70016) (ReplayFast.packedGroup 6 0x176030808f19ea1f143aa860501ca017465e8ceb08c6189c09c85ea811f193408f8c270392339c08c808e826301841f68791107607a44e984510d16039208fc0450139046e03087c4807700ec3ca8cf4807721f43268725007501760308cbd08c633cc02e888f19d101762ae85e100b9046608c810e811f33d4072806108be023a08cc117009a33b426b85a7184d045e2308cbc822b01842a8410f80c232f42a8810f141a33a2087c06119ca043c2b181150aae165c67a8ced19de1f143e386c50de21d343fe804504a2309c00688e30312067c3b587050c4a33ac300863919e5045665e811188c2041a087c0e500c2117c672804d021e11342668cbd04b60c4437d87590625043e03087ca820f01843f841058022098a07bc3a1074a341207ac493050a0a9a078c2990ed903960728cdf0d3e02fa072c06101ca345c13c80be81cb000467880bf09d216dc1db819f073234bc69484b51a41018e14681b300c62b7a05fc0611a1602fc68b80cf8fd2224205fcd0b017e000467880610aa21b6c03080e50aa21cbc06740e580c206cc16989730d75033e0268bad07420e24495847f01ee337a05fc0611a6a342c3f4888e816b02f40ba40b184a2068a057c06103a5029e1088b82814b01842de81e907da24e2051c1b3044d027603086c48133123c2d84095808a31ca045c5af087102263c0815f04e2071c223408385960b3c0c34015802a184448240618a96020c2c480610ef207242b288b71ec20114366889a80c3152c030852b0107163c2c985890a9600044a58e21142e21e43b28083008e3aac1c18778810721e4030858909d216dc26a819f0732140445b407b801a158c2fe840b02a501ce0268e0680c30004030405f80be256a037c009036601fc14680051dba111c0c28187047a001c7c0819680c3018408b806d80fe10f2031c95b0b7e043c0d640618b26163c71040398aca00e202ec36b0b6619a42e783510a99016677f8bc88077004402c40398ed61f9a01acdad0392137c628401f9b5200d46d78dad003e00ec1888db51e9207242e48c51088a334201acda71b5236bc2c9805d1b6200d45e480391b6a0acc6d58731108d00e66d38dad007234e202ecda71b5e36b402e807318a101762c9883a807736a417083bd0d22314201cc4611b5e0134170865719a227bc002847f001a1dcc1f68c50806b002443e871b1b4d00c620d89ef082e12541c9816902ce110c27a83df06ae01ba016ccf3008631c2010cc670086339a00fcdad0b1636ba007c995185d002e16a83bc8003007c01082b30a960004007800b00e6007c005800d001e00b4074800100420acc0118038805b00040058021001e00341a3871b0b9227bc23f802d050600c40fd8a3f0016008400783bf001a35ec0b98519180500c6000800f0042002c0068347003e172438d8417028a158c73c82e1020a07cc350402d801e00842e4800b001a001438d8347003e008c01881a880030004007801f00160084011800d0ac600b44248cff1a02269477f8cd2805b000400f800b0042003c011800d068e1c6c00285c91c6e38f471d83771359008e1df8145068600342b185d30c7205dc0e08a8d045a0e3427f816d0d421f8c051856b09fa0e3a007c00b013a002c007854b03921de2007c02d004600d4007803b0b2e238400f800b001a158c1078e770116343201dc023005a00d400780398316145c02e400f803e002c0108145068600342b1800f07f60d143af80b500da078401c803b05061f4468a80631a3500ee74d86031a3100e6005800d003e158c1fd80211e4e1d7c0a28343068a02d403681e102ca1ba428f84db02b210fc1cc800f0a4a1e143c3878b0e5e1cfc7768f4702c21a4c3c481f512360b840444035803e00841598023003e002c0108035005a00e472f8e5b0a8621da01cc00b001a3bfc005800d003e00840e18039019e00ec03081e101c901860308dd31b9a018e0fd813280c30a0c005800d003e158c0b084930e06020c55b87510b3235ea01dc0311ba100d6006803a8047007c2b18021001600340bb81470b2e13fc0b681070ba600b40a28343004600d43f180a300c215ac15083a71551008e00f85630042002c0068177028e165c27f816d028a18e42e981c1020e00b4011845904e6187c30e833100c2126404d852d08260f32030c01f0ac60084005800d02ee051c2cb84ff02da116414080be80bb007c005800d0ac604141708e7f0f9e343a018ce7f13ca39da016c001130a002c006801f0ac60004018805d11ba007c005800d0ac60004078801f001600840a28343001a158c00083fb1e4e10fc237834508e21d7c2288399005a02d4374806d080a07841c387850e7e1a4c3dd8d0080bb00c400f800b004200342b1800100ba008c718405d8002002c02e8597039238dc71d81fb0d4a3d1c41f80631b6d0176005800100ba38dc71e8e3b06ee26b47a5405d80160034010801f0077158c0114031803e002c010800d028e05dc2cb84ff02da00c40cf800b001a007c2b18001006a139c67b403587f610fc01a806c8063007c2b18021001600340bb81470b2e13fc0b68145068606ec0cf86390ba6070408381c30002008c6af8e3717d207ec3d98eff1b6e043407f887b039a2202011cf2708de0d1423885330dd20592010c021004600c401d805d0b1e34744178ea080bb)) (q (ReplayFast.packedGroup 6 0x76a0eece2b1c5a36c424788751bfe0cdc008867901c1076e08f8c6e80c301843dc41d780c20d020eac0610c7d074e0308900839b018417741c780c2205a0e0c061108d06f603087cc837701843f041ad80c222620d4c0610b410696030870e834701843eb418f80c229620c5c061078d04f6030813c830b018430a417f80c220e20bdc06112bd05de03084bc82eb0184434417380c2284a0b8c061140505a6030874882cf01844d8416180c20dca0afc0611e2d056603087ac82ab0184404414d80c2281a0a4c0611de9051e0308eca82830184779413b80c2169209cc06103b504c60308eee820b01840ef40559c5a011c02a40f780c22752078c061119103be16e803a81cf0a1424686630fea030c3fb40e580c221c2071c061062102d62ed82970169038603089fc81bf18e430f832b0a35033e2538f70818b00ec050c047013901c66848d07055a341200bc461198e11d4611400f80c22242005c0a100160a342ed829b0f1e066c124800301aa14440c4400b801e002c00b848d014201c414680c50bae026403085630aa220243978451071217fc469864901ed0316246828d018a06d42af80ed0b02066c11482950056082c48440c580c203942a8880914e21cbc22883890732038407b40a1802e003c005826b01420392057c55f029a160411185388143018424680af101229c400880a0817715143238318815f018424680af101229c42b280a188c63302038c017019a0a3400481b300e2099c4ad80a1126502be0308ef51e2a206446489251981028614682b7033101c603f80a2802f003c005801700120b4c0d986d1095603940128cd919c221042458cd500e2151a012c1b30d71005e007800b002e0a5401287c9015d009600b8295173e028401288d104a9005e146801701761f245cf802504d61db412a819b00060314364402580c21f2409d8cd91976176c14680e50846118c49a8025108e11fc47f8cd50c3e132c45040bb802e003c00580a1015f02ec21580f101ca018477a85511e2a1df405780df027102be030848b0da62e7431f8cc481430184007800b173e33840cd81b50f323362038c0610141005e030800f00160a6c14c8b9f19c2122c00b8071014309ac0728935197501c6030829b0532336c139828d03da30941778cd50a8e0a2c0da87af0bae125a00bc0610aca157c038400f801e0bdc139885d0ac61594305801700c2039477a85511e2a1df455680ee801f0bb442e8017051a08c421e80af01ca003c1288267019e039c05084bf173e335467086b508523362050c0e501c62ebc0508ccd0fd21dea073c1b50856050448440e381ca038c682897f174e1dec66240e380c2039432e8ef50fd20d643b3866f03ad033e0308267051a16dc27487250732067c25f80e70aa21b6c06785e5174e0db466240cf975e0db4666400f80c2038c274819f0b6e0e6406781e105da02bc072885d001e179469585691a61003e07187250d22003a073c06119c2179466c40e380c2033c0f082ed015e039442e8017051a038c13982950532039c0778105184a20ec66d410580c204143b48c371a561f742d4410580c229b2077ccd51a1a123c2ac8d0881c7033c0cd816f017a144a067c1890fce060c00180cf033a091c1b789f2819f01840da819f05da02bc1188273019e018407280a1066a3412064c54113a21292057c85d051a175c1358099013e00e439985fb0b5a298204fc23f0e820e5200bc2ed1a6e018400b80e50bae09ac0718ccf19c6123c40486c508c20bec3488d0e813309ac0da840f121203b42d387390d8d005e00b843d1762027c692842b04e60a64667809919c5027e0308d2d12f61d7404f889d1a1d005e30585650ac6157c17b8ce31a1e0394692827301dd002e0058d1b00c2165c3ca80e5002e30b40e48a351a05005e68981311a061594522400b80c202f40a380171a06032400580e508be02bc08289008017344c2d386c7001630b2082c1b50abe00340c340c9828e005c6818ba51a26094413580e50fd2330c4d587f90df23c6c51080c910ce335c07e847f05e1005e0308011002e03942b28d131dea1d9c082819f036a34440a4824d031234640f085ab0bc9052612881a308c6330a082c5650209051e0308d1300120b4c0d9825f002e344468c80e51dea19bc31387670bd6253c22f82510a8e340a068c355048603420a0c2750b0104ee14d842a801f018400741399a323334691868f1a1904ce46980f781ee2e8a08cc0610ae9045e0308f9c821f06c42e2818281d3018476240a19a1a148c67b409f8b6e1b2c274408f80c21f1a038c0f709790176030888e8077018401d8ce7009a023c67a8ced021e0174613811901ca117c0d182510fe2154c006824d027233ca02ec117013d00ee008806100e233a401d80e500ba33cc0478cf50f8a1d542b288c919a233b405081a304a2197c67284a9197902860478cf508a23c9c1bf8c2707ce1ca2038c56500c2023c67a803b01ca33b43378cef00ba33cc0388ceb023616f43a787d90eaa1c5c2d2403b80c2023c67a8ecb0e7e0284074803b184e33944668cec814301843e38ecf0ac23bd478a8ce902e204ca02ec06100ba158477a865b02721144050861519d102862b0837f07f20df40478cf5007619cc0508cef19ca1054457843b19a104e60308ef51e2a269c099ceff19a1) (ReplayFast.packedGroup 6 0x239c11b403f80420e04000813d003e03342288679063a15ac06f890f0d01008e0108145003d008609e8001009a00fc7058e010042383406880d50006071463380231c0a015419c8d4e807f0004026813d0042383403980d10c86007a010c13d0002013470080d101aa2a342e481eb0042027200dc0d1003e0a040788193032204540cf81f3003e12340688281009a000c39787030712254c34d80db0732101409f808501fa006c04d803f174503c675f808e81a3000409080d1003e02f406a80f11bfa050471f84e90b6e10f40cf839917da0544359804505f231e20a8c0d1017a03c46b14141803e06b409040f1803e02f409e812100060d1c07881cc827b000c0b5412181a2013405e80031c6600040b5820e821709cc05440f181aa03c2068c001009a02f4068820f024238c4035819f1c6e042c25a85bd011e0e6419d8393080a105c35788ac8243007c1c080bd01a2000410780d5011e3b3c495843d07b1034608e8001017a03446fd80bd05f2047c63240d1803e033406a8121087a13a401a81b10f1a0be401780d1049e016c094803903f2056a090c069017a054208ec1ad003d0406767875d02020e22035c0d5000606aa003c01f019a06cc003806a823309440b0403d8e6e00f2089c1bd003d037e2e9801f019a02f4001871e81a313a40d782250476177205cc16d03360b140cc40a98572007c06680d50006174c31c8317006e187a03ec6b10226132427c407981aa000c03c407781aa2a3200fc0b9003d016e2db83b3006a13a405e824f0e460824094809305fe1fba024c3af03d900e6290851d072d00d62db83b3076a03540018f7901a1007e0ff80390006012400f816b006a37b46f0805b1bae01a44cc81d71bd617f4035807680b700e40ff80d5082216dc23d82f909d21c8c1cc8bd318b6067c28080a919b500d600f8049006a07fc02d80df00fa038c6ec8df51e920be44668c5c81bf000c0b5803903fe03546ea84110b6e11ec17c84e90e460e645e88c59033e140466c80a9882e055a03ec1ff01c63d2403e8ddf00d2233462b407d8b6e216c274407986a20d240f8848680b707fc00f838100d200e402d821b18c101ae06a845b00d5016e0ff8039009200d402d886f1bed01ae06a800315be06cc054405b808a035400186de803f012401c81ff01aa000c000801f030a36ca024c0bd007200d40ff8dc51b7e36f46e1804900023692024c687017a000c0b58dbb0292051c32d8529043636e42db813d10b100d602481ff0b2e01e41f388ab0f1a00d46eb8dd91baa0f9462b403583fe00d402980390092165c455807700b637cc6f18bd500d6317203bcded18b637845e9806b8916228a029c597115602f406a80a315be014c35e405b83fe165c03c83e7115600e40a3811b0ec61d3402d81c71bc9016e06a800309de23dc0f081e9074a2b7c5c34035800200d40ff404983fe0004001816b006900e606a8a8d000207fc05e8039009201dc03e805b1b4a01ac629407d800207fc6da806b18c501de00081ff1b5a316c035c02f00d1016e00081ff00b6143c017806918ba31645c385bd18ae0e9408c881104fd01a606a800307f610fc1f9806b086a0474344405b83fe03540018daf18a236ac21f8399043d012600081ff017a035400182b902d636a46d28db518a20b8445583fb0aae201c4ef847f0282037c02a40398002000c110803902d6012201cc001044200e4024cdb510de36b201cc1ff0442011402480d50006143c017805b075e00e403483e700ee14d426580370d3a1884139807d03d21ef46f7407d8b6a233c6f7407787f221943304069805e0354001807906f60dfc1f98557098214dc34c869d058d00e60d083af01aa000c2e985fd0056111c137818900720a2c39084cb08e214cc03480770cc2048202dc1ff0a1e088402280d50006016c1f3805703f9016e0ff802f008a0354001837b06fe0fcc228843500fa0f7a017c0bd01aa000c20885b708aa016c2f3802f082a0f8c03c81650aae08544f64221808a02f447d41fd9bde338c0fe8bd883ff01340ff80011b4d07fe02681ff1ba6000c0b580bd1b6e08846e48dcd1b96088e13f82730559088602680d5087a2f340ff8dd3000605ac6e480bd1b6e371c1d28dcd1b96087e4eb856f096907fe026800302d6372405e8db701aa165c7b08dd103fe1bac46c421d830a356a074c04701d1086e00180d5030906ee21e8bf8809f035402741458b2e06ea06fc0df0289086625785bd027613ac33b41eb80023804705821904a207aa10cc00d031207840008e0709da172401d41eb837a07ac00f420f809a37e2106c1af0d5508260ab806907260e5c2218220840f081c6008d791cf61c746e8420783fe35dc5ff879b1b9d07fe0eb81731a7907ee230800e83f30cfc19482128127081404941f5891a05520efc5270afd017e56f81b30bfa017a0eec3af00f5076e07f83eb1e8507360008dfa80d70ffc03584430a05031e26b8e1080cf04bc0338a0b018d015602a8e2683933d24071405580aa2f8c00481c90e36382202ac1cd1c2a0724704852b00a9073602a81c9018a165c49f84cd0cf2057a0e4c0550392076a02ac1dd00aa00ec0e68db103be1594008835d01e238520e6c1dd00aa00ec34f8e09009a3d2c002800917c631bc5448e15039a388a0eec1dd0d3e077e704804d1e96))) (q (q (ReplayFast.packedGroup 6 0x8601780d501a201340018a8d004239d473e81c510a2323405f83af01e607b2010c0d5151a00bc010843d01a2013412d802d13ae39e2016c46301a2096c026801f0d1a275c37c8a2118050086017804d1aea00bc026801b000e034406a8a8d1af6088c6b9401b8026013406a801b004210f401681bb005e3052016c01b000e004c068804d01aa000c0168e690f1a0be475481c5194900b6010801301a2013406a8003005e2a347328e6b038a321c7318d71005a214473381dd1a0900be003878d005d0086000801301aa001c0268e03003638740688003151a0be470f81c518d5006e00d8001002601340108e031c3e008e3c680068043006c00f80d1050a123c0038013009a01ac0cf8021004639ac2db839905ca3642011c007003e0344142848f0026013406a878d0dd6399c3e08d7080430354003843d002601340dd878d182d006e00d80010026034400f8285091e354c0268e03000e21f470d867b17bd006e068801f050a123c06a843d10ea16643a886ff003e0344142848f0026362c55b8c12800f006c009800700423a1c0008e0f009a395c06880d5000607140348c928043004c000801b000e383c06a800300422a341b440218026006c003801f009a395c0008e0f1afa034403480531926220c602400781a2007c02081730036008c74580230042007c0688041050a123c302803f0002006c00980cd01aa000c2ea8e110bfa19246bf804308a20dfc2ff8251046a1d4437f8ab7180e001c02f40438002006c708801f01a20a1424780d5134e22fc3d082510dfe028c55b8c06807b007c24780d101aa055422881a880470084068801f008205cc142848f007e006c06a815902aa0584312845104a200f40118e908043010401f80210036034400f8e951d1e00f412881bc8083008400d80411d1e010400d80210002386406a843d181e3a5401f801f11ae00f436d86f90172181c6c34041803603540208a8d1d25010606a8041151a006c7464041822a1be436d803f0002006c00f80d5007a01dc70b843d017230343038d84807f008400d804d01aa398401f8a8d1cbd00fe00d804d00423984068801f01aa123c0b981bd02b2038445482510c4a1144011c5d50bfd008600d804d0042396400d804d0042396c01180d1003e03540a386430e7e397c4eb8851119a094445380491909008601180210036034406a8003006e01a40e28c96806f0344079803c8043006c01080d101aa000c0e240238002006c01b80550046384201ec0d5000606240c381e101d500de00d8001009a380470980d105c238441de885118d20ac401d402d81a2007c12d8463021212a2011c0010036034419c8d50804301a464a401b8046008408e801a8047047400f848d00260134011802d006e012c01e8e67124a35c201ec01f091a075201bc04d17fe05542318bb8805b035421e402381aa10f4068801f02f6123408a8f1b089e141c0aa84e10e5e24ac25884210e061784026802d004620545288a5518021efc14281130186036a011c1151e36008a016c01f022a1cbc4958f1b005a0e94011402d803e12340268bfb17fa1a142368b8d03ba2e8a011c013009a35c400f848d089e13340118e6b003e123400980d1009a03541dd8597080a0bcc4a98e69050a0d3a011c013009a000c00f80d101aa071402b82e1190e011c03d8d05075e399425c8e688043047400f848d002603440268af515ee380c6a7807303ea04540bd80e30236115c22e8f1b080e10247a487d90e9614c422784d31c0a1dbc4eb827f119a0fbc12b825304fa1e9c38c40138046000c0108347000204f4068801f019a00b402a8013078200f401b825b0f8209642244037802600f409e800100420354001821c802701dc009402d8046000c0108347000204f40168bdd1aa200dc01ec01f000204f4011800300420d1c5ee8d5101fe034406680bd01aa0aac1e08e17094e0a144438083021900b6010801f005a15b422884f9073224ac3c580210006007c009802d0ada11442a480d506fe123422784cd000204f41fc886d01dd00b600f80130f423b3c03240238042007c06680d50079004e0018021068e000409e8013004600b40208bdc805b004c0108041000204f4011801300aa00fc068801f176a2f8449281e50951008e09e800100260154010801f00461234025856d10ce114427c8d550732126c6ab4023827a00040018021068e354409e80010026015401f800300420d1c068801f01fe221437c87f909523842009c00300420d1c000813d01a2007c06680bd0046004c0e1807d005a354407f803705560f040678e16806f007c07f80bd019a008400181c3068e04f406a80df015211fc01b890f0d32030428e8273054a2adc18f86fd02521b5c37a80670c0d00b600f80210046000c0098001027a034406a804b0ada114402784f906fe15241fc81d9073206342b5809d10ca00ec016804301ea30f2011c01f000204f40018021068e03340e185cd17ba008c08f8b88807f0084000813d003e033401f8be7047217341368040807f04f40018021068e000470c803f0046025201fc13d000200fc00f800300420d1c70c848d0096219c02a80d1019a039c3ff810b1c5d00fe09e80011ab9008e010804f003d008609e80010042007c246807301a201340118e0d10ea0b84705803f0ada1ea4025875917b6) (ReplayFast.packedGroup 6 0x3a140338c0d00a2009472f405188c6070201ec00100aa001c70b8d5108c6383c176806700462f7408a877d0f8638042b28011007a02c47084007800201d402d80551c1e354408a877d02923c54000806717ba181403481690f86219c2668e0108fe0f04003805080b701d43028067014a02a40128155022a038c247877d013e016c1488dc70f863752005c0a1001502a60128075014a35bc0338bbb038235f2052c0a51b060294012845f1add0296228846308c239742b28f27023e326203ac60500ea1144026828d129a21fc0da855f1e4e151c15d801d06050136000804d00a901d60008075014701547088001000a00840088c69093a380203ac55f05da019c14681b5005201d4215829502a6047c62b4075891e269c3d087a90dfe1ff403a80a30ea62ada051c1b5051a157c215829502a626e46214075891e303c21582730e12302202dc2dd001500a614c842a804f009c0338021015d009e051809f000202940138005001a00240148b8908c2135c5f0402980122ed2013c55f091601d40db800505a610ac0108273004e2edc5e08a450ab22f1a013c1b50abe122c1af846115961e8476787fd04ca184c31283190736016c1cc802909921304013885f121622542128217015502960338bdd17d6001421580210532107c5c78bcf08c2011409140a38002019c052809f004a2f6c5fb8be9085600842af8bfd148a09cc05188031805029603380251801027e04f8005004a008400480a918122e3c20f8bf708c2029460340a9815202be08f8b988153045439781790147286c5c6409f80420014004811f172101de3fa86c304a21d0c03b80ec80a7014c215409b836a06641c984370c5902260da89730daa066c2e5844105260a7c278826f0dde09d4044404b85aa012a01cc12f099a00c2001c03904d6175c3ca829b05c60264001405b85a60c6402d83cc812b01c42e382fd0285022629c880e80b706d42af89030631014e0da855f00ae083407682c10b02016c02985ce810f07240a6405b8b02016c2c140858042322a041c11f19210206367899a80fb008408f8c6680f31d4c3fa407783c204e2039c3a1073e2e42038c203040a00aa035c0450f7901a600080c480cf00240024065802235ea031cc91077a39ca02fce3d1c7238d4337813a80830a3c3208040805f00bc087405b8882173a02bc02f0abe06d42c083a9017624ea029c5450c8d00be2af802f0a4e0ea418c404f848a00c2026c4631aa1000e00180808097000c0f14033800600ca024c00306a5010e00180d28083000c3d5403f800603ea01ec003049900e6001876c806f000c09240358006049a018c003025500be0d881de805b33140728d10804b004400240238042047c639402180063d2a00fc02500c500760da80ae803702cc00480868027000c76d400780063c12002c0050007000c00e80130002013400f8e0b000e011c022803b0062319a001c0010026013400e801f1c1603545468e0d01a2000c02b401381aa001c00d815d003a004c05e800305f2104403c80210111006e00f801d0002389400f8001003a006c0118e29006e38ba010c00701aa000c22a85e7082a1c1a00fc001000e007400d80d1003e05cc02a803d0aae285c062401d81aa000c003806b017a007c066801d00421fbc19f802d05f2264c0178188805b007c0668007003a035421e80130192151401a802c805f0674139802e805b00840ce827301a20464003802101aa10f400f80cd003a004c064806b036216b429e80bd0fde0cfc04f802d0b0e1bac340402d800e008406a843d003e033400e801301921514026857b080a0674139801b01a200b40988047039e341c32c8d08805b007406a843d00360344026801f019a081a010c039000e004c06a843d005a007c00e80bd004201ac0ca81f30362034402680710416011c13881c90dd604141708d7b18061e6c73f403981aa001c21e8013005a007c066801d0192151401ac4170af500b600f80cd000e01ac01082c9003a035421e802d05f2016a017c25102c20342016c007004201ac164803503620654105821302520be41274021800e01ac010842d040a065406a8003031207840f98013009a00b40748070805b001c03580d50006062401082f91325008603581b101aa000c0c48321067e07bc1848021000e00d400e80d5087a007c066805b025200e40ad402181aa000c0c481ef000e004c00e843d009a007c06680c90a8a15ec04e841711e50076010801d03390086010806b035e09a4137803e803b001c035801b032a00b4156801d005e01346b9402d803a00bc3ef401d804200bc06a804d00060074016818903c200fc0ce81f30082010c0ee8c8b106639b2021c02f009a3422020c1f301d100fe06a8003031200842e9802f000e01ac0d7843d002609a4185812d130e16b430b8540805b007401085d3005e001c03581af0362035421e801301a20134001826f04d210b42f8819d0bba060431d85f5065e34242a082dd008e11fc3d48057089e2b8473c401d804200bc003806b035e06c4009804d003a09bc134818106f201c200ec01b0042174c035819f01aa000c0c481e10ae600bc21e804d0d1a023c27686db0e063c6c3ae89db17f6007c003806b033e006c06880ff003a0db40b1842f07320eb41ca847f089e2adc06c844b04fa142c0a5845d15a5)) (q (ReplayFast.packedGroup 6 0x18144b98013002a021c0f48bd317de2efc15e8c1a8027004c01884cd02c20b62006c00d036a03b400c885d0132015a00cc00d036a03b40048909040a01c418480210e7207cc0368019114a0aa200cc1e10ace09cc302883712e6021c49e80150026063a00acb87172e2e2c15e8b8480270e641d0809b000d003600c801300420024036814f011600542a9856303420664006803303e613340a3873f04220d640af4019802609cc0108009003a04fc194801b030606bc21680190462217402181e70aae007c50b8026803f007c08a81c1143624f200fc08f0dfe007c08f80dd091e329200fcde50d7e01740204019803a008419480130036060c216827300120aa400c802b005e007c2ab8021075600f469d80230f7a01246a58d4705ce00a2017c06d17a200f45d9402b8042007c0bf804c8053072c33e863b025a2aa41874023808a30fc546827f189d007e04e804518f22a3413f8ca68033002415484f300310076009802100da005400dc5530ac600660368021023e00360068114802b060c0ca8438801b1df40068a17000d004e00c82fd061200dc0a78013067e002400a80910035005600c82fd061200dc0a78013067e002400a81f3003712240b78004802b006417e8309006e053c004833f00260aa418581e1004201b400a8007000a0e5c1c9817d0c32185c1cc85fb028e063c39f814d1279005600a81470e7e05345c8817f170d00561d08087031e114449e85d30259004e004806d00320bf41848037029e04341a5833f03c20084118885d008611e4322800502de06640f982ff011a004c0ab80ad12fe00540134019804206840f8400980420022009c2ff011a055c003839f02e2051c0c783e70e7e11440a6893d0a9e0f82008c11b1dc6047c006c93d00e60d9a004c351069207c408785530ac60274022893d020d000e000800d10ba045401080031436323a001c009001a21740018011000e008423c801904020a34322811f188232346448c8708c6183a008c3810012003442e8011011e3b3c08f8021012e244c647401180260042006c00d0033047c042400d803a0034004801b0042072400c401b803600842f08abb003e0b8403380290046001a014c381005600a41de8bfa8057323c04b817680530114361878311ae122c738401f9cfe32447398b41167a018c0f4866511d60b5c16d81490fb23d2410c82111f62001403381f700ca300c7bb82530c56069c0818277057d006e2b18a8d0036008400f808300471ef413f804504e60ab4644401f9cd601ac643401b800e158c54681470e7e006c01080188037006c01081d08037023c3ae81470e7e1a34397801b0ba616f400f8815074a11fc2b886250c36187c195827300f609fc041401f980600844668b8c803b0084439400d801a002471a8e39003a36dc71981470ec6007c71b80210b7a31d40f484ed00be172467b401f800e10c40fa401d9c66008463a8147011e1cfc767821103e61cec71d81a3000e062c2458273102a065c0d98be8801b04540108a1b191a003462040199cc6321c466886b009639aa006c46304b600e2004c55f036a002400e800d00a625cc6e58db71b9e2a346e983391a79003600c801f00320074044855f001a10ac484802f138500360da816b03720664006809511e60acc3de8d0e8033007400c401f836a011c0cc807903e601dc11981a48013002400ec09910ba015c42e828d036a157c2158183052a099c00e802a8013002400cce3502d6003448488c718e9002606681b502d600340cd890904e607cc03b81b5033609cc484855f008a31040ba802f191a02244e140018012000403e4009803200040118597022a1df40028009001a04446aa8bb5187a12741f6805508d2007a00cc019009e014400681150efa038c000836707320b7477f803b1a7203e40144051801a045478d872f01c60004338816708960b7426683e708fe00ec1ef89ef00ce101400381f512c20162027c001009e03dc1cc809d008a011c01d806701f22e241d08006809f30f426b8d548033000422884610c6e013c0008018809f158c000800d04f635546a689d704fe094477f818703120f5c0cf81e10ba60e8c6ab85731aa5013601a80068073038c3ac823705aa1bec0af80390195012622f818e8083003c003403d88c203dc007839f000d00d60a48f15082e03e41cc811707ce24a44f7402983ea001a00fc2b31aa5006661e804512ae3552008c00900fe01bc00f4007800e004400c8003023e008463b4019800200440e6800704f631a401480191c0211840634011804a0274022801100423212008c02908c20274022801100ce041c07b8597004232745c780810ea609fa008c001004231a2003c0250022001c0338035004200f44a68167031e05540af83e709c60e6421384ad0a0a133412083df0826068405b85cf0c5a0fdc049804901220674139827f16ae2d6c269403d8042047c6424035806a02846814035814200d422f802103a500d605080be8053008408f8c4280230004051400780ce00041768007007a157c01480551c2e01342ed80b51c22079c020802b037e054c0008c69008a354426b83bd12ba380416a84cd0022013a014c55f051a21740da80291d2e30346ee8d8508c610ac139829502a6326c02281db12ba035c09784cd027e00d201ec007007a217474b8d8510ba) (q (ReplayFast.packedGroup 4 0x3dc65f827f026e333a008c8d3074202245ce8061175d003e139806d014202fc3f4818f122a0e840ba8b9c801b0004001800500da0284010800d03f6331c5ce8cc51992308c1d585bd03d20bd2006c021013624241cc81f3002e003a004c00500060004036819b03620024006819d007e0cb44f9400d833606d4050806d000e04cc010811f01ee308a004c001000600140cd81b500da003405080070266001c004817f01ee32ea006c001000600140cd81b500da06740f980a1001a11846638cc5055a3322006c00d173a2ea450680210e86029a006c1c11a3a20cc0108c2e801300b45d34005800600d4001800100da0084002842b0012001c006839f023603dc7718011170a23045df4011811e3b3c08f83b9189900360038115001a118409a86c2801b063c02e83a118290026002819d03e6066c0cf80090302001c215802100da00442b1826f0ba600341d080130236047c771896718890036071808f1e921d74006839f0aee262c0c7401180da001421580210021004e1d08101011d00365c8821118210016004800d002609bc03885390009004e006800900260a541338071085a0662009c013001a0944139802100da047c49e816118f207045c54013801a0024484807104de099c036802104e609440da81f3036e1454182856700a6) (ReplayFast.packedGroup 0 0x940008003000a0024006800700da002c00780a1000e09cc008811707ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31147 : (runProg 6 (evenMask 217) (s31147,get4 s31147 0) p31147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h41 h50 h51 h57 h67 h74 h77 h82 h85 h101 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u105 := (R u41 Z2083 41)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s31147 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3855,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1168,Z5825,Z1168,Z1168⟩,⟨Z1968,Z6846,Z1968,Z1968⟩,⟨Z2997,Z7588,Z2997,Z2997⟩⟩,⟨⟨Z315,Z4968,Z315,Z315⟩,⟨Z1374,(R Z6082 u118 118),Z1374,Z1374⟩,⟨(R u41 Z2191 41),Z6990,(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨(R Z3208 u118 118),(R Z7782 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z569,Z5371,Z569,Z569⟩,⟨(R u96 Z1549 96),Z6428,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),Z7126,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3427⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z5585,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1765,Z6712,Z1765,Z1765⟩,⟨(R Z2677 u115 115),(R (R Z7261 u74 74) u119 119),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3878,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z5857,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),(R Z6880 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3050 u115 115),(R (R Z7623 u118 118) u119 119),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z356,Z5054,Z356,Z356⟩,⟨Z1405,Z6130,Z1405,Z1405⟩,⟨(R Z2236 u105 105),(R Z7023 u119 119),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3264,(R Z7835 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u77 Z657 77),Z5429,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1600 96),Z6528,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2436 112),Z7160,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3465⟩,⟨⟨Z995,Z5681,Z995,Z995⟩,⟨Z1822,Z6737,Z1822,Z1822⟩,⟨Z2754,(R Z7291 u74 74),Z2754,Z2754⟩,Z3699⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4778,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1287,(R Z5934 u118 118),Z1287,Z1287⟩,⟨(R u112 Z2073 112),(R Z6907 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3087,(R Z7700 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z472,Z5177,Z472,Z472⟩,⟨(R u96 Z1440 96),(R Z6194 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),(R Z7043 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3324⟩,⟨⟨Z741,Z5498,Z741,Z741⟩,⟨(R u96 Z1644 96),Z6567,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2479 112),(R Z7182 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3522⟩,⟨⟨(R u82 Z1029 82),Z5726,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1856,(R (R Z6760 u74 74) u119 119),Z1856,Z1856⟩,⟨Z2844,Z7350,Z2844,Z2844⟩,Z3763⟩⟩,⟨⟨⟨Z290,Z4884,Z290,Z290⟩,⟨(R Z1333 u18 18),(R Z6016 u119 119),(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u41 Z2145 41),Z6930,(R u41 Z2145 41),(R u41 Z2145 41)⟩,⟨Z3152,Z7740,Z3152,Z3152⟩⟩,⟨⟨Z541,Z5277,Z541,Z541⟩,⟨(R u21 Z1484 21),Z6272,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2349 48),Z7066,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3378⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5558,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,(R Z6660 u119 119),Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R Z7239 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3578⟩,⟨⟨Z1095,Z5751,Z1095,Z1095⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),(R Z6813 u118 118),(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,⟨Z2946,(R Z7383 u118 118),Z2946,Z2946⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3860,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5831,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1994,(R Z6852 u119 119),Z1994,Z1994⟩,⟨Z3006,Z7594,Z3006,Z3006⟩⟩,⟨⟨(R Z323 u3 3),Z4998,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1380,Z6090,Z1380,Z1380⟩,⟨(R u41 Z2202 41),(R Z6996 u118 118),(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3223,(R (R Z7787 u118 118) u119 119),Z3223,Z3223⟩⟩,⟨⟨Z591,Z5389,Z591,Z591⟩,⟨(R u96 Z1559 96),Z6440,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),(R Z7133 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3434⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z5605,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6718,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2681,(R (R Z7278 u74 74) u118 118),Z2681,Z2681⟩,Z3649⟩⟩,⟨⟨⟨Z180,Z4744,Z180,Z180⟩,⟨(R u96 Z1242 96),Z5861,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z6890,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3060,(R Z7628 u119 119),Z3060,Z3060⟩⟩,⟨⟨Z377,Z5065,Z377,Z377⟩,⟨Z1409,Z6148,Z1409,Z1409⟩,⟨Z2240,(R (R Z7027 u118 118) u119 119),Z2240,Z2240⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7842,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5460,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1604 96),Z6536,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2457 48),(R Z7164 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3501⟩,⟨⟨(R Z1010 u18 18),Z5693,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1832,(R Z6743 u118 118),Z1832,Z1832⟩,⟨(R Z2759 u50 50),Z7323,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3706⟩⟩,⟨⟨⟨Z247,Z4805,Z247,Z247⟩,⟨(R Z1302 u81 81),Z5958,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),(R (R Z6913 u74 74) u119 119),(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,⟨Z3103,Z7704,Z3103,Z3103⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5192,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),(R Z6212 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),(R (R Z7049 u74 74) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3328⟩,⟨⟨(R Z747 u13 13),Z5508,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1648 96),(R Z6582 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2483 112),(R Z7186 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3528⟩,⟨⟨(R u21 Z1044 21),Z5731,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1860,Z6766,Z1860,Z1860⟩,⟨Z2865,Z7356,Z2865,Z2865⟩,Z3769⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4915,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1340,Z6030,Z1340,Z1340⟩,⟨Z2155,Z6962,Z2155,Z2155⟩,⟨Z3156,Z7757,Z3156,Z3156⟩⟩,⟨⟨Z548,Z5298,Z548,Z548⟩,⟨(R u77 Z1504 77),(R Z6280 u119 119),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u48 Z2361 48),Z7098,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3392⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5569,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6674 u118 118) u119 119),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2645,(R Z7245 u74 74),Z2645,Z2645⟩,Z3615⟩,⟨⟨(R u21 Z1105 21),Z5774,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1936,Z6829,Z1936,Z1936⟩,⟨Z2965,(R (R Z7388 u118 118) u119 119),Z2965,Z2965⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3866,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u32 Z1203 32),Z5836,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u101 Z2004 101),(R Z6869 u118 118),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7600 u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z346,Z5030,Z346,Z346⟩,⟨Z1394,Z6098,Z1394,Z1394⟩,⟨Z2208,Z7000,Z2208,Z2208⟩,⟨Z3234,(R Z7791 u119 119),Z3234,Z3234⟩⟩,⟨⟨Z616,Z5410,Z616,Z616⟩,⟨(R u32 Z1575 32),Z6496,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2411 48),Z7139,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3451⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5648,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6725,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u49 Z2692 49),(R Z7282 u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3658⟩⟩,⟨⟨⟨Z184,Z4751,Z184,Z184⟩,⟨Z1254,Z5866,Z1254,Z1254⟩,⟨(R u48 Z2050 48),(R Z6896 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3074,Z7688,Z3074,Z3074⟩⟩,⟨⟨Z383,Z5106,Z383,Z383⟩,⟨(R u32 Z1414 32),(R Z6156 u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2253 48),(R Z7031 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7847 u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z688,Z5473,Z688,Z688⟩,⟨(R u96 Z1608 96),(R Z6554 u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2471 48),(R Z7168 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3509⟩,⟨⟨(R u82 Z1017 82),Z5704,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1844,Z6747,Z1844,Z1844⟩,⟨Z2797,Z7329,Z2797,Z2797⟩,Z3735⟩⟩,⟨⟨⟨Z262,Z4841,Z262,Z262⟩,⟨Z1307,Z5989,Z1307,Z1307⟩,⟨Z2136,Z6919,Z2136,Z2136⟩,⟨Z3109,(R (R Z7723 u118 118) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z519,Z5241,Z519,Z519⟩,⟨(R u96 Z1457 96),(R Z6224 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u41 Z2307 41),Z7055,(R u41 Z2307 41),(R u41 Z2307 41)⟩,Z3337⟩,⟨⟨(R u77 Z762 77),Z5529,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1652 96),Z6592,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7218 u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3555⟩,⟨⟨(R u21 Z1057 21),Z5743,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1868,Z6773,Z1868,Z1868⟩,⟨(R Z2892 u118 118),Z7360,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3793⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4926,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1356 u74 74),Z6040,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2179,Z6969,Z2179,Z2179⟩,⟨Z3166,(R Z7761 u118 118),Z3166,Z3166⟩⟩,⟨⟨Z557,Z5312,Z557,Z557⟩,⟨(R u32 Z1531 32),Z6292,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),Z7104,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3397⟩,⟨⟨(R u82 Z922 82),Z5576,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1753,(R Z6688 u118 118),Z1753,Z1753⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7251 u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3619⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5785,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1948 u37 37),(R Z6835 u119 119),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7392 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨Z160,Z3873,Z160,Z160⟩,⟨(R u32 Z1219 32),Z5848,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u101 Z2018 101),(R (R Z6874 u118 118) u119 119),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3041,Z7604,Z3041,Z3041⟩⟩,⟨⟨(R Z351 u67 67),Z5042,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1400,Z6106,Z1400,Z1400⟩,⟨Z2225,Z7006,Z2225,Z2225⟩,⟨(R Z3259 u119 119),Z7795,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u77 Z648 77),Z5416,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1579 32),(R Z6516 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2432 112),Z7143,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3456⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5661,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1818,Z6729,Z1818,Z1818⟩,⟨Z2742,(R (R Z7287 u74 74) u119 119),Z2742,Z2742⟩,Z3677⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4767,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5870,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z6900,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3080,Z7694,Z3080,Z3080⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z5137,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u32 Z1426 32),Z6164,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),Z7035,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3320⟩,⟨⟨(R u77 Z705 77),Z5492,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1631 32),Z6563,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2475 112),(R Z7175 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3515⟩,⟨⟨Z1024,Z5715,Z1024,Z1024⟩,⟨Z1848,(R Z6754 u74 74),Z1848,Z1848⟩,⟨(R Z2810 u51 51),Z7344,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3759⟩⟩,⟨⟨⟨Z284,Z4861,Z284,Z284⟩,⟨Z1314,Z5996,Z1314,Z1314⟩,⟨(R u41 Z2141 41),Z6926,(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨(R Z3130 u57 57),(R Z7736 u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5254,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u21 Z1475 21),Z6244,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u101 Z2335 101),Z7062,(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3352⟩,⟨⟨(R u77 Z766 77),Z5538,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1656 96),Z6598,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7224 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3561⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5747,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u101 Z1900 101),Z6778,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨(R u113 Z2930 113),(R Z7366 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3810⟩⟩,⟨⟨⟨Z304,Z4945,Z304,Z304⟩,⟨Z1370,Z6062,Z1370,Z1370⟩,⟨(R (R Z2186 u74 74) u105 105),Z6986,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3182,(R Z7765 u119 119),Z3182,Z3182⟩⟩,⟨⟨(R Z563 u67 67),Z5363,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1535 32),Z6412,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),Z7119,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3418⟩,⟨⟨(R u82 Z926 82),Z5581,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R Z1760 u97 97),(R Z6699 u119 119),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2670,(R Z7255 u74 74),Z2670,Z2670⟩,Z3635⟩,⟨⟨(R u21 Z1160 21),Z5810,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1955 101),Z6842,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2993,Z7578,Z2993,Z2993⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3856,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,Z5826,Z1180,Z1180⟩,⟨(R Z1976 u118 118),Z6847,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2998,Z7591,Z2998,Z2998⟩⟩,⟨⟨Z316,Z4979,Z316,Z316⟩,⟨Z1375,(R Z6084 u118 118),Z1375,Z1375⟩,⟨(R u41 Z2193 41),Z6991,(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨(R Z3210 u118 118),Z7784,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z579,Z5372,Z579,Z579⟩,⟨(R u96 Z1556 96),(R Z6432 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2390 112),Z7128,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3428⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5586,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1770,Z6713,Z1770,Z1770⟩,⟨(R Z2678 u115 115),(R Z7262 u74 74),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3881,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z5858,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),(R Z6884 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3051 u115 115),(R Z7624 u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z357,Z5055,Z357,Z357⟩,⟨Z1406,Z6132,Z1406,Z1406⟩,⟨(R Z2237 u105 105),Z7024,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7836 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 Z663 77),Z5433,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1601 96),Z6530,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2437 112),Z7161,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3467⟩,⟨⟨Z997,Z5684,Z997,Z997⟩,⟨Z1825,Z6738,Z1825,Z1825⟩,⟨(R Z2755 u50 50),(R Z7292 u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4779,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1292,(R Z5938 u119 119),Z1292,Z1292⟩,⟨(R u112 Z2074 112),(R Z6908 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3092,(R Z7701 u119 119),Z3092,Z3092⟩⟩,⟨⟨Z475,Z5182,Z475,Z475⟩,⟨(R u96 Z1444 96),(R Z6196 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),(R Z7044 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3325⟩,⟨⟨Z742,Z5504,Z742,Z742⟩,⟨(R u96 Z1645 96),Z6568,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2480 112),(R (R Z7183 u74 74) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3524⟩,⟨⟨(R u82 Z1030 82),Z5727,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1857,(R Z6761 u74 74),Z1857,Z1857⟩,⟨Z2852,Z7351,Z2852,Z2852⟩,Z3764⟩⟩,⟨⟨⟨Z291,Z4889,Z291,Z291⟩,⟨(R u82 Z1335 82),Z6020,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R u41 Z2146 41),Z6931,(R u41 Z2146 41),(R u41 Z2146 41)⟩,⟨Z3153,(R Z7754 u118 118),Z3153,Z3153⟩⟩,⟨⟨Z542,Z5284,Z542,Z542⟩,⟨(R u77 Z1498 77),(R Z6274 u118 118),(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2350 48),Z7067,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3384⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5563,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6664,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 (R u82 Z2557 82) 113),(R Z7242 u74 74),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3585⟩,⟨⟨(R u21 Z1098 21),Z5752,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),Z6815,(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,⟨Z2958,(R Z7384 u119 119),Z2958,Z2958⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5832,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1995,Z6853,Z1995,Z1995⟩,⟨Z3009,Z7595,Z3009,Z3009⟩⟩,⟨⟨(R Z326 u3 3),Z5001,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1385,Z6092,Z1385,Z1385⟩,⟨(R u41 Z2203 41),(R Z6997 u119 119),(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3224,(R Z7788 u118 118),Z3224,Z3224⟩⟩,⟨⟨Z600,Z5397,Z600,Z600⟩,⟨(R u96 Z1560 96),Z6444,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2405 48),Z7134,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3436⟩,⟨⟨Z936,Z5606,Z936,Z936⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6720,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2682 49),(R (R Z7279 u74 74) u119 119),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3651⟩⟩,⟨⟨⟨Z181,Z4745,Z181,Z181⟩,⟨(R u96 Z1244 96),Z5862,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z6891,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3061,Z7630,Z3061,Z3061⟩⟩,⟨⟨Z378,Z5067,Z378,Z378⟩,⟨Z1410,(R Z6150 u118 118),Z1410,Z1410⟩,⟨(R Z2241 u105 105),(R Z7028 u118 118),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7843 u118 118) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z5462,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u96 Z1605 96),Z6548,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2462 48),(R Z7165 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3503⟩,⟨⟨Z1014,Z5694,Z1014,Z1014⟩,⟨Z1834,(R Z6744 u119 119),Z1834,Z1834⟩,⟨Z2789,Z7326,Z2789,Z2789⟩,Z3708⟩⟩,⟨⟨⟨Z249,Z4812,Z249,Z249⟩,⟨(R Z1304 u81 81),Z5960,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R Z6914 u74 74),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,⟨Z3104,(R Z7718 u118 118),Z3104,Z3104⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5211,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),(R Z7050 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3331⟩,⟨⟨(R Z748 u13 13),Z5514,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1649 96),(R Z6584 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2484 112),(R Z7187 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3531⟩,⟨⟨(R u21 Z1046 21),Z5737,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1865,Z6768,Z1865,Z1865⟩,⟨Z2866,(R Z7357 u118 118),Z2866,Z2866⟩,Z3771⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4916,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u82 Z1342 82),(R Z6034 u74 74),(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2156,Z6965,Z2156,Z2156⟩,⟨Z3157,Z7758,Z3157,Z3157⟩⟩,⟨⟨Z550,Z5299,Z550,Z550⟩,⟨(R u77 Z1508 77),Z6284,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2362 48),Z7101,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3393⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5570,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,(R (R Z6676 u118 118) u119 119),Z1749,Z1749⟩,⟨Z2646,(R Z7246 u74 74),Z2646,Z2646⟩,Z3616⟩,⟨⟨(R Z1121 u18 18),Z5775,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1941,Z6830,Z1941,Z1941⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7389 u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u32 Z1215 32),Z5837,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u101 Z2007 101),(R Z6870 u119 119),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7601 u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5035,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1395,Z6100,Z1395,Z1395⟩,⟨Z2209,Z7003,Z2209,Z2209⟩,⟨Z3235,(R Z7792 u119 119),Z3235,Z3235⟩⟩,⟨⟨(R Z617 u74 74),Z5411,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1576 32),Z6498,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2428 112),(R Z7140 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3452⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5649,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6726 u118 118),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3660⟩⟩,⟨⟨⟨Z185,Z4754,Z185,Z185⟩,⟨Z1255,Z5867,Z1255,Z1255⟩,⟨(R u112 Z2058 112),(R Z6897 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3075,Z7691,Z3075,Z3075⟩⟩,⟨⟨Z403,Z5107,Z403,Z403⟩,⟨(R u32 Z1419 32),Z6158,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),(R Z7032 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3317,(R Z7849 u119 119),Z3317,Z3317⟩⟩,⟨⟨(R Z694 u13 13),Z5475,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1624,(R Z6556 u119 119),Z1624,Z1624⟩,⟨(R u112 Z2472 112),(R Z7169 u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3510⟩,⟨⟨(R u82 Z1018 82),Z5706,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1845,(R Z6748 u74 74),Z1845,Z1845⟩,⟨Z2807,Z7330,Z2807,Z2807⟩,Z3741⟩⟩,⟨⟨⟨Z263,Z4843,Z263,Z263⟩,⟨Z1310,Z5990,Z1310,Z1310⟩,⟨(R u41 Z2138 41),Z6921,(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨Z3115,(R Z7728 u119 119),Z3115,Z3115⟩⟩,⟨⟨Z522,Z5247,Z522,Z522⟩,⟨(R u96 Z1458 96),(R Z6228 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2319 u13 13) u37 37),Z7057,(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,Z3339⟩,⟨⟨(R u77 Z763 77),Z5530,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1653 96),Z6594,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2507 113),(R Z7221 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3557⟩,⟨⟨(R u21 Z1058 21),Z5744,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z1869,(R Z6774 u118 118),Z1869,Z1869⟩,⟨(R u113 Z2921 113),Z7361,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3794⟩⟩,⟨⟨⟨Z299,Z4931,Z299,Z299⟩,⟨Z1360,Z6050,Z1360,Z1360⟩,⟨(R Z2183 u105 105),Z6970,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3167,(R Z7762 u118 118),Z3167,Z3167⟩⟩,⟨⟨(R Z559 u67 67),Z5317,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1532 32),Z6408,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),Z7105,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3399⟩,⟨⟨(R u82 Z923 82),Z5577,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1754,(R Z6692 u119 119),Z1754,Z1754⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7252 u74 74) u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3620⟩,⟨⟨Z1148,Z5787,Z1148,Z1148⟩,⟨Z1950,Z6836,Z1950,Z1950⟩,⟨Z2982,(R Z7393 u119 119),Z2982,Z2982⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨Z161,Z3874,Z161,Z161⟩,⟨(R u32 Z1221 32),Z5849,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2021,(R Z6875 u118 118),Z2021,Z2021⟩,⟨(R Z3046 u115 115),(R Z7619 u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5043,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1401,Z6118,Z1401,Z1401⟩,⟨Z2232,Z7007,Z2232,Z2232⟩,⟨Z3260,Z7796,Z3260,Z3260⟩⟩,⟨⟨(R u77 Z650 77),Z5417,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1580 32),(R Z6520 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2433 112),Z7144,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3458⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5662,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1819,Z6730,Z1819,Z1819⟩,⟨Z2748,(R (R Z7288 u74 74) u119 119),Z2748,Z2748⟩,Z3680⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4769,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1281,Z5871,Z1281,Z1281⟩,⟨(R u112 Z2067 112),(R Z6901 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3081,Z7695,Z3081,Z3081⟩⟩,⟨⟨(R u65 Z446 65),Z5147,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1431 32),Z6168,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2273 112),(R Z7037 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3321⟩,⟨⟨(R u77 Z706 77),Z5493,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1633 32),Z6564,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2476 112),(R Z7177 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3517⟩,⟨⟨Z1025,Z5721,Z1025,Z1025⟩,⟨Z1850,(R Z6755 u74 74),Z1850,Z1850⟩,⟨(R Z2813 u51 51),Z7347,(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3760⟩⟩,⟨⟨⟨Z287,Z4868,Z287,Z287⟩,⟨Z1317,Z6008,Z1317,Z1317⟩,⟨(R u41 Z2142 41),(R Z6927 u118 118),(R u41 Z2142 41),(R u41 Z2142 41)⟩,⟨(R Z3131 u57 57),(R Z7737 u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5257,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u21 Z1477 21),Z6250,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u101 (R u77 Z2336 77) 101),(R Z7063 u118 118),(R u101 (R u77 Z2336 77) 101),(R u101 (R u77 Z2336 77) 101)⟩,Z3357⟩,⟨⟨Z775,Z5540,Z775,Z775⟩,⟨(R u96 Z1657 96),Z6599,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2550 113),(R Z7225 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3563⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5748,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u101 Z1905 101),Z6808,(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨(R u113 Z2934 113),Z7367,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3813⟩⟩,⟨⟨⟨Z308,Z4952,Z308,Z308⟩,⟨Z1371,Z6066,Z1371,Z1371⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z6987 u118 118),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3184,Z7766,Z3184,Z3184⟩⟩,⟨⟨(R Z564 u67 67),Z5368,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1546 96),Z6413,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),Z7122,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3420⟩,⟨⟨(R u82 Z927 82),Z5582,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1761 u97 97),(R Z6700 u119 119),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2674,(R Z7256 u74 74),Z2674,Z2674⟩,Z3637⟩,⟨⟨(R u21 Z1161 21),Z5813,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1957 101),(R Z6843 u118 118),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2994,Z7579,Z2994,Z2994⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3858,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1191,Z5827,Z1191,Z1191⟩,⟨Z1977,Z6850,Z1977,Z1977⟩,⟨Z2999,(R Z7592 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z320,Z4985,Z320,Z320⟩,⟨Z1376,(R Z6086 u119 119),Z1376,Z1376⟩,⟨(R u41 Z2200 41),Z6992,(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3211,Z7785,Z3211,Z3211⟩⟩,⟨⟨Z588,Z5375,Z588,Z588⟩,⟨(R u96 Z1557 96),(R Z6434 u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),Z7131,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3430⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z5592,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6714 u74 74),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R Z2679 u115 115),(R Z7263 u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3645⟩⟩,⟨⟨⟨Z178,Z3885,Z178,Z178⟩,⟨(R u96 Z1238 96),Z5859,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6885,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,(R Z7625 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z359,Z5056,Z359,Z359⟩,⟨Z1407,Z6134,Z1407,Z1407⟩,⟨(R Z2238 u105 105),Z7025,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7837 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z5452,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1602 96),Z6532,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2453,Z7162,Z2453,Z2453⟩,Z3498⟩,⟨⟨Z999,Z5686,Z999,Z999⟩,⟨Z1828,Z6739,Z1828,Z1828⟩,⟨(R Z2756 u50 50),Z7321,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3703⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4792,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1293,Z5946,Z1293,Z1293⟩,⟨(R u112 Z2076 112),(R Z6911 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3100,Z7702,Z3100,Z3100⟩⟩,⟨⟨Z478,Z5189,Z478,Z478⟩,⟨(R u96 Z1445 96),(R Z6198 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),(R Z7047 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3326⟩,⟨⟨(R Z745 u13 13),Z5505,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1646 96),Z6578,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2481 112),(R (R Z7184 u74 74) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3525⟩,⟨⟨(R u82 Z1031 82),Z5728,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1858,(R Z6762 u74 74),Z1858,Z1858⟩,⟨Z2853,Z7352,Z2853,Z2853⟩,Z3765⟩⟩,⟨⟨⟨Z292,Z4900,Z292,Z292⟩,⟨Z1337,Z6026,Z1337,Z1337⟩,⟨Z2153,Z6960,Z2153,Z2153⟩,⟨Z3154,(R Z7755 u119 119),Z3154,Z3154⟩⟩,⟨⟨Z544,Z5286,Z544,Z544⟩,⟨Z1499,(R Z6276 u118 118),Z1499,Z1499⟩,⟨(R u48 Z2351 48),Z7096,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3385⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5564,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6668,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (R Z7243 u74 74) u118 118),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3613⟩,⟨⟨(R u21 Z1099 21),Z5760,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),Z6816,(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,⟨Z2959,Z7386,Z2959,Z2959⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3862,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1199 u119 119),Z5833,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1996,Z6854,Z1996,Z1996⟩,⟨Z3018,Z7596,Z3018,Z3018⟩⟩,⟨⟨Z334,Z5014,Z334,Z334⟩,⟨Z1388,Z6094,Z1388,Z1388⟩,⟨(R u41 Z2204 41),Z6998,(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨Z3225,(R Z7789 u118 118),Z3225,Z3225⟩⟩,⟨⟨(R Z612 u74 74),Z5401,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1561 96),Z6448,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2408 48),Z7135,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3437⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5624,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1796,Z6721,Z1796,Z1796⟩,⟨(R u49 Z2686 49),(R Z7280 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3652⟩⟩,⟨⟨⟨Z182,Z4746,Z182,Z182⟩,⟨(R u96 Z1245 96),Z5864,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z6892,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3066,Z7631,Z3066,Z3066⟩⟩,⟨⟨Z379,Z5068,Z379,Z379⟩,⟨Z1411,(R Z6152 u118 118),Z1411,Z1411⟩,⟨(R u48 Z2247 48),(R Z7029 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7844 u118 118) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z5463,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u96 Z1606 96),(R Z6550 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2463 48),(R Z7166 u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3505⟩,⟨⟨(R Z1015 u18 18),Z5696,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1838,Z6745,Z1838,Z1838⟩,⟨Z2795,(R Z7327 u118 118),Z2795,Z2795⟩,Z3710⟩⟩,⟨⟨⟨Z256,Z4817,Z256,Z256⟩,⟨(R Z1305 u81 81),(R Z5964 u74 74),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R Z6915 u74 74),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,⟨Z3105,(R Z7719 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z512,Z5217,Z512,Z512⟩,⟨(R u96 Z1452 96),(R (R Z6218 u74 74) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,(R Z7051 u74 74),Z2295,Z2295⟩,Z3333⟩,⟨⟨Z749,Z5519,Z749,Z749⟩,⟨(R u96 Z1650 96),(R Z6588 u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2485 112),(R Z7216 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3533⟩,⟨⟨(R u21 Z1050 21),Z5739,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1866,Z6769,Z1866,Z1866⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7358 u119 119),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3773⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4920,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u82 Z1348 82),(R Z6036 u74 74),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2162,(R Z6966 u118 118),Z2162,Z2162⟩,⟨Z3158,(R (R Z7759 u118 118) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z551,Z5309,Z551,Z551⟩,⟨(R u77 Z1511 77),Z6288,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2363 48),(R Z7102 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3394⟩,⟨⟨(R u82 Z920 82),Z5571,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1750,(R Z6680 u118 118),Z1750,Z1750⟩,⟨Z2647,(R Z7247 u74 74),Z2647,Z2647⟩,Z3617⟩,⟨⟨(R u82 Z1133 82),Z5778,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1943,Z6833,Z1943,Z1943⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7390 u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨Z158,Z3869,Z158,Z158⟩,⟨(R u32 Z1216 32),Z5842,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u101 Z2014 101),Z6872,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7602,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5036,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1397,(R Z6102 u74 74),Z1397,Z1397⟩,⟨Z2223,(R Z7004 u118 118),Z2223,Z2223⟩,⟨Z3250,(R Z7793 u119 119),Z3250,Z3250⟩⟩,⟨⟨(R u77 Z645 77),Z5413,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1577 32),Z6512,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2429 112),(R Z7141 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3454⟩,⟨⟨Z967,Z5650,Z967,Z967⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6727 u119 119),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z7284 u74 74) u118 118),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3672⟩⟩,⟨⟨⟨Z186,Z4760,Z186,Z186⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5868,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z6898,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3077,(R Z7692 u118 118),Z3077,Z3077⟩⟩,⟨⟨Z404,Z5113,Z404,Z404⟩,⟨(R u32 Z1420 32),Z6160,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),(R Z7033 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3318,(R Z7851 u119 119),Z3318,Z3318⟩⟩,⟨⟨(R Z695 u13 13),Z5479,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1628 32),Z6560,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2473 112),Z7170,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3512⟩,⟨⟨(R u82 Z1019 82),Z5707,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1846,(R Z6751 u74 74),Z1846,Z1846⟩,⟨(R Z2808 u51 51),Z7331,(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3756⟩⟩,⟨⟨⟨Z267,Z4848,Z267,Z267⟩,⟨Z1311,Z5991,Z1311,Z1311⟩,⟨(R u41 Z2139 41),Z6922,(R u41 Z2139 41),(R u41 Z2139 41)⟩,⟨Z3121,(R Z7729 u119 119),Z3121,Z3121⟩⟩,⟨⟨Z531,Z5250,Z531,Z531⟩,⟨Z1466,(R Z6232 u74 74),Z1466,Z1466⟩,⟨(R u101 Z2329 101),Z7058,(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3341⟩,⟨⟨(R u77 Z764 77),Z5534,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1654 96),Z6596,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2508 113),(R (R Z7222 u74 74) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3559⟩,⟨⟨(R u21 Z1062 21),Z5745,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z1870,(R Z6775 u119 119),Z1870,Z1870⟩,⟨(R u113 Z2924 113),Z7364,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3799⟩⟩,⟨⟨⟨Z300,Z4932,Z300,Z300⟩,⟨Z1362,Z6058,Z1362,Z1362⟩,⟨(R (R Z2184 u74 74) u105 105),Z6982,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3180,(R Z7763 u119 119),Z3180,Z3180⟩⟩,⟨⟨(R Z560 u67 67),Z5342,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1533 32),Z6409,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),Z7106,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3412⟩,⟨⟨(R u82 Z924 82),Z5579,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1756,(R Z6696 u119 119),Z1756,Z1756⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7253 u74 74) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3632⟩,⟨⟨(R u21 Z1149 21),Z5788,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1951 101),Z6838,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2985,(R Z7394 u119 119),Z2985,Z2985⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3875,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),Z5850,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2028 u119 119),(R Z6877 u118 118),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z3047 u115 115),Z7621,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z353,Z5046,Z353,Z353⟩,⟨Z1402,Z6120,Z1402,Z1402⟩,⟨Z2233,Z7008,Z2233,Z2233⟩,⟨(R Z3261 u119 119),(R (R Z7833 u118 118) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u77 Z651 77),Z5422,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1581 32),Z6522,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2434 112),(R Z7158 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3460⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5671,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1820,(R Z6731 u74 74),Z1820,Z1820⟩,⟨Z2749,(R (R Z7289 u74 74) u119 119),Z2749,Z2749⟩,Z3688⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4772,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1283,Z5872,Z1283,Z1283⟩,⟨(R u112 Z2070 112),(R Z6904 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3082,Z7696,Z3082,Z3082⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z5150,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u32 Z1432 32),(R Z6184 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),(R Z7040 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3322⟩,⟨⟨(R Z723 u74 74),Z5495,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1642 32),Z6565,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2477 112),(R Z7178 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3519⟩,⟨⟨(R u82 Z1027 82),Z5723,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1853,(R Z6758 u74 74),Z1853,Z1853⟩,⟨Z2841,(R Z7348 u118 118),Z2841,Z2841⟩,Z3761⟩⟩,⟨⟨⟨Z288,Z4875,Z288,Z288⟩,⟨Z1323,(R Z6012 u118 118),Z1323,Z1323⟩,⟨(R u41 Z2143 41),(R Z6928 u119 119),(R u41 Z2143 41),(R u41 Z2143 41)⟩,⟨Z3146,Z7738,Z3146,Z3146⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5262,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1479,Z6254,Z1479,Z1479⟩,⟨(R u101 (R u77 Z2341 77) 101),(R Z7064 u119 119),(R u101 (R u77 Z2341 77) 101),(R u101 (R u77 Z2341 77) 101)⟩,Z3359⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5541,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z6600,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2551 113),(R Z7226 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3564⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5749,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u101 Z1911 101),Z6809,(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨(R u113 Z2937 113),Z7368,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3816⟩⟩,⟨⟨⟨Z309,Z4955,Z309,Z309⟩,⟨Z1372,Z6078,Z1372,Z1372⟩,⟨(R Z2188 u74 74),(R Z6988 u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3191,Z7767,Z3191,Z3191⟩⟩,⟨⟨Z565,Z5369,Z565,Z565⟩,⟨(R u96 Z1547 96),Z6415,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),(R Z7123 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3422⟩,⟨⟨(R u82 Z928 82),Z5583,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R Z1762 u97 97),Z6704,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2675 u115 115),(R Z7259 u74 74),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3639⟩,⟨⟨(R u21 Z1164 21),Z5815,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1959 101),(R Z6844 u119 119),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2995,Z7582,Z2995,Z2995⟩,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5830,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1983,(R Z6851 u118 118),Z1983,Z1983⟩,⟨Z3005,(R Z7593 u119 119),Z3005,Z3005⟩⟩,⟨⟨(R Z321 u3 3),Z4996,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1377,(R Z6088 u119 119),Z1377,Z1377⟩,⟨(R u41 Z2201 41),Z6995,(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3222,Z7786,Z3222,Z3222⟩⟩,⟨⟨Z590,Z5381,Z590,Z590⟩,⟨(R u96 Z1558 96),(R Z6436 u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),(R Z7132 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3433⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z5597,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6715,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2680,(R Z7264 u74 74),Z2680,Z2680⟩,Z3647⟩⟩,⟨⟨⟨Z179,Z3886,Z179,Z179⟩,⟨(R u96 Z1241 96),Z5860,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z6888,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3054,(R Z7627 u119 119),Z3054,Z3054⟩⟩,⟨⟨Z366,Z5058,Z366,Z366⟩,⟨Z1408,Z6146,Z1408,Z1408⟩,⟨(R Z2239 u105 105),Z7026,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7839 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z5453,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u96 Z1603 96),Z6534,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2456 48),(R (R Z7163 u118 118) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3500⟩,⟨⟨Z1009,Z5692,Z1009,Z1009⟩,⟨Z1830,Z6742,Z1830,Z1830⟩,⟨(R Z2757 u50 50),Z7322,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3704⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4799,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R Z1301 u81 81),Z5956,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u41 Z2084 41),(R (R Z6912 u74 74) u118 118),(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z3101,Z7703,Z3101,Z3101⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5191,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),(R Z6200 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),(R (R Z7048 u74 74) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3327⟩,⟨⟨(R Z746 u13 13),Z5507,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1647 96),Z6580,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2482 112),(R Z7185 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3527⟩,⟨⟨Z1040,Z5730,Z1040,Z1040⟩,⟨Z1859,(R Z6763 u74 74),Z1859,Z1859⟩,⟨Z2864,Z7353,Z2864,Z2864⟩,Z3767⟩⟩,⟨⟨⟨Z293,Z4903,Z293,Z293⟩,⟨(R u82 Z1338 82),Z6028,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2154,Z6961,Z2154,Z2154⟩,⟨Z3155,Z7756,Z3155,Z3155⟩⟩,⟨⟨Z545,Z5293,Z545,Z545⟩,⟨(R u77 Z1502 77),(R Z6278 u119 119),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2360 48),Z7097,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3390⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5565,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6672,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2628,(R (R Z7244 u74 74) u119 119),Z2628,Z2628⟩,Z3614⟩,⟨⟨(R u21 Z1103 21),Z5772,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1924,Z6817,Z1924,Z1924⟩,⟨Z2962,Z7387,Z2962,Z2962⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5834,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R Z2001 u37 37),Z6855,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7599,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z336,Z5028,Z336,Z336⟩,⟨Z1390,Z6096,Z1390,Z1390⟩,⟨(R u41 Z2205 41),Z6999,(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3226,(R Z7790 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R Z614 u74 74),Z5407,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1570,Z6494,Z1570,Z1570⟩,⟨(R u48 Z2410 48),Z7136,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3439⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5642,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6722,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R Z7281 u74 74),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3656⟩⟩,⟨⟨⟨Z183,Z4750,Z183,Z183⟩,⟨(R u96 Z1247 96),Z5865,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6895,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3073,Z7632,Z3073,Z3073⟩⟩,⟨⟨Z380,Z5101,Z380,Z380⟩,⟨Z1412,(R Z6154 u119 119),Z1412,Z1412⟩,⟨(R u48 Z2248 48),(R Z7030 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7845 u118 118) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z671,Z5467,Z671,Z671⟩,⟨(R u96 Z1607 96),(R Z6552 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2465 48),(R Z7167 u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3506⟩,⟨⟨(R u82 Z1016 82),Z5697,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1843,Z6746,Z1843,Z1843⟩,⟨Z2796,(R Z7328 u119 119),Z2796,Z2796⟩,Z3733⟩⟩,⟨⟨⟨Z261,Z4824,Z261,Z261⟩,⟨(R Z1306 u81 81),Z5986,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R Z6916 u74 74),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3108,Z7721,Z3108,Z3108⟩⟩,⟨⟨Z518,Z5235,Z518,Z518⟩,⟨(R u96 Z1456 96),(R (R Z6220 u74 74) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u41 Z2301 41),(R Z7052 u74 74),(R u41 Z2301 41),(R u41 Z2301 41)⟩,Z3335⟩,⟨⟨(R u77 Z761 77),Z5526,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1651 96),Z6590,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2487 112),(R Z7217 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3553⟩,⟨⟨(R u21 Z1056 21),Z5741,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1867,Z6770,Z1867,Z1867⟩,⟨(R (R Z2890 u118 118) u119 119),Z7359,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3774⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4924,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u82 Z1351 82),Z6038,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2176,Z6968,Z2176,Z2176⟩,⟨Z3163,(R Z7760 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z554,Z5310,Z554,Z554⟩,⟨(R Z1514 u85 85),Z6290,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2364 48),(R Z7103 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3395⟩,⟨⟨(R u82 Z921 82),Z5574,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1751,(R Z6684 u118 118),Z1751,Z1751⟩,⟨Z2648,(R Z7248 u74 74),Z2648,Z2648⟩,Z3618⟩,⟨⟨(R u82 Z1138 82),Z5784,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R Z1946 u37 37),(R Z6834 u118 118),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7391 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨Z159,Z3872,Z159,Z159⟩,⟨(R u32 Z1218 32),Z5847,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u101 Z2016 101),Z6873,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3035,Z7603,Z3035,Z3035⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5039,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1399,(R Z6104 u74 74),Z1399,Z1399⟩,⟨Z2224,(R Z7005 u119 119),Z2224,Z2224⟩,⟨(R Z3258 u119 119),Z7794,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u77 Z647 77),Z5414,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1578 32),(R Z6514 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2430 112),Z7142,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3455⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5652,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6728,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R (R Z7286 u74 74) u118 118),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3675⟩⟩,⟨⟨⟨Z187,Z4763,Z187,Z187⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5869,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z6899,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3078,(R Z7693 u119 119),Z3078,Z3078⟩⟩,⟨⟨Z405,Z5132,Z405,Z405⟩,⟨(R u32 Z1425 32),Z6162,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z7034,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3319⟩,⟨⟨Z697,Z5480,Z697,Z697⟩,⟨(R u32 Z1629 32),Z6561,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2474 112),Z7172,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3514⟩,⟨⟨Z1022,Z5713,Z1022,Z1022⟩,⟨Z1847,(R Z6753 u74 74),Z1847,Z1847⟩,⟨(R Z2809 u51 51),Z7343,(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3758⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4858,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1313,Z5992,Z1313,Z1313⟩,⟨(R u41 Z2140 41),Z6923,(R u41 Z2140 41),(R u41 Z2140 41)⟩,⟨(R Z3127 u57 57),Z7735,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5252,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u21 Z1471 21),Z6242,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u101 (R u77 Z2330 77) 101),Z7059,(R u101 (R u77 Z2330 77) 101),(R u101 (R u77 Z2330 77) 101)⟩,Z3351⟩,⟨⟨(R u77 Z765 77),Z5537,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1655 96),Z6597,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2515 113),(R (R Z7223 u74 74) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3560⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5746,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u101 Z1899 101),Z6777,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u113 Z2928 113),(R Z7365 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3800⟩⟩,⟨⟨⟨Z302,Z4933,Z302,Z302⟩,⟨Z1364,Z6060,Z1364,Z1364⟩,⟨(R (R Z2185 u74 74) u105 105),Z6983,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3181,(R Z7764 u119 119),Z3181,Z3181⟩⟩,⟨⟨(R Z562 u67 67),Z5362,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1534 32),Z6411,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),Z7118,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3417⟩,⟨⟨(R u82 Z925 82),Z5580,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R Z1759 u97 97),(R Z6698 u119 119),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7254 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3633⟩,⟨⟨(R u21 Z1152 21),Z5801,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1954 101),Z6839,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2988,Z7397,Z2988,Z2988⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3877,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),Z5852,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),(R Z6879 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3049 u115 115),Z7622,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z354,Z5053,Z354,Z354⟩,⟨Z1404,Z6126,Z1404,Z1404⟩,⟨Z2235,(R Z7022 u118 118),Z2235,Z2235⟩,⟨(R Z3262 u119 119),(R Z7834 u118 118),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u77 Z654 77),Z5427,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1599 96),Z6524,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2435 112),(R Z7159 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3462⟩,⟨⟨Z989,Z5679,Z989,Z989⟩,⟨Z1821,Z6732,Z1821,Z1821⟩,⟨Z2750,(R Z7290 u74 74),Z2750,Z2750⟩,Z3697⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4775,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1284,Z5930,Z1284,Z1284⟩,⟨(R u112 Z2071 112),(R Z6906 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3086,Z7699,Z3086,Z3086⟩⟩,⟨⟨Z471,Z5164,Z471,Z471⟩,⟨Z1437,(R Z6190 u74 74),Z1437,Z1437⟩,⟨(R u112 Z2275 112),(R Z7042 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3323⟩,⟨⟨Z724,Z5496,Z724,Z724⟩,⟨(R u96 Z1643 96),Z6566,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2478 112),(R Z7179 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3521⟩,⟨⟨(R u82 Z1028 82),Z5724,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1854,(R (R Z6759 u74 74) u118 118),Z1854,Z1854⟩,⟨Z2843,(R Z7349 u119 119),Z2843,Z2843⟩,Z3762⟩⟩,⟨⟨⟨Z289,Z4883,Z289,Z289⟩,⟨(R Z1329 u18 18),(R Z6014 u119 119),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u41 Z2144 41),Z6929,(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨Z3147,Z7739,Z3147,Z3147⟩⟩,⟨⟨Z539,Z5266,Z539,Z539⟩,⟨(R u21 Z1481 21),Z6260,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2348,Z7065,Z2348,Z2348⟩,Z3372⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5557,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,(R Z6656 u118 118),Z1712,Z1712⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z7238 u74 74),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3566⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z5750,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6812,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R Z2942 u105 105),Z7369,(R Z2942 u105 105),(R Z2942 u105 105)⟩,Z3820⟩⟩,⟨⟨⟨Z310,Z4965,Z310,Z310⟩,⟨Z1373,Z6080,Z1373,Z1373⟩,⟨Z2189,Z6989,Z2189,Z2189⟩,⟨(R Z3206 u118 118),Z7768,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z567,Z5370,Z567,Z567⟩,⟨(R u96 Z1548 96),Z6416,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2388 112),(R Z7124 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3424⟩,⟨⟨(R u82 Z929 82),Z5584,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R Z1763 u97 97),Z6708,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2676 u115 115),(R (R Z7260 u74 74) u118 118),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3641⟩,⟨⟨Z1167,Z5816,Z1167,Z1167⟩,⟨Z1963,Z6845,Z1963,Z1963⟩,⟨Z2996,Z7585,Z2996,Z2996⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31147 ok31147)
