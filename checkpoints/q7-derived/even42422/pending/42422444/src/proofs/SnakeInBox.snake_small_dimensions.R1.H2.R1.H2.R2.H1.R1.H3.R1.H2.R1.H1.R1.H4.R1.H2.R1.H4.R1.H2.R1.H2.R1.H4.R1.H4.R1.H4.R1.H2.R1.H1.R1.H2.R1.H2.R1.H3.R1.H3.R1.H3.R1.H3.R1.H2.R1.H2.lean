import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s24459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144003926019784732) (lf 57349) (lf 57349)) (node (lf 7583703087) (lf 9298140883638609985564) (lf 7583703087) (lf 7583703087)) (node (lf 14631469267) (lf 7453223270889304653832) (lf 14631469267) (lf 14631469267)) (lf 136356019486902)) (node (node (lf 44531361898505) (lf 1116992774085738550) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639541) (lf 7822239234749645635624) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 1098956382189010958) (lf 16711884953) (lf 16711884953)) (lf 3350935)) (node (node (lf 120409073901723) (lf 7895918115857467949080) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 7822320309438543102010) (lf 12819226783) (lf 12819226783)) (node (lf 778329) (lf 8707745992987516633114) (lf 778329) (lf 778329)) (lf 3309875)) (node (node (lf 1026919682362613922) (lf 7896134288639582126104) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 119860593516682) (lf 1157560354500165658) (lf 119860593516682) (lf 119860593516682)) (node (lf 139104396091597) (lf 1108019656671526962) (lf 139104396091597) (lf 139104396091597)) (lf 3178869))) (node (node (node (lf 22541129293829) (lf 1144003926154002462) (lf 22541129293829) (lf 22541129293829)) (node (lf 16174686353) (lf 7379481342685233922078) (lf 16174686353) (lf 16174686353)) (node (lf 134704470319301) (lf 1098953083654127624) (lf 134704470319301) (lf 134704470319301)) (lf 17114833115)) (node (node (lf 14228357272) (lf 1135019267223158860) (lf 14228357272) (lf 14228357272)) (node (lf 4094124083) (lf 9298059825442386935848) (lf 4094124083) (lf 4094124083)) (node (lf 14698569883) (lf 6051225692985136201750) (lf 14698569883) (lf 14698569883)) (lf 3162391)) (node (node (lf 1810589) (lf 8043537104443686584344) (lf 1810589) (lf 1810589)) (node (lf 1548465) (lf 141298384551969) (lf 1548465) (lf 1548465)) (node (lf 1810649) (lf 9002758795676143108132) (lf 1810649) (lf 1810649)) (lf 3293509)) (node (node (lf 1384489) (lf 7379409283991684235292) (lf 1384489) (lf 1384489)) (node (lf 14832738501) (lf 882796795087323174) (lf 14832738501) (lf 14832738501)) (lf 17047617710) (lf 3441021))) (node (node (node (lf 13624270987) (lf 837764099630121004) (lf 13624270987) (lf 13624270987)) (node (lf 12685058213) (lf 8855274911780210950174) (lf 12685058213) (lf 12685058213)) (node (lf 12618104422856315822102) (lf 6124994650483552600078) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 9445872510601273245884)) (node (node (lf 118209782161559) (lf 1144050655733727352) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107765) (lf 7527172397661583638574) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 9076545764274534137878) (lf 16980353243) (lf 16980353243)) (lf 3391773)) (node (node (lf 122606218076303) (lf 7895990173451506008088) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111747322053) (lf 945844441963970574) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 9003074047650059616292) (lf 15906676933) (lf 15906676933)) (lf 3162451)) (node (node (lf 6789194545579406164104) (lf 7895963154052764991516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1827023) (lf 135247849472033) (lf 1827023) (lf 1827023)) (lf 66528305913909) (lf 819744752043212816))) (node (node (node (lf 25840603766799) (lf 1116988376039227438) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669479) (lf 9150566932148176764958) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401625) (lf 7453223274187839537166) (lf 5973401625) (lf 5973401625)) (lf 1056881)) (node (node (lf 14563877001) (lf 6198808653873847435288) (lf 14563877001) (lf 14563877001)) (node (lf 4228341807) (lf 7822320307239519846454) (lf 4228341807) (lf 4228341807)) (node (lf 6376054815) (lf 7748371185964799000602) (lf 6376054815) (lf 6376054815)) (lf 3260711)) (node (node (lf 1351843) (lf 9150404799263056248856) (lf 1351843) (lf 1351843)) (node (lf 1777865) (lf 747682209196195866) (lf 1777865) (lf 1777865)) (node (lf 136355549839528) (lf 9002956955159259398182) (lf 136355549839528) (lf 136355549839528)) (lf 3440993)) (node (node (lf 1062952877965025444) (lf 7600896313666168111132) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948559) (lf 8707502788712033533960) (lf 16174948559) (lf 16174948559)) (lf 2023543) (lf 1144003925751349272)))) (node (node (node (node (lf 2483101701) (lf 810737553727979550) (lf 2483101701) (lf 2483101701)) (node (lf 3288670225) (lf 6641584558137745408030) (lf 3288670225) (lf 3288670225)) (node (lf 51132995625029) (lf 9076536749378697986056) (lf 51132995625029) (lf 51132995625029)) (lf 66528305946681)) (node (node (lf 9731956873) (lf 918836589504331834) (lf 9731956873) (lf 9731956873)) (node (lf 12416639157) (lf 9371765736944066543656) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905995) (lf 8707745986390446866446) (lf 52232909905995) (lf 52232909905995)) (lf 3514795)) (node (node (lf 981886983818403978) (lf 9297870665461944008728) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 516129) (lf 8043699252721969889338) (lf 516129) (lf 516129)) (node (lf 761945) (lf 9002920919765170602010) (lf 761945) (lf 761945)) (lf 3359035)) (node (node (lf 3154452519) (lf 9371873814539030609944) (lf 3154452519) (lf 3154452519)) (node (lf 51132458688581) (lf 882795697723179044) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104127590573) (lf 8707809066472044118084) (lf 139104127590573) (lf 139104127590573)) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 837761900606865448) (lf 40134926082057) (lf 40134926082057)) (node (lf 168229171789875) (lf 7379508364282998194206) (lf 168229171789875) (lf 168229171789875)) (node (lf 16443449557) (lf 8707745983091911983112) (lf 16443449557) (lf 16443449557)) (lf 139654889947322)) (node (node (lf 1237015) (lf 1144027565989544014) (lf 1237015) (lf 1237015)) (node (lf 3959840795) (lf 9150548923247225389096) (lf 3959840795) (lf 3959840795)) (node (lf 6241869909) (lf 8707556839604143472662) (lf 6241869909) (lf 6241869909)) (lf 3375385)) (node (node (lf 34636696870935) (lf 6420241640352802766872) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 1157515273314795528) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 945846087204618276) (lf 2105561) (lf 2105561)) (lf 3244363)) (node (node (lf 10920724719606218145800) (lf 7895918118056491204636) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695823) (lf 945847192018108454) (lf 1695823) (lf 1695823)) (lf 13577380161132188794928) (lf 3359103))) (node (node (node (lf 13758734475) (lf 981879287706239020) (lf 13758734475) (lf 13758734475)) (node (lf 31339772796967) (lf 7527172388865490616350) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384919) (lf 8707538820807587446798) (lf 14564384919) (lf 14564384919)) (lf 1720445434923302974)) (node (node (lf 117659959230615) (lf 6346382602065745772560) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685107381) (lf 8043681231726390607918) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 9076680872263355498518) (lf 14832803997) (lf 14832803997)) (lf 3359007)) (node (node (lf 8191210140627843104918) (lf 9371729699350954491928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125358554284229) (lf 725164212468531222) (lf 125358554284229) (lf 125358554284229)) (node (lf 15369543845) (lf 1062940778772709414) (lf 15369543845) (lf 15369543845)) (lf 3293523)) (node (node (lf 19998916652) (lf 7379472334386467536924) (lf 19998916652) (lf 19998916652)) (node (lf 1712209) (lf 1157554859760517188) (lf 1712209) (lf 1712209)) (lf 1675405039931916340) (lf 1144003925214478352))) (node (node (node (lf 96217938927759) (lf 837768497676632116) (lf 96217938927759) (lf 96217938927759)) (node (lf 135801968320663) (lf 6715398561528040243240) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901705) (lf 9076536752677232869390) (lf 8120901705) (lf 8120901705)) (lf 2105585)) (node (node (lf 50029859676187) (lf 7600761203478323494936) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309023) (lf 9371846809433940754486) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 747682203894595610) (lf 14967070935) (lf 14967070935)) (lf 3244331)) (node (node (lf 24741763391493) (lf 7896044216647034552344) (lf 24741763391493) (lf 24741763391493)) (node (lf 13490495625) (lf 945840589646340122) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664285675688) (lf 9076897053841562697766) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3539297)) (node (node (lf 3154436111) (lf 9297996768450533867548) (lf 3154436111) (lf 3154436111)) (node (lf 16174948553) (lf 6124994647185017716744) (lf 16174948553) (lf 16174948553)) (lf 8121147479) (lf 810737553593761820)))) (node (node (node (node (lf 1543577607) (lf 918823944785068062) (lf 1543577607) (lf 1543577607)) (node (lf 11879702697) (lf 7527028273677414498334) (lf 11879702697) (lf 11879702697)) (node (lf 12544200349672429731908) (lf 7748380183268449107976) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 16712130805)) (node (node (lf 11879456905) (lf 1144016570873266234) (lf 11879456905) (lf 11879456905)) (node (lf 12416622761) (lf 7896044225443127574568) (lf 12416622761) (lf 12416622761)) (node (lf 12765570287955624935450) (lf 9002920913168100835342) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244303)) (node (node (lf 1279072873855819802) (lf 6641584554839210524696) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 401441) (lf 9150566947541339553850) (lf 401441) (lf 401441)) (node (lf 1056849) (lf 9076743924857162055706) (lf 1056849) (lf 1056849)) (lf 3440961)) (node (node (lf 3691307015) (lf 9298122867041077215256) (lf 3691307015) (lf 3691307015)) (node (lf 12249124504285802504260) (lf 945846092506480676) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1135039063399366828) (lf 8707809069770579001418) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3424633))) (node (node (node (lf 92369178460297) (lf 963862690173468712) (lf 92369178460297) (lf 92369178460297)) (node (lf 33538661834789) (lf 7379517371482252951582) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406084) (lf 8707773004689676255240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14020102025498824900668)) (node (node (lf 30238650327047) (lf 1117010366271782998) (lf 30238650327047) (lf 30238650327047)) (node (lf 104466222637210) (lf 9371765739143089799212) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241820749) (lf 7231862349700968775702) (lf 6241820749) (lf 6241820749)) (lf 3490073)) (node (node (lf 34636696838159) (lf 9150359763266782461976) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105505) (lf 1157554855733985288) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 7748515306650433257508) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440973)) (node (node (lf 11342766245) (lf 9297870667660967264284) (lf 11342766245) (lf 11342766245)) (node (lf 1712335) (lf 1107976775717404705) (lf 1712335) (lf 1712335)) (lf 16175177937) (lf 3473791))) (node (node (node (lf 13758734493) (lf 810743601377476654) (lf 13758734493) (lf 13758734493)) (node (lf 34638307680279) (lf 8043681222930297585694) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577716439) (lf 6125012664882062114830) (lf 16577716439) (lf 16577716439)) (lf 2089183)) (node (node (lf 10330428900450345598984) (lf 8043492064049366286352) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12685058221) (lf 7896026217641687826484) (lf 12685058221) (lf 12685058221)) (node (lf 9298154428528259072156) (lf 9076743922658138800150) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3490079)) (node (node (lf 270367) (lf 7896017195049270280216) (lf 270367) (lf 270367)) (node (lf 1687752) (lf 945844442500841494) (lf 1687752) (lf 1687752)) (node (lf 16175112361) (lf 8707745999584586399782) (lf 16175112361) (lf 16175112361)) (lf 3359063)) (node (node (lf 4094009381) (lf 8043564128240474112028) (lf 4094009381) (lf 4094009381)) (node (lf 5436465169) (lf 1157559260491448428) (lf 5436465169) (lf 5436465169)) (lf 136905641074869) (lf 783715955561054232))) (node (node (node (lf 113811198828687) (lf 1116991674574110772) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107986675685179542) (lf 7600869298665473605672) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564384969) (lf 7748380186566983991310) (lf 14564384969) (lf 14564384969)) (lf 3219847)) (node (node (lf 1270064576834273307) (lf 6420178589958019465240) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8523341855) (lf 9150539923744552026166) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 8707610884998695272474) (lf 14967038159) (lf 14967038159)) (lf 3391789)) (node (node (lf 1315075283132653572) (lf 7896107267041817853976) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1486237360290627659) (lf 1062934181702803482) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129722466349) (lf 1107993268392067122) (lf 62129722466349) (lf 62129722466349)) (lf 3285391)) (node (node (lf 12819226791) (lf 9150485866255372320796) (lf 12819226791) (lf 12819226791)) (node (lf 50033618231379) (lf 9076473698983914684424) (lf 50033618231379) (lf 50033618231379)) (lf 7986667575) (lf 918823944650850332)))) (node (node (node (node (lf 2617434119) (lf 981874339568369694) (lf 2617434119) (lf 2617434119)) (node (lf 11879686289) (lf 6862963501421172195358) (lf 11879686289) (lf 11879686289)) (node (lf 134704738771155) (lf 882780298319118344) (lf 134704738771155) (lf 134704738771155)) (lf 16712114361)) (node (node (lf 14295474329) (lf 1117002669690388552) (lf 14295474329) (lf 14295474329)) (node (lf 16711622825) (lf 7822320299542938452008) (lf 16711622825) (lf 16711622825)) (node (lf 14967070931) (lf 9076743918260092289038) (lf 14967070931) (lf 14967070931)) (lf 3440913)) (node (node (lf 1286299) (lf 7527028270378879615000) (lf 1286299) (lf 1286299)) (node (lf 1564849) (lf 9150548940839411433544) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 7231871364596804927524) (lf 1827033) (lf 1827033)) (lf 3547567)) (node (node (lf 819750800968704162) (lf 6346391615862070296604) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 14832738507) (lf 91270270042150) (lf 14832738507) (lf 14832738507)) (node (lf 17114734767) (lf 9003074072938827055186) (lf 17114734767) (lf 17114734767)) (lf 3219847))) (node (node (node (lf 1171595) (lf 1134999476013858856) (lf 1171595) (lf 1171595)) (node (lf 11363716799950966136882) (lf 7600896314765679738910) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426781003799) (lf 9002956938666584981512) (lf 65426781003799) (lf 65426781003799)) (lf 16980549869)) (node (node (lf 10256777031044749778950) (lf 1144034163059310682) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4094124061) (lf 9150485875051465343020) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 747680004871340054) (lf 6241755165) (lf 6241755165)) (lf 3277083)) (node (node (lf 86441664369572614550798350) (lf 7379481339386699038744) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463857270853) (lf 738678859104550926) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2007269) (lf 9002920925262728740900) (lf 2007269) (lf 2007269)) (lf 3359055)) (node (node (lf 11342766217) (lf 6715371533333206204444) (lf 11342766217) (lf 11342766217)) (node (lf 1695947) (lf 111061479538738) (lf 1695947) (lf 1695947)) (lf 16175177937) (lf 734173610343907344))) (node (node (node (lf 112161730035850) (lf 918829992434565166) (lf 112161730035850) (lf 112161730035850)) (node (lf 34638307581975) (lf 8043708244528061857822) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 9002704740385986658318) (lf 1777753) (lf 1777753)) (lf 2105473)) (node (node (lf 10268893321) (lf 9150359758868735950864) (lf 10268893321) (lf 10268893321)) (node (lf 16980091053) (lf 7896107282434980642868) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 6125057707475405668378) (lf 8523604059) (lf 8523604059)) (lf 3260709)) (node (node (lf 1319071) (lf 7600878297068635340824) (lf 1319071) (lf 1319071)) (node (lf 14564270277) (lf 738678859909857306) (lf 14564270277) (lf 14564270277)) (node (lf 16712081577) (lf 8707773021182350671910) (lf 16712081577) (lf 16712081577)) (lf 3440987)) (node (node (lf 15906250925) (lf 8043600157037493141532) (lf 15906250925) (lf 15906250925)) (node (lf 5436416017) (lf 639585917232857096) (lf 5436416017) (lf 5436416017)) (lf 1135043461982748884) (lf 918823944382414872))) (node (node (node (lf 927837191354318991) (lf 900819991971561526) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655833) (lf 9150395800859894513704) (lf 3825655833) (lf 3825655833)) (node (lf 16711885013) (lf 882783596854001678) (lf 16711885013) (lf 16711885013)) (lf 3285391)) (node (node (lf 120407194837147) (lf 7379409281792660979736) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 9372026953419035902006) (lf 17114325179) (lf 17114325179)) (node (lf 14966972575) (lf 909811792090644506) (lf 14966972575) (lf 14966972575)) (lf 3162419)) (node (node (lf 125906229469349) (lf 9298059816646293913624) (lf 125906229469349) (lf 125906229469349)) (node (lf 120410416455883) (lf 1157559254988521498) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639371844329504812) (lf 1062964968028782642) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3457393)) (node (node (lf 1450033) (lf 8043735265026314502172) (lf 1450033) (lf 1450033)) (node (lf 185823505596499) (lf 7453178234893030866952) (lf 185823505596499) (lf 185823505596499)) (lf 136905775308983) (lf 981874339434151964))))) (node (node (node (node (node (lf 17314136068) (lf 756694358199435294) (lf 17314136068) (lf 17314136068)) (node (lf 3288703017) (lf 9371927859933582409756) (lf 3288703017) (lf 3288703017)) (node (lf 14631485651) (lf 7748371176069194350600) (lf 14631485651) (lf 14631485651)) (lf 1144050661371592886)) (node (node (lf 10035389090458612408334) (lf 1135007172595253302) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 3825541145) (lf 7896026211044618059816) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 1107963581577969678) (lf 1794139) (lf 1794139)) (lf 3416479)) (node (node (lf 837756402579759242) (lf 8043492068447412797464) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 17114325167) (lf 7896107285733515526202) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 9002893898167406329882) (lf 778321) (lf 778321)) (lf 3326259)) (node (node (lf 1026919682631049378) (lf 8043708241229526974488) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1679437) (lf 747687708901818404) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 7748542345840383574084) (lf 139104396091565) (lf 139104396091565)) (lf 3228021))) (node (node (node (lf 40133315338245) (lf 783718705078321192) (lf 40133315338245) (lf 40133315338245)) (node (lf 8855234388183685070992) (lf 8043564129339985739806) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14295916741) (lf 1107960283043086344) (lf 14295916741) (lf 14295916741)) (lf 16980336827)) (node (node (lf 116560313417880) (lf 1144026466477916236) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124059) (lf 9150512894450206359592) (lf 4094124059) (lf 4094124059)) (node (lf 14698504347) (lf 6125012669280108625942) (lf 14698504347) (lf 14698504347)) (lf 3211543)) (node (node (lf 14832607389) (lf 9150341748868272947224) (lf 14832607389) (lf 14832607389)) (node (lf 1548449) (lf 725157614459142152) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 9076545771971115532324) (lf 2105565) (lf 2105565)) (lf 3342661)) (node (node (lf 26940786663461) (lf 7526983236581629083676) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906480325) (lf 1157532867514368038) (lf 15906480325) (lf 15906480325)) (lf 16107815086) (lf 3473789))) (node (node (node (lf 10537279627) (lf 900814494413422636) (lf 10537279627) (lf 10537279627)) (node (lf 16443154597) (lf 9150422816960100646942) (lf 16443154597) (lf 16443154597)) (node (lf 14564384979) (lf 675618012786769934) (lf 14564384979) (lf 14564384979)) (lf 2089087)) (node (node (lf 118209782210711) (lf 1144052854756982908) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 7600959373956556062766) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 909809593067388950) (lf 14832853149) (lf 14832853149)) (lf 3440925)) (node (node (lf 122608365592731) (lf 8043564126041450856472) (lf 122608365592731) (lf 122608365592731)) (node (lf 125908377215173) (lf 1062938032275816462) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 882796790993535014) (lf 15906676901) (lf 15906676901)) (lf 3195219)) (node (node (lf 3959808045) (lf 8043537106642709839900) (lf 3959808045) (lf 3959808045)) (node (lf 14966972559) (lf 909834887673495620) (lf 14966972559) (lf 14966972559)) (lf 68727329169461) (lf 837759150552727568))) (node (node (node (lf 43432789811215) (lf 1135002774548742190) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669463) (lf 9298140884738121613342) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 7748371179367729233934) (lf 5973385289) (lf 5973385289)) (lf 2105599)) (node (node (lf 7969822190145161576584) (lf 6420169582758764707864) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341791) (lf 7896107283534492270646) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 8707601877799440515098) (lf 8523604047) (lf 8523604047)) (lf 3522857)) (node (node (lf 1368227) (lf 9371765728147973521432) (lf 1368227) (lf 1368227)) (node (lf 1646729) (lf 882794047985975322) (lf 1646729) (lf 1646729)) (node (lf 131956697792680) (lf 9076743931454231822374) (lf 131956697792680) (lf 131956697792680)) (lf 3473761)) (node (node (lf 1433647) (lf 8043618171436002656284) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 9002650693891923230728) (lf 14027448465) (lf 14027448465)) (lf 8523817079) (lf 734173611149213724)))) (node (node (node (node (lf 4630585349) (lf 819744752982736926) (lf 4630585349) (lf 4630585349)) (node (lf 7583703081) (lf 6715371534432717832222) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158341) (lf 747672308289945608) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955258445950812216)) (node (node (lf 11879456911) (lf 963872585778118714) (lf 11879456911) (lf 11879456911)) (node (lf 12416639145) (lf 7379535391378320605224) (lf 12416639145) (lf 12416639145)) (node (lf 52232909840411) (lf 9002893891570336563214) (lf 52232909840411) (lf 52232909840411)) (lf 3547567)) (node (node (lf 981886983952621706) (lf 9371657641756916432920) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1056831) (lf 8043708259921224646714) (lf 1056831) (lf 1056831)) (node (lf 761937) (lf 9076707896060143026202) (lf 761937) (lf 761937)) (lf 3350935)) (node (node (lf 2751782919) (lf 7896161310237346398232) (lf 2751782919) (lf 2751782919)) (node (lf 59928551710789) (lf 1157532867380150308) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307497500845) (lf 9002956971651933814852) (lf 130307497500845) (lf 130307497500845)) (lf 3277175))) (node (node (node (lf 92919001391241) (lf 900812295390167080) (lf 92919001391241) (lf 92919001391241)) (node (lf 168229171806259) (lf 7896017198347805163550) (lf 168229171806259) (lf 168229171806259)) (node (lf 14832804037) (lf 9002893888271801679880) (lf 14832804037) (lf 14832804037)) (lf 16913219770)) (node (node (lf 30238650343447) (lf 1117009266760155220) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834534455804051482) (lf 9372062974519473537064) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869901) (lf 9002704744784033169430) (lf 6241869901) (lf 6241869901)) (lf 3408153)) (node (node (lf 52228882915351) (lf 7379472332187444281368) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 882794046778015752) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 1062939679261081636) (lf 1777825) (lf 1777825)) (lf 3260747)) (node (node (lf 97318121824421) (lf 8043492070646436053020) (lf 97318121824421) (lf 97318121824421)) (node (lf 1504253957957607498) (lf 1157540564095877158) (lf 1504253957957607498) (lf 1504253957957607498)) (lf 1657395039200477232) (lf 3383707))) (node (node (node (lf 11611119761) (lf 1116987276527599660) (lf 11611119761) (lf 11611119761)) (node (lf 31339772796951) (lf 7600959365160463040542) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967038163) (lf 9002686725987477143566) (lf 14967038163) (lf 14967038163)) (lf 14093889002893308837950)) (node (node (lf 117659959279767) (lf 6862891436130552741904) (lf 117659959279767) (lf 117659959279767)) (node (lf 12685107373) (lf 9150485876150976970798) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 9002920917566147346454) (lf 16980353229) (lf 16980353229)) (lf 3408159)) (node (node (lf 8191210140627843104910) (lf 6715425574329711493144) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125358554316997) (lf 1157515274254319638) (lf 125358554316997) (lf 125358554316997)) (node (lf 974887) (lf 1107976775717503014) (lf 974887) (lf 974887)) (lf 3342675)) (node (node (lf 19998916654) (lf 8043555121041219354652) (lf 19998916654) (lf 19998916654)) (node (lf 5436465229) (lf 1098986072023400516) (lf 5436465229) (lf 5436465229)) (lf 1675407238955171892) (lf 734172511369134104))) (node (node (node (lf 113810124972175) (lf 900818892459933748) (lf 113810124972175) (lf 113810124972175)) (node (lf 855785096552431766) (lf 9150368779262130241576) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973286937) (lf 747675606824828942) (lf 5973286937) (lf 5973286937)) (lf 3162371)) (node (node (lf 50031738724379) (lf 8043483061248158040088) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341879) (lf 9150503894947532996662) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 7231871359099246788634) (lf 14967070927) (lf 14967070927)) (lf 3260715)) (node (node (lf 29139809902597) (lf 8043618169236979400728) (lf 29139809902597) (lf 29139809902597)) (node (lf 14027399305) (lf 945844442769276954) (lf 14027399305) (lf 14027399305)) (node (lf 1941613) (lf 909834881834975282) (lf 1941613) (lf 1941613)) (lf 3178861)) (node (node (lf 4228243471) (lf 9371783744745506291740) (lf 4228243471) (lf 4228243471)) (node (lf 14027399313) (lf 675614714251886600) (lf 14027399313) (lf 14027399313)) (lf 66528440148023) (lf 819744752848519196)))) (node (node (node (node (lf 2617319431) (lf 927831144039825438) (lf 2617319431) (lf 2617319431)) (node (lf 11879702673) (lf 7822176178857304195102) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262711230546) (lf 8707610875103090622472) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 16712130777)) (node (node (lf 14026940553) (lf 918844286085726280) (lf 14026940553) (lf 14026940553)) (node (lf 12416622745) (lf 8043618178033072422952) (lf 12416622745) (lf 12416622745)) (node (lf 14832853203) (lf 9076707889463073259534) (lf 14832853203) (lf 14832853203)) (lf 3293455)) (node (node (lf 10478164998020239958042) (lf 6715371531134182948888) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788214909369626001440) (lf 9298140900131284402234) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 663585) (lf 9003074042152501477402) (lf 663585) (lf 663585)) (lf 3473729)) (node (node (lf 10846928735012546469894) (lf 9371909843336049639448) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 114912724082885) (lf 1157540563961659428) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994217999302828) (lf 9002956974950468698186) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3449251))) (node (node (node (lf 109961364504713) (lf 981877088682983464) (lf 109961364504713) (lf 109961364504713)) (node (lf 64324987412517) (lf 8043600158137004769310) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 9002920909869565952008) (lf 1761367) (lf 1761367)) (lf 14020102025498824769596)) (node (node (lf 47832447049751) (lf 1135024764781297750) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 7379535393577343860780) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 7453223278585886048278) (lf 8389369941) (lf 8389369941)) (lf 3522841)) (node (node (lf 52228882882575) (lf 6641611576436974796824) (lf 52228882882575) (lf 52228882882575)) (node (lf 9445588753034933305504) (lf 1098966828892192776) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1876131) (lf 9002893903664964468772) (lf 1876131) (lf 1876131)) (lf 3457357)) (node (node (lf 11879653543) (lf 9371657643955939688476) (lf 11879653543) (lf 11879653543)) (node (lf 14027448463) (lf 1107976778603741222) (lf 14027448463) (lf 14027448463)) (lf 16175177905) (lf 3506559))) (node (node (node (lf 94568470151306) (lf 819750800632234030) (lf 94568470151306) (lf 94568470151306)) (node (lf 30239992635415) (lf 9150485867354883948574) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038103) (lf 693632411296284686) (lf 14967038103) (lf 14967038103)) (lf 2089151)) (node (node (lf 10330573028833030774806) (lf 6862963493724590800912) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685058205) (lf 9371765743541136310324) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 9003074039953478221846) (lf 1826911) (lf 1826911)) (lf 3522847)) (node (node (lf 270365) (lf 6863008534118911098904) (lf 270365) (lf 270365)) (node (lf 1753288) (lf 1157554856673509398) (lf 1753288) (lf 1753288)) (node (lf 16711983305) (lf 9002893904764476096550) (lf 16711983305) (lf 16711983305)) (lf 3424599)) (node (node (lf 7315234853) (lf 8043591149838238384156) (lf 7315234853) (lf 7315234853)) (node (lf 5436448841) (lf 5534662808028219293704) (lf 5436448841) (lf 5436448841)) (lf 139104664461525) (lf 810737553325326360))) (node (node (node (lf 783713206245908618) (lf 1135006073083625524) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107989974220062870) (lf 7822230227550390878248) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885015) (lf 8707610878401625505806) (lf 16711885015) (lf 16711885015)) (lf 3227907)) (node (node (lf 1270064576834289691) (lf 6641539518842936737816) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325111) (lf 9371900852629469298742) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 9002758790178584969242) (lf 17114587351) (lf 17114587351)) (lf 3440941)) (node (node (lf 1315079681179164676) (lf 8043681219631762702360) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 181424653697099) (lf 1062938033081122842) (lf 181424653697099) (lf 181424653697099)) (node (lf 68726792233005) (lf 1062960569982206002) (lf 68726792233005) (lf 68726792233005)) (lf 3375473)) (node (node (lf 11745419407) (lf 8043699236229295472668) (lf 11745419407) (lf 11745419407)) (node (lf 1522266157846528083) (lf 6051225685288554807304) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 13798732086666477617206) (lf 927831143905607708)))) (node (node (node (node (lf 1122313) (lf 1080953531370700830) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 7379472335485979164702) (lf 16174686381) (lf 16174686381)) (node (lf 14564368595) (lf 909801896485994504) (lf 14564368595) (lf 14564368595)) (lf 136905641107641)) (node (node (lf 14295670937) (lf 1135017068199903304) (lf 14295670937) (lf 14295670937)) (node (lf 16711622809) (lf 7896107275837910876200) (lf 16711622809) (lf 16711622809)) (node (lf 14967070923) (lf 9003074035555431710734) (lf 14967070923) (lf 14967070923)) (lf 3457297)) (node (node (lf 12684861595) (lf 7600815246673852039192) (lf 12684861595) (lf 12684861595)) (node (lf 1564833) (lf 9372062992111659581512) (lf 1564833) (lf 1564833)) (node (lf 1827025) (lf 7453232293481722200100) (lf 1827025) (lf 1827025)) (lf 3178821)) (node (node (lf 95668787273890) (lf 6420178592157042720796) (lf 95668787273890) (lf 95668787273890)) (node (lf 15906480331) (lf 141298384650278) (lf 15906480331) (lf 15906480331)) (node (lf 16174932143) (lf 9076861049233799479378) (lf 16174932143) (lf 16174932143)) (lf 3375485))) (node (node (node (lf 1269899) (lf 1144006675268616232) (lf 1269899) (lf 1269899)) (node (lf 11363716799950966136868) (lf 7822257243650597011486) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65427317907479) (lf 9003074032256896827400) (lf 65427317907479) (lf 65427317907479)) (lf 16980549853)) (node (node (lf 10256777044238889312262) (lf 1135039058432458864) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8389107771) (lf 9150666019036560490540) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 7231871356900223533078) (lf 8389369885) (lf 8389369885)) (lf 3293467)) (node (node (lf 86441664369572614550765582) (lf 7527055291976643887128) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459208065542299652) (lf 1157515273717448718) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1876165) (lf 9076707901557701165092) (lf 1876165) (lf 1876165)) (lf 3408207)) (node (node (lf 11879653541) (lf 6862945485923151052828) (lf 11879653541) (lf 11879653541)) (node (lf 13893197967) (lf 141300800766002) (lf 13893197967) (lf 13893197967)) (lf 2007157) (lf 756694357259911184))) (node (node (node (lf 112161730035856) (lf 954858789453594670) (lf 112161730035856) (lf 112161730035856)) (node (lf 65425170161687) (lf 8043735266125826129950) (lf 65425170161687) (lf 65425170161687)) (node (lf 5973401685) (lf 6125057700878335901710) (lf 5973401685) (lf 5973401685)) (lf 1056895)) (node (node (lf 14563877015) (lf 9371765723749927010320) (lf 14563877015) (lf 14563877015)) (node (lf 16980091037) (lf 8043681235024925491252) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 738675004639838234) (lf 6376087583) (lf 6376087583)) (lf 3309861)) (node (node (lf 1319069) (lf 7822239225953552613400) (lf 1319069) (lf 1319069)) (node (lf 1646789) (lf 1157515274522755098) (lf 1646789) (lf 1646789)) (node (lf 16174882985) (lf 9002920926362240368678) (lf 16174882985) (lf 16174882985)) (lf 3318163)) (node (node (lf 12684992677) (lf 9371765730346996776988) (lf 12684992677) (lf 12684992677)) (node (lf 7583965201) (lf 7231763262812585050120) (lf 7583965201) (lf 7583965201)) (lf 1135043461982748852) (lf 954852741401444376))) (node (node (node (lf 927837191354310794) (lf 954863187500105782) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639543) (lf 9371756729744811786280) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 909805195020877838) (lf 14564368537) (lf 14564368537)) (lf 3293443)) (node (node (lf 102814874558603) (lf 7526983234382605828120) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292335) (lf 9298276005921082507318) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 1062934181702942746) (lf 17114587295) (lf 17114587295)) (lf 3195187)) (node (node (lf 125906229502117) (lf 9371846792941266337816) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416439435) (lf 1107970178647597082) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441399271468) (lf 1108000964973576242) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3482023)) (node (node (lf 3288719405) (lf 8043744272225569259548) (lf 3288719405) (lf 3288719405)) (node (lf 120410953392339) (lf 6125057697579801018376) (lf 120410953392339) (lf 120410953392339)) (lf 140204310192311) (lf 1080953531236483100))))) (node (node (node (node (node (lf 1335435) (lf 774708756708950046) (lf 1335435) (lf 1335435)) (node (lf 3288702993) (lf 6346436652957855711262) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 8707601867903835865096) (lf 1744981) (lf 1744981)) (lf 139654554370230)) (node (node (lf 82209907429036952849072136) (lf 1144014371850010678) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 8043600163634562908200) (lf 8120639529) (lf 8120639529)) (node (lf 51133398278219) (lf 7453367389375915655182) (lf 51133398278219) (lf 51133398278219)) (lf 3449251)) (node (node (lf 981871590655615114) (lf 8855148807692109463576) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325151) (lf 8043681238323460374586) (lf 17114325151) (lf 17114325151)) (node (lf 1056863) (lf 9076680874462378754074) (lf 1056863) (lf 1056863)) (lf 3391797)) (node (node (lf 1368103) (lf 9150512885654113337368) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1157516374705487908) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057627309) (lf 8707773037675025088580) (lf 132507057627309) (lf 132507057627309)) (lf 3309941))) (node (node (node (lf 22541666230281) (lf 810740302842593320) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439284441139) (lf 6715425577628246376478) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443416787) (lf 7453367386077380771848) (lf 16443416787) (lf 16443416787)) (lf 17047716058)) (node (node (lf 14228553880) (lf 963883580894396494) (lf 14228553880) (lf 14228553880)) (node (lf 4228341811) (lf 7896161319033439420456) (lf 4228341811) (lf 4228341811)) (node (lf 8191345281055680184474) (lf 7231817313704694988822) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227927)) (node (node (lf 1302559) (lf 9297915701458217795608) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 725164211529007112) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 882795691481907236) (lf 1810593) (lf 1810593)) (lf 3162443)) (node (node (lf 22542605918217) (lf 7600770212876601507868) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906611405) (lf 909818394999078950) (lf 15906611405) (lf 15906611405)) (lf 17047339182) (lf 3506557))) (node (node (node (lf 11611119755) (lf 918828892922937388) (lf 11611119755) (lf 11611119755)) (node (lf 1098981675520925860) (lf 9297996769550045495326) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311441748119) (lf 7231799294908138962958) (lf 119311441748119) (lf 119311441748119)) (lf 1720445434923499582)) (node (node (lf 100066162573463) (lf 6346364587667236257808) (lf 100066162573463) (lf 100066162573463)) (node (lf 8389107757) (lf 7822320302841473335342) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1062931982679687190) (lf 14832804045) (lf 14832804045)) (lf 3473693)) (node (node (lf 7010483411371519295630) (lf 9150368770466037219352) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 125908377247941) (lf 1157554856136638478) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 909818389160411174) (lf 16443547845) (lf 16443547845)) (lf 3227987)) (node (node (lf 163831125229612) (lf 9371702679952213475356) (lf 163831125229612) (lf 163831125229612)) (node (lf 1695887) (lf 1157536168062566468) (lf 1695887) (lf 1695887)) (lf 1675407239156768852) (lf 963859940119330832))) (node (node (node (lf 43433863553039) (lf 1144009973803499566) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015642742935) (lf 9371927861033094037534) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 8707601871202370748430) (lf 8120901717) (lf 8120901717)) (lf 2105597)) (node (node (lf 1269787) (lf 6862891440528599253016) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 8043681236124437119030) (lf 8523341883) (lf 8523341883)) (node (lf 6375989279) (lf 9002749782979330211866) (lf 6375989279) (lf 6375989279)) (lf 3162411)) (node (node (lf 1351717) (lf 7379535382582227583000) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1157532866709061658) (lf 14027399365) (lf 14027399365)) (node (lf 136354744303784) (lf 9003074048749571244070) (lf 136354744303784) (lf 136354744303784)) (lf 3490145)) (node (node (lf 3288719399) (lf 8855274910680699322396) (lf 3288719399) (lf 3288719399)) (node (lf 14027432137) (lf 9076437670186895654920) (lf 14027432137) (lf 14027432137)) (lf 69827109511255) (lf 756694358065217564)))) (node (node (node (node (lf 4630814725) (lf 837759151492251678) (lf 4630814725) (lf 4630814725)) (node (lf 7583703057) (lf 6862945487022662680606) (lf 7583703057) (lf 7583703057)) (node (lf 64327403610181) (lf 7231871349203642138632) (lf 64327403610181) (lf 64327403610181)) (lf 13872528070710259286072)) (node (node (lf 14026940559) (lf 981886984287633466) (lf 14026940559) (lf 14026940559)) (node (lf 12416639129) (lf 7600896320263237877800) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 7748542316153569624078) (lf 50033349713947) (lf 50033349713947)) (lf 3383707)) (node (node (lf 1286173) (lf 6346436649659320827928) (lf 1286173) (lf 1286173)) (node (lf 499769) (lf 8043735281518988918842) (lf 499769) (lf 499769)) (node (lf 1056861) (lf 8707809043382299934746) (lf 1056861) (lf 1056861)) (lf 3375425)) (node (node (lf 3691372583) (lf 8043744270026546003992) (lf 3691372583) (lf 3691372583)) (node (lf 59929625469003) (lf 909817295487451172) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104127393965) (lf 9076743947946906239044) (lf 139104127393965) (lf 139104127393965)) (lf 3375481))) (node (node (node (lf 110512261177481) (lf 918826693899681832) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 8043591150937750011934) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 9076680864566774104072) (lf 16443482325) (lf 16443482325)) (lf 17047437498)) (node (node (lf 47830836387863) (lf 1135023665269669972) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107355) (lf 7527082324569524437036) (lf 12685107355) (lf 12685107355)) (node (lf 8389369947) (lf 9076491721079005593622) (lf 8389369947) (lf 8389369947)) (lf 3424537)) (node (node (lf 52228882915343) (lf 7600833261072361553944) (lf 52228882915343) (lf 52228882915343)) (node (lf 1450145) (lf 1157532865501102088) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 1107975676205875236) (lf 2105553) (lf 2105553)) (lf 3293515)) (node (node (lf 101716168335525) (lf 8855148809891132719132) (lf 101716168335525) (lf 101716168335525)) (node (lf 12322848423588720623630) (lf 1062940782329954342) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 13577380161132188794928) (lf 3408255))) (node (node (node (lf 13758603409) (lf 1135001675037114412) (lf 13758603409) (lf 13758603409)) (node (lf 31339772698647) (lf 7822320294045380313118) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650899) (lf 9076473702282449567758) (lf 16577650899) (lf 16577650899)) (lf 2089207)) (node (node (lf 1253401) (lf 8043483056850111528976) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 9298059828740921819182) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 9076707893861119770646) (lf 14832738461) (lf 14832738461)) (lf 3440927)) (node (node (lf 8191210140627843072142) (lf 7379508360984463310872) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14430101705) (lf 882794047717539862) (lf 14430101705) (lf 14430101705)) (node (lf 16712081637) (lf 7453367402570055188518) (lf 16712081637) (lf 16712081637)) (lf 3391829)) (node (node (lf 1417261) (lf 9297933718055750565916) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 1157540566511796298) (lf 5436465225) (lf 5436465225)) (lf 139104933028053) (lf 734173610880778264))) (node (node (node (lf 113811198713999) (lf 918833290969448500) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 6715425583125804515368) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901657) (lf 7231871352502177021966) (lf 8120901657) (lf 8120901657)) (lf 3187075)) (node (node (lf 50031738740763) (lf 6198817661073102192664) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 9371864823832450269238) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 7453232287984164061210) (lf 17114587355) (lf 17114587355)) (lf 3309867)) (node (node (lf 29140078338053) (lf 7600959361861928157208) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663051) (lf 945840592800858138) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 945863679390810162) (lf 68727060930637) (lf 68727060930637)) (lf 3244397)) (node (node (lf 11879702695) (lf 7896107269240841109532) (lf 11879702695) (lf 11879702695)) (node (lf 16174948497) (lf 7231799291609604079624) (lf 16174948497) (lf 16174948497)) (lf 8523800663) (lf 837759151358033948)))) (node (node (node (node (lf 1543626759) (lf 954852741804097566) (lf 1543626759) (lf 1543626759)) (node (lf 16174686383) (lf 8043537107742221467678) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230532) (lf 9002758780282980319240) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 16712130745)) (node (node (lf 7674638256168252850312) (lf 954873083104755784) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622837) (lf 7527172394363048755240) (lf 16711622837) (lf 16711622837)) (node (lf 14832853147) (lf 8707809036785230168078) (lf 14832853147) (lf 14832853147)) (lf 3375377)) (node (node (lf 10478164998020239958042) (lf 6862945483724127797272) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564861) (lf 9371927876426256826426) (lf 1564861) (lf 1564861)) (node (lf 106390194915959185433296928) (lf 9076861018447473901594) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506497)) (node (node (lf 100617059377319) (lf 9372062965723380514840) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027432139) (lf 1098968479837356068) (lf 14027432139) (lf 14027432139)) (node (lf 1135037413527748780) (lf 9003074068540780544074) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3506553))) (node (node (node (lf 109962438312073) (lf 1080956280485314600) (lf 109962438312073) (lf 109962438312073)) (node (lf 64325524299813) (lf 9371765731446508404766) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587159) (lf 9076707886164538376200) (lf 48934106587159) (lf 48934106587159)) (lf 14020102025498287898684)) (node (node (lf 47832446984199) (lf 1144031964036055126) (lf 47832446984199) (lf 47832446984199)) (node (lf 4094124085) (lf 7822320301741961707564) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 7748371183765775745046) (lf 6241820701) (lf 6241820701)) (lf 3195163)) (node (node (lf 52231030431767) (lf 6715398552731947221016) (lf 52231030431767) (lf 52231030431767)) (node (lf 1613893) (lf 1107974028146950152) (lf 1613893) (lf 1613893)) (node (lf 1867938) (lf 9076680879959936892964) (lf 1867938) (lf 1867938)) (lf 3490125)) (node (node (lf 101716168335497) (lf 6420223628153316507676) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448463) (lf 107762944606258) (lf 14027448463) (lf 14027448463)) (lf 1974481) (lf 3539327))) (node (node (node (lf 112160656195722) (lf 837765199141748782) (lf 112160656195722) (lf 112160656195722)) (node (lf 65424633258023) (lf 9298059819944828796958) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577650839) (lf 7231817309306648477710) (lf 16577650839) (lf 16577650839)) (lf 17114587327)) (node (node (lf 84628054252200188107210760) (lf 7895981161854204739600) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 8043618184630142189620) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 9076861016248450646038) (lf 6376087639) (lf 6376087639)) (lf 3178789)) (node (node (lf 270361) (lf 7379517368183718068248) (lf 270361) (lf 270361)) (node (lf 1753294) (lf 1107967979624341526) (lf 1753294) (lf 1753294)) (node (lf 15369576617) (lf 9076680881059448520742) (lf 15369576617) (lf 15369576617)) (lf 3359067)) (node (node (lf 11068532865974057410596) (lf 6863008536317934354460) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 5436448785) (lf 6051171642093026263048) (lf 5436448785) (lf 5436448785)) (lf 139104664461493) (lf 819744752580083736))) (node (node (node (lf 927828394321764490) (lf 1144013272338382900) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1515577) (lf 7896017203845363302440) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 9002758783581515202574) (lf 14564384921) (lf 14564384921)) (lf 3252619)) (node (node (lf 87421711769739) (lf 6715326495137909162008) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819325103) (lf 9150566945342316298294) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 9076545766473557393434) (lf 14967038111) (lf 14967038111)) (lf 3457325)) (node (node (lf 1315079681447600132) (lf 8855337958876459368472) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 181425459003467) (lf 1062934183112704026) (lf 181425459003467) (lf 181425459003467)) (node (lf 1639378441600868428) (lf 1098989367538040882) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3408241)) (node (node (lf 12819226767) (lf 8043708243428550230044) (lf 12819226767) (lf 12819226767)) (node (lf 185823237144659) (lf 6125012661583527231496) (lf 185823237144659) (lf 185823237144659)) (lf 140204444672215) (lf 954852741669879836)))) (node (node (node (node (lf 13745036271623) (lf 1116982328389730334) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879653521) (lf 8043555122140730982430) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785989) (lf 945830694041829384) (lf 121510330785989) (lf 121510330785989)) (lf 16711884985)) (node (node (lf 14295670941) (lf 1144024267454660680) (lf 14295670941) (lf 14295670941)) (node (lf 9150418326558640242840) (lf 8043681228427855724584) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14967070875) (lf 9076861011850404134926) (lf 14967070875) (lf 14967070875)) (lf 3490065)) (node (node (lf 14832345243) (lf 7822176175558769311768) (lf 14832345243) (lf 14832345243)) (node (lf 2105535) (lf 88520216551438) (lf 2105535) (lf 2105535)) (node (lf 2105567) (lf 7748380198661611896868) (lf 2105567) (lf 2105567)) (lf 3227973)) (node (node (lf 100066833784994) (lf 6641539521041959993372) (lf 100066833784994) (lf 100066833784994)) (node (lf 14027432133) (lf 882796790993436705) (lf 14027432133) (lf 14027432133)) (lf 17114456239) (lf 3391869))) (node (node (node (lf 1663115) (lf 783720904101576748) (lf 1663115) (lf 1663115)) (node (lf 12416622757) (lf 7896044219945569435678) (lf 12416622757) (lf 12416622757)) (node (lf 12618104422856315822162) (lf 9076861008551869251592) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 16980549821)) (node (node (lf 10256777044239291965446) (lf 1144046257687216240) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074925) (lf 7379508373079091216430) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 7748380190965030502422) (lf 14832853205) (lf 14832853205)) (lf 3326235)) (node (node (lf 87421577519247) (lf 7600842268271616311320) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459212463588810756) (lf 747686058359308302) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1876133) (lf 8707809048879858073636) (lf 1876133) (lf 1876133)) (lf 3457359)) (node (node (lf 11342749833) (lf 7379454319987958022172) (lf 11342749833) (lf 11342749833)) (node (lf 122609439694991) (lf 129751030005810) (lf 122609439694991) (lf 122609439694991)) (lf 68727597867093) (lf 783715955024183312))) (node (node (node (lf 1171471) (lf 963865988708352046) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 8043744273325080887326) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 738668407570071566) (lf 5973401673) (lf 5973401673)) (lf 1056893)) (node (node (lf 119307280507017) (lf 8043618164838932889616) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 7379535399074901999670) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 7231862351899992031258) (lf 6376054863) (lf 6376054863)) (lf 3326245)) (node (node (lf 1319065) (lf 7896026202248525037592) (lf 1319065) (lf 1319065)) (node (lf 1712329) (lf 747682203089248282) (lf 1712329) (lf 1712329)) (node (lf 16711753897) (lf 9076707902657212792870) (lf 16711753897) (lf 16711753897)) (lf 3375457)) (node (node (lf 15906218149) (lf 7379535384781250838556) (lf 15906218149) (lf 15906218149)) (node (lf 14027448525) (lf 7453124191697502322696) (lf 14027448525) (lf 14027448525)) (lf 1117027413064843444) (lf 963859940656201752))) (node (node (node (lf 1187857) (lf 963870386754863158) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 7379517376979811090472) (lf 3825639465) (lf 3825639465)) (node (lf 16711885001) (lf 945833992576712718) (lf 16711885001) (lf 16711885001)) (lf 3318163)) (node (node (lf 120407060603019) (lf 7600770210677578252312) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819292319) (lf 9372062982216054931510) (lf 12819292319) (lf 12819292319)) (node (lf 9371950412022486253726) (lf 7453367395972985421850) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3227955)) (node (node (lf 810742502202319010) (lf 7600977376260437671960) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 113263389532298) (lf 1107974029354909722) (lf 113263389532298) (lf 113263389532298)) (node (lf 139104396091621) (lf 1099008059235991602) (lf 139104396091621) (lf 139104396091621)) (lf 3506545)) (node (node (lf 3288719401) (lf 8855419025868775440412) (lf 3288719401) (lf 3288719401)) (node (lf 119861130461395) (lf 738665109035188232) (lf 119861130461395) (lf 119861130461395)) (lf 139654621749462) (lf 1116982328255512604))))) (node (node (node (node (node (lf 1327242) (lf 783715955963707422) (lf 1327242) (lf 1327242)) (node (lf 7583703085) (lf 6420223629252828135454) (lf 7583703085) (lf 7583703085)) (node (lf 48933972369477) (lf 9002749773083725561864) (lf 48933972369477) (lf 48933972369477)) (lf 66528440393785)) (node (node (lf 10035389090458612408328) (lf 900822190994817082) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 8120639513) (lf 9150404808059149271080) (lf 8120639513) (lf 8120639513)) (node (lf 51133398212635) (lf 7748515294555805351950) (lf 51133398212635) (lf 51133398212635)) (lf 3482023)) (node (node (lf 981886983952629915) (lf 9150296712871999160344) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516153) (lf 9150485882748046737466) (lf 516153) (lf 516153)) (node (lf 778273) (lf 7748542322750639390746) (lf 778273) (lf 778273)) (lf 3424565)) (node (node (lf 30239724216359) (lf 9298086838244058185752) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162635) (lf 90168610930724) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590605) (lf 9002920942854914785348) (lf 139104127590605) (lf 139104127590605)) (lf 3211639))) (node (node (node (lf 40133852274697) (lf 819747502097350696) (lf 40133852274697) (lf 40133852274697)) (node (lf 168228903354419) (lf 6862999530218191224862) (lf 168228903354419) (lf 168228903354419)) (node (lf 14564368581) (lf 7748515291257270468616) (lf 14564368581) (lf 14564368581)) (lf 17047716026)) (node (node (lf 14228553884) (lf 1135020366734786638) (lf 14228553884) (lf 14228553884)) (node (lf 4228341787) (lf 8043744278822639026216) (lf 4228341787) (lf 4228341787)) (node (lf 1810525) (lf 7453178242589612261398) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 17044242358287) (lf 9371702677753190219800) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 738678858701897736) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 909817289648783396) (lf 1777873) (lf 1777873)) (lf 3195211)) (node (node (lf 26940786647049) (lf 7822131141761518780444) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898132676) (lf 945847186716147745) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1974385) (lf 3539325))) (node (node (node (lf 13758603403) (lf 963864889196724268) (lf 13758603403) (lf 13758603403)) (node (lf 1499191) (lf 9371783745845017919518) (lf 1499191) (lf 1499191)) (node (lf 16577667287) (lf 7453160223793056235534) (lf 16577667287) (lf 16577667287)) (lf 14093889002893308837950)) (node (node (lf 117658348617879) (lf 5829873768000938803216) (lf 117658348617879) (lf 117658348617879)) (node (lf 8389107741) (lf 7896107279136445759534) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 1107967979624480790) (lf 16980353237) (lf 16980353237)) (lf 3490077)) (node (node (lf 8191075032088930599054) (lf 9297942723055982067736) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125358017413317) (lf 1107974028549603342) (lf 125358017413317) (lf 125358017413317)) (node (lf 16443547813) (lf 945847186716246054) (lf 16443547813) (lf 16443547813)) (lf 3277139)) (node (node (lf 19998818348) (lf 6862963500321660567580) (lf 19998818348) (lf 19998818348)) (node (lf 14966972559) (lf 945863684692525124) (lf 14966972559) (lf 14966972559)) (lf 1675407239156768820) (lf 1134996725959720976))) (node (node (node (lf 9961593105864873598982) (lf 819754099167117364) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 135802505322663) (lf 6641611585233067819048) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 9002749776382260445198) (lf 5973385241) (lf 5973385241)) (lf 2105593)) (node (node (lf 32437673631771) (lf 7379400274593406222360) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309039) (lf 9150485880549023481910) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 9076536759274302636058) (lf 8523603999) (lf 8523603999)) (lf 3195179)) (node (node (lf 29140078370853) (lf 7600896311467144855576) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502109321) (lf 909815645750247450) (lf 119310502109321) (lf 119310502109321)) (node (lf 136355549610152) (lf 9076861025044543668262) (lf 136355549610152) (lf 136355549610152)) (lf 3514795)) (node (node (lf 3288719375) (lf 9150422815860589019164) (lf 3288719375) (lf 3288719375)) (node (lf 16174948557) (lf 6051207670890045292552) (lf 16174948557) (lf 16174948557)) (lf 69827109511223) (lf 774708756574732316)))) (node (node (node (node (lf 1006706695) (lf 900809546275553310) (lf 1006706695) (lf 1006706695)) (node (lf 11879702701) (lf 7379454321087469649950) (lf 11879702701) (lf 11879702701)) (node (lf 64327672045637) (lf 7453232278088559411208) (lf 64327672045637) (lf 64327672045637)) (lf 13872528070710125068344)) (node (node (lf 114910844559503) (lf 1116994973108994106) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622839) (lf 7822257249148155150376) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287955625000986) (lf 8707773007988211138574) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211535)) (node (node (lf 1279055281669775386) (lf 6420223625954293252120) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 1056829) (lf 8855419042361449857082) (lf 1056829) (lf 1056829)) (node (lf 1056857) (lf 9002956948562189631514) (lf 1056857) (lf 1056857)) (lf 3408193)) (node (node (lf 3154436103) (lf 9150548914451132366872) (lf 3154436103) (lf 3154436103)) (node (lf 12249124504285802504266) (lf 1157536165915082788) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1135039063399366860) (lf 9003074065242245660740) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3408249))) (node (node (node (lf 110512261243017) (lf 927833893154439208) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339638579237) (lf 6863008537417445982238) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443416773) (lf 7748542312855034740744) (lf 16443416773) (lf 16443416773)) (lf 2072701)) (node (node (lf 47832447000599) (lf 1144030864524427348) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325083) (lf 9150395803058917769260) (lf 12819325083) (lf 12819325083)) (node (lf 6241869853) (lf 6125057705276382412822) (lf 6241869853) (lf 6241869853)) (lf 3473689)) (node (node (lf 52231030431771) (lf 7895981166252251250712) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105521) (lf 909815644542287880) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 7453367401470543560740) (lf 1712289) (lf 1712289)) (lf 3342667)) (node (node (lf 92919941079177) (lf 9150296715071022415900) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448523) (lf 1098969576328445985) (lf 14027448523) (lf 14027448523)) (lf 1974509) (lf 3441023))) (node (node (node (lf 13758734481) (lf 1144008874291871788) (lf 13758734481) (lf 13758734481)) (node (lf 65424767508503) (lf 7896107270340352737310) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134423) (lf 6051225688587089690638) (lf 14430134423) (lf 14430134423)) (lf 17114783935)) (node (node (lf 48929945346057) (lf 6862900443329807499280) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091067) (lf 7379517383576880857140) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 8707809041183276679190) (lf 16980353181) (lf 16980353181)) (lf 3473695)) (node (node (lf 1318945) (lf 7600869289869380583448) (lf 1318945) (lf 1318945)) (node (lf 14362984648) (lf 909815645481811990) (lf 14362984648) (lf 14362984648)) (node (lf 16175112393) (lf 7748515307749944885286) (lf 16175112393) (lf 16175112393)) (lf 3424597)) (node (node (lf 3288703013) (lf 7379481341585722294300) (lf 3288703013) (lf 3288703013)) (node (lf 7583965263) (lf 1157559258209747018) (lf 7583965263) (lf 7583965263)) (lf 139104933028021) (lf 756694357796782104))) (node (node (node (lf 113810124955787) (lf 963869287243235380) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974287310998) (lf 7379508369780556333096) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564384981) (lf 7453232281387094294542) (lf 14564384981) (lf 14564384981)) (lf 3195139)) (node (node (lf 1270046982769180699) (lf 6346391613663047041048) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341871) (lf 9371873831031705026614) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 7748380193164053757978) (lf 14967070879) (lf 14967070879)) (lf 3326251)) (node (node (lf 1315079681447624741) (lf 7822320290746845429784) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 50033081294923) (lf 1157540563290570778) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930605) (lf 1062957271447273522) (lf 68727060930605) (lf 68727060930605)) (lf 3309933)) (node (node (lf 11879702671) (lf 8043681221830785957916) (lf 11879702671) (lf 11879702671)) (node (lf 1728595) (lf 9002686722688942260232) (lf 1728595) (lf 1728595)) (lf 69826975031351) (lf 900809546141335580)))) (node (node (node (node (lf 2617368583) (lf 963859941058854942) (lf 2617368583) (lf 2617368583)) (node (lf 11879686313) (lf 9150341752166807830558) (lf 11879686313) (lf 11879686313)) (node (lf 119311307530437) (lf 9076545756577952743432) (lf 119311307530437) (lf 119311307530437)) (lf 16712114393)) (node (node (lf 12147990681) (lf 963880282359513160) (lf 12147990681) (lf 12147990681)) (node (lf 12416524441) (lf 7600959370658021179432) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066955) (lf 9002956941965119864846) (lf 122610245066955) (lf 122610245066955)) (lf 3408145)) (node (node (lf 1279072875734892573) (lf 7379454317788934766616) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1564857) (lf 9150539933640156676168) (lf 1564857) (lf 1564857)) (node (lf 1827037) (lf 9076897047244492931098) (lf 1827037) (lf 1827037)) (lf 3522881)) (node (node (lf 819750800968704162) (lf 6198817663272125448220) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 13758980293) (lf 1107975679092113444) (lf 13758980293) (lf 13758980293)) (node (lf 17114734799) (lf 9076897073632771997770) (lf 17114734799) (lf 17114734799)) (lf 3187075))) (node (node (node (lf 900812294652559497) (lf 1116985077504344104) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11363464596172608782372) (lf 7379535385880762466334) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 52232641470487) (lf 8707809033486695284744) (lf 52232641470487) (lf 52232641470487)) (lf 114852675792886373586534460)) (node (node (lf 10256632915856673923078) (lf 1135026963804553306) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4094124077) (lf 7896107278036934131756) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 9076536757075279380502) (lf 8389369933) (lf 8389369933)) (lf 3244315)) (node (node (lf 86441664369572614550798358) (lf 6862972505321892069400) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 46734412161093) (lf 725164211931660302) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941733) (lf 7748542328248197529636) (lf 1941733) (lf 1941733)) (lf 3539277)) (node (node (lf 12416524455) (lf 6641584557038233780252) (lf 12416524455) (lf 12416524455)) (node (lf 14966972619) (lf 107760797122610) (lf 14966972619) (lf 14966972619)) (lf 1974449) (lf 734172510832263184))) (node (node (node (lf 112161729937546) (lf 900815593925050414) (lf 112161729937546) (lf 112161729937546)) (node (lf 65424633258007) (lf 8043699237328807100446) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571222) (lf 8707556835206096961550) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114783967)) (node (node (lf 10330573028833030774792) (lf 8043555114444149587984) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12684992669) (lf 7822320306140008218676) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 9076897045045469675542) (lf 6376087631) (lf 6376087631)) (lf 3227941)) (node (node (lf 270353) (lf 7527091320773662916632) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 1107967980363235350) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 7748542329347709157414) (lf 16712081609) (lf 16712081609)) (lf 3391835)) (node (node (lf 11879686309) (lf 7379517370382741323804) (lf 11879686309) (lf 11879686309)) (node (lf 7583965257) (lf 6124958618387998687240) (lf 7583965257) (lf 7583965257)) (lf 134705544077493) (lf 900809545872900120))) (node (node (node (lf 927837190414786698) (lf 837769597188259894) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655861) (lf 8043591156435308150824) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 9076545759876487626766) (lf 14564368585) (lf 14564368585)) (lf 3260675)) (node (node (lf 102815008792731) (lf 6862900447727854010392) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 9150666024534118629430) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 882790193923768346) (lf 17114587343) (lf 17114587343)) (lf 3506477)) (node (node (lf 99517413531813) (lf 9150485864056349065240) (lf 99517413531813) (lf 99517413531813)) (node (lf 181425459019851) (lf 1157554856941944858) (lf 181425459019851) (lf 181425459019851)) (node (lf 1639378441600868396) (lf 1107996566926999602) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3441009)) (node (node (lf 855780697969049742) (lf 9298086840443081441308) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823505580115) (lf 7231817306008113594376) (lf 185823505580115) (lf 185823505580115)) (lf 140204444672183) (lf 963859940924637212)))) (node (node (node (node (lf 13745036271621) (lf 1134996726899245086) (lf 13745036271621) (lf 13745036271621)) (node (lf 16174686377) (lf 6862972508620426952734) (lf 16174686377) (lf 16174686377)) (node (lf 14832804051) (lf 1062924286098292744) (lf 14832804051) (lf 14832804051)) (lf 9445854497302812229816)) (node (node (lf 12080873624) (lf 1117004868713644108) (lf 12080873624) (lf 12080873624)) (node (lf 1531963) (lf 9150485872852442087464) (lf 1531963) (lf 1531963)) (node (lf 14698569931) (lf 9076897040647423164430) (lf 14698569931) (lf 14698569931)) (lf 3522833)) (node (node (lf 1548445) (lf 7895963151853741735960) (lf 1548445) (lf 1548445)) (node (lf 1548473) (lf 88521021857818) (lf 1548473) (lf 1548473)) (node (lf 1826977) (lf 8707610890496253411364) (lf 1826977) (lf 1826977)) (lf 3260741)) (node (node (lf 100067236438178) (lf 6862900449926877265948) (lf 100067236438178) (lf 100067236438178)) (node (lf 15906513101) (lf 882796797234806822) (lf 15906513101) (lf 15906513101)) (lf 17047617742) (lf 3416479))) (node (node (node (lf 10403045515) (lf 819749701120606252) (lf 10403045515) (lf 10403045515)) (node (lf 16443187381) (lf 8043618172535514284062) (lf 16443187381) (lf 16443187381)) (node (lf 103367511432038939215151126) (lf 6051207674188580175886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664527069)) (node (node (lf 118208171548823) (lf 1135043456478969976) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074909) (lf 8043618181331607306286) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 9002758787979561713686) (lf 14832853197) (lf 14832853197)) (lf 3375389)) (node (node (lf 105014032031895) (lf 7822203197156533583896) (lf 105014032031895) (lf 105014032031895)) (node (lf 1459212463857246212) (lf 882794047180668942) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16443613413) (lf 9076743930354720194596) (lf 16443613413) (lf 16443613413)) (lf 3539279)) (node (node (lf 12416524425) (lf 7600815248872875294748) (lf 12416524425) (lf 12416524425)) (node (lf 13893197967) (lf 134149076582450) (lf 13893197967) (lf 13893197967)) (lf 68727597867061) (lf 810737552788455440))) (node (node (node (lf 17043571204103) (lf 1080959579020197934) (lf 17043571204103) (lf 17043571204103)) (node (lf 101717107859607) (lf 8855419026968287068190) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 7231862345302922264590) (lf 8120901719) (lf 8120901719)) (lf 1056889)) (node (node (lf 119309428007063) (lf 5829873772398985314328) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228341815) (lf 8043618185729653817398) (lf 4228341815) (lf 4228341815)) (node (lf 8523604055) (lf 7453223280784909303834) (lf 8523604055) (lf 8523604055)) (lf 3211559)) (node (node (lf 1319057) (lf 8043600154838469885976) (lf 1319057) (lf 1319057)) (node (lf 14027399305) (lf 747686059164614682) (lf 14027399305) (lf 14027399305)) (node (lf 136355549839560) (lf 8707809049979369701414) (lf 136355549839560) (lf 136355549839560)) (lf 3408225)) (node (node (lf 15906349229) (lf 7527109337371195686940) (lf 15906349229) (lf 15906349229)) (node (lf 14027448521) (lf 7748272096877392019464) (lf 14027448521) (lf 14027448521)) (lf 1135041811574325428) (lf 1134996726496591896))) (node (node (node (lf 26939175854089) (lf 981884785264377910) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639449) (lf 7600878305864728363048) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 1062927584633176078) (lf 14564270233) (lf 14564270233)) (lf 3326211)) (node (node (lf 120409073885339) (lf 7822131139562495524888) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 9372080996614564446262) (lf 17114325175) (lf 17114325175)) (node (lf 778333) (lf 7748515301152875118618) (lf 778333) (lf 778333)) (lf 3277107)) (node (node (lf 1026915284316102818) (lf 7822347312344609701912) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 119860459298954) (lf 1107970179386490906) (lf 119860459298954) (lf 119860459298954)) (node (lf 132507057823917) (lf 1108015258624950322) (lf 132507057823917) (lf 132507057823917)) (lf 3539313)) (node (node (lf 3288719377) (lf 9150566931048665137180) (lf 3288719377) (lf 3288719377)) (node (lf 14363033811) (lf 7231862342004387381256) (lf 14363033811) (lf 14363033811)) (lf 139654621749430) (lf 1134996726765027356))))))
set_option maxRecDepth 524288 in
private def p24459 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8403e805d0016006c0cb805b00a600f45cd81610cda08f42a181829737043403e8053007a2e6c02d4bb98a8615241d34b9b821a049c07280a900ba37bc5dc80eb173636346f180a111f20d045dd81b111d9378e04d8de508ea0ffc28c852108fe12945284d8d863601740a383010a3213bc27c8de5128601944c14b9b81ca05146fd8def01ca2e6c05088f9068206c45dd4b9b82f209040ae8de5173614a46f3414582b205125dcc0a91bde090409380e500ba06645cc8dfb015237bc0b081790a6928c6054809b1bca11d41ff85190a4211fc2528349149e28dc5268a5105e60fc43a48a311ada095c6c64b9b8136379423a83ff0a32148423f84a50692293c5268a5107e2353a5ccc31b00ba051c17b83010a3213e46f2876b92ce019449b4199856206640a288f701c628da396ca0d052e23da33ec6c706261a2438a419982b2057447b4197832e0db40eb81db02c20964086812701ca02a4011801f00420174005801b1bc60664024867d047a027c14b828d030215240ce8bba8cfb02a4072810d1bc603ac0b08def02ee05ec3b5867d177637fc0ce467d869610ac04d8423124223b427784a48333065c1b681d703ba076c086812701ca02a4011801f004201f402e801b00aa19b46f7819902ee37fc3b5466d82c20c5c194823d028a027c0538297098a0604507854907ca0e9a0ccc07d021a01541c1801b00ba008400f80230152039409381db1bc603ac0cb81d703ba07340b08def02ee19b41ba872d0cfa1bb40cc81c6954324940718aa08ed71dac0a2833311da14a46f2476b82b20574476466d80fa043402a838301d609645cc82a906ea3524392872d0cda19f43b586ed0af2071c2d381e30ca616825ccc2a917362e64199419783ae076c0b08259021a049c07280a90046007c010805d0036378c6fe803d1bea37e40cb81ad0339065e6fc81611bde2ee40bb8197060237ea6fccdf91bde2ee40bb8dff85fa37ea6fec161000d2eee1548d428333078c0cc4bb985522eec5dc83329beb0aa46a24de39bc637d418b8329047a051404f82971419378e1588de3062e37bc0bb8dfb941e038c4764df9847a0a3404f4df785e60ac26facdef02ee24540718a8a9bdf027c6f780a69be7288407188f09be31dc43754def88f637926f6c38306e537ae1b98db19b6207226f4c53b0a69379e0d5833281c7057423f80e29bcb05740714de382b20bdc0a24bbf8f321c9a5dec3f7176f0dd43a8c7290e891bee05b86a30ce21bec115443782c21d4221ac437086a14525c3c53d0a691e0e3d587088ea3152429a47498c9a181239fc64d0b3d192e32d84e30c951ce632d864a8de31e7c36046e78cc216ac370c3130ef21dec389468f8cba19842bb467981e61ae433c872b06ed15d628a87550f561d72151c35b069d0966093801f000207a42ba82590546071437386710d1e1a8c03380b90b8f0ea4286c43306a913762a38534887b1eac3a842598aea049c21e80eb04b10eae3a485cb0cfa1e1212cc021003e07a43708259049a094c03f815700120eac26e81170d821a0c38783130cba19845c381dd177a071c2bb86e50a0b1e5c3b543ab8042007c0f486e104b20934086807f0102055c03e805b0706143408b86bf0d821a3434187390e1e0c4c28283aa8a1b0e0c0f486e104b2093427f850d06261c343468739075707a400081c70dce1bb4338867d0d1e1cb4033837507551376086807d0016002425c84bb0b8e1bc426e81c71b620dd2378c03d00aa0e5c1cd8d6e89bb35cc0ee8d26887b15d4010801f024e07a43708259049a097403f808102ae00040e286e70dd619c43b8868f0d461ae403380b901e6137425781170d7e1b0434686830e721d4438783ab06261234287843c8d4314f437845c7838e1b94336876b0af515d6010801f024e07a43708259049a094c086807f02ae01f400481cd0586378411b86a1022e1b0436286830d0e1c3c37a831303aa197432f866100b61cfc1c185750eda19d43c185c68e7f01f4005800900a600145db8b87177e1524378c24303051a86093801f000200840f486e104ba093412c86a101720b0c004815700fe020427f85090a1a12bc25a84b909760c4c386870f0e261a3434186870ea21bc43bc81d50b5610f42ba83f70ed61e5c3a046a1858600240ab807f039a07a4086808100fa000435086a30d4a19b433886750ed61b9c393869100ce072c075873f022e1b0436286830d0e1c3c37a831303aa197433085750706016a39fc4ff0a1a12e418983750e2e0eac345873e9bc31c1438386830d0a1c3c36183130a1a045a370c001032602dc37086a78ee21a9a6efcdb906ed37766ec81ca8ce719cc0014ddb83d2072a377cdb70d6d1a0634086ee9bb31bb433dc0030cfa19ea6ebc3771b62072a394c7890e51375600681748dd31ba40b886750dad1b7634086dc9ba70e5c1a54dd18daa1b926e7c71b0e8137361148dc507ed372e3ad87489b931dc43a34dc787f208ac6e2c7490eb61c026e1c2550455370637c86d58f2e1b526dfc233045136f63b886fe9b770dd46dcc0030e5236de3c486729b6b00340b84db39b560cea6d8c6ed1b5f1d6c3964dad87160dd26d5c7250e371e5c38d4da982e6369e00186d50f2e19aa6d2c039000d368e3c486e89b43113c20146df8f321b7a6cfc16303ed36761eb820b0b55) (q (ReplayFast.packedGroup 6 0x7c010807f0102055c35a8237021e27144e089b713720bac71042378012000436086c30d061a1438787070626272411b82510df5272653d82eb14d91ad635a87e5000d26fe34287908d6b0afc53b8a7914ea12bc22f867d82221454360879f0ebd10460ab84110cfa0afc08786c10d861a0c342870f0e0e0c4c11b825115120bbc534467d937e01944da441194ce0194538419782b202a46f284590a321484294847b08fe120423a8147029a0b7417b82fd06020c1420880f9012e19f435181970cb6197c58d41978d6a12a40cb8ad91bfe2b8a35acadb1bfe2b92351cb1715ae2b8432f8dfe8cfb2c1c32f8b0116062c14338c4a9032d104616e841115162a7c53e89bd0572197c13d85718cfa043a208c0a70822273c4eb89ed13e227742f5857102ee070c4e445719bea180c69a441186320c542b8810f0d821b0c36286830d0a1a1c3af874f0dea381c0bb82430ce212d420884150d6a1a8c0ea856b0386190456585bd15991a8e55b86a315711ad65818b070d47197c21a4671956a2c040e18ac48ae30c5418682b905862c045818b07156612d421d81770b76091212dc4a70986132448188ff032f135471440b782ae020403f8021003e049c0cb80b700ba02a40728317028a096c4768299120e002414888f3051623d432f830f0e5a0c7c158430f85be37fa12dc275001600240008293052e0a3414d89971416282450b809914261704232811f057a0ad450280ef00a21ad4508867109621a8c21d80b8823f197c11d87050d061c3c3c7831304b6182a05bc0b7024e007c00d80090016055c040807f0042008c07281971436382c46f88f911da027447f8e2311de38b447d811f0ae2379a08fce2d00360024005801f0046055c040807f0042039409381971436382c46f811f016e388c04e88ff11f612c44778001061e0adc16288f701de242417c86b5121619c435180b909be38a431189029c5b049c00f801b0012002c0ab808100fe008401180e5032e286c70588df0f9a3852715c55b0b41388e0938e18816f006c004800b02ae020403f8021003e008c0728127032e286c70588f90152047c47981991be6019447e831d11be23b471188ef0ab602dc4824e2988b60fc428a84111c4f1d7c712c79f0e991d9634487650a29066617a819911ed388e093801f003600240058157010201fc010802301ca065c50d8e0b11be38663e686f7808a001a0ccc2dd05f60c0c47a890b0cb637fa08fc127003e006c004800b02ae020403f8021004603940cb8a1b1c16237c08f82d302b623e447687cd00ba027447f873511de1bcc199821f120a06642b88e1511f515c625885710ded385602380068333006c00f80230152008447688df05a6002400588f9013a1cd447780e5056e0662379c6650cce19a44848907120a12cc16285bd08ca15bc20a81d50e9e1e4c379473585a6085c0bb80511bf215541a5411f824e007c00d80090016055c040807f0042008c07281971436382c46f811f1c2912de25b85730def07541c886f70ece1cd270ac15700fe007c09381970036002400580810042008c0728a1b1c1623cc70a88df02b623e447680a90666085c10f821111de24146f9806511fa02de05b815b0242386205bc661057a000426984f709e2242c48082ef1c4202dc35186710d6a070c0774e2184ee17bc70fc3130e7238763868e1b8f561ea270cc3df0a62385e23b80a49c2b002400086590cc61994333890b1212241c16085bf050208ec38286830e1e0c4c17282eb01de02dc35a8e138f321a8a708c6590cc61994333890b1212241c1778e0f85820a04706c5bf1c01382e07280a900ba05640a384f509f20d52704c93900ca25b2703c1c1033f058c0cf4e058bce17bc4c74e039bfa011c1a54dff856a09dc11283131bfe08da52ac94900ca2622524c93500ca2562474c93300ca253a471c8e300ca23a250dc0a900ba05746f284590a3214a423d847f090211d40a38a0f149e293452989a10cbe025c51485c1050207ac21d84b10966292452a82db06660b740288a1b057a380611d83131bff1c143cf870e8877197c20a874d0d061d7c3c785150876182a0f5c2170422286c6f982bd04761c14341870f03d60c4a6fdc3f701e61d1435bc7890d6d37e65c58b89066537d629d83489bcf156c4824bbf977e1a8a6f1c55d120d37860ae8de50a520cca5ccc7930e0d28c602480068cf305dc12cc2d10489065e086812701ca02a400f802100fe055c02e8009032e0c5c18f814505621cb412c88ed0cdb0a4404f4259857209d41498297051a2824505822505be378411b4197832e0964086812701ca02a4011801f004201f402e800b0012006c336805b00a6001401e8de7062a28c4050809f048a10bc2128d251a5e34c4154848d173223dc33c82f500ca37ca518c31b062a043407280a91bca146423d8147014e378c12280eb0a7228c26f3c10d01ca05146f380a111f213141a083e517360e9a6f3c0e5028a04346f2847b08fe029c6f180eb03320b2451b466d81ca0174336831506320c6c0f08de70142027c122853f085e34646f7c1630a69379e6f2851908f611fc0a380a7101e09146c6c53f0a6919b60a2866d013e23b43e682d1042e07845cdc5370a6919b60ae8de50a5211ec23f80a7141e08f616882170665065e12c810d024e03940548023003e) (ReplayFast.packedGroup 6 0x2b9a208c2fb082119f62b8867d0d46197c58c80b315cd1b0e16682f51bc11a8e6ff86a3056a2b9c2e08e008cfb2b740598b028ae32b3c0598ad88287055c0a18ac5158e2af456585c10502197c21d867109622b24560824b86f204640f5c3ff094906ee0548de508ea120404c809701c604345278a4d143628a452985c102360a0432f81eb0ce2378452882dd01fe28dc15a8e00828b0514193831704ea03d405b801f004201fc0ab805d0376092c47687cf11c201840988063121e246c3048571057e244414486c28c13196c2ce8926849709d402e8293051a0a6c1258435064e0c5c3614435864e0c5c6cf42e7863e0c5c158424b82ae0b9c030813114ce26d41258a6a85cf265c5048a171416281c15f865f05ce15c2125c2bf0cbe15c20eac06500c623c20ddc145052e19b20a2c0f5016e02a4011801f004202040ab801b028a06ec48b8a0f137a3794099845908f6120454c8a9f096a197c33e41bb828a03d405b80a9003e008403f808102ae01f400580090036038c4768061026204cc031890f123602a407188ed0152038c3e781d5049e06ea0eac2fb122602cc1a6891e837702a407188e1013e065c48a82b9021e1b0436286830d0e1c3c3af86f50152038c47087cf013e065c48a82b907be0284003803d03aa083c1258049037610bc48c86590cce2de425c83131246182428a41d5921a016c0ea8341098a15ac1d341bb841e092c16880490666108c48c8b6b163e12e41a68435123d065e16482b0828b008c00f81450376065c3eb824f8076001a0cbc24f0376006c01d819691cf13ac29841978632065a3b5c76b0e11093e12781bb028a01f4005800911ce028249ec4e90a6124d610881969257147428f833291d3155429a48e7807626dc02a821702ee0b441a08df88ed701940318df28d6b0c0c17a82fb0d691c2647e806112791a36387831284972d9466e8b63049506ee0a280f5016e008c00f807f02ae06ec16e868d11f2018449c830305ea0bec384468d849e06ec0a280b700fa002c004868d0ed51ea61e085308d1b0f7c0508477063a0c6c3468cdd02ee090c1a6805b098a10c4298878d89d6100a3b5c145049e06ec05b800b0012028423b831d063601f43468cdd02ee090c02d83e5098a14c4218844b06a91a3621783410cf2016a127c145013d08f605989588377051407a80b70046007c03f815700ba00240dd88f911ce0184098813300c624e44b6809f049e24ac0bb8b5b0479093e10882c3021e1afc360868d0d061ea438781f7032a16744aa897b0cb61ce412783128377051405b800b001206ec04f435987be0d6429841bb80fa06ec050427b91ea018449a41bb837609ec5ad41bb847a06ec02d427b96ca05dc1a0805a83770d0466e8b63048206ec199423d82ee2d6411e424b83b60cca0cbc9b9000d051600d80a91bca11d423f83528287050c03280631441050e5258061158504466fa8cdc81eb02dc054801f004201fc040815700ba002c0048159032e050c13a8317028a053426984ef09ea13e427d811101ee03d412589271242247c48a865b05ca09ec1478289124624442f286fb856a387a323ce1d062509ee493865b123e19c448e8913061e0274488424b864e0c5c02e829105160a644ca824b1b3e001a125c15711d22924187876a822302a402e8159062e053427d84f509de134c0ab866d0221050e0cb81590152007c010805d0df60c0412581430f9e243c032891b09f2051c07a80068287092c37d830506020bf417b831d05ba065c0ac80a90046007c03f808102ae01740058009028613e40a380f91c5625ec4b289550d6a25cc32d84d9023a25d4298845912e225dc2f3827b0c8e1ea4346870d0f1a0c4c30582b70b7619e4495497188f211cc4b7867112e125d626c865b07c225d432489c58f521a343b985aa8287092c37d830506020bf417b8197016e008c00f807f02ae002c0048a491c1229543b5865b061e23a44e284f5028615747028603013a27266828ce702f2380a4e2c24b02b202a402e8119028d26e60b081630381238e08e853084971bec18282fd05ee0b740cb80b7003e008403f815711c6238449389150496244a471c6fb060a0bf417b831d05ba065c0ac80b70152008c00f807f02ae017438488e309f226e40a348e3860a0c0417e82f705ba238a384c8e712f625944aa824b8cb60ae408786bf0d821a3434187090e1e0c4c12582aa937326e44e0c477014126e61ef85310076042425e80a091c7055c5248e0914aa1dac471865b0572043c36086830e1e0c4c13d855d130a01944a246b58d6a25ea37dc0a900ba051408c80a900ba05640a684fb09ea13bc2698197016e007c010808102ae1bec088c8e1124e248448f865b095e044435f86c10d1a1a0c3aa875f086a123a37dc0a90df601f402e814502b2053428e823d136f00ec02949958cb6197c4ca47078d161da237dc197013d1ad632d823688230654135423792aa25341878964832f056409280b70152008c010807f0102055c02e800b0012006c0cb8275062e0c9c1498297051a0a6c0a2814d09a613bc27a84f909f61ad411b80f70132104437d830f150a2a0c3388a808df72a445498671151d104653b8a730ce229d211bc0210d6a02dc03f805d0012104437d823702111bee00286c3833a07da35ac65b0cbe2aaa11bc29f016e))) (q (ReplayFast.packedGroup 6 0x3f614580e303aa09ec38480fd00c202cc49c834d128103f607181d50e120a2c13d829905220cac13a815711f223cc483865f01fa23fc23285c1023e0af4477811108e2240421d84b104b504461ef834d08222404338890281fb075438483df051609ec14c832b02b6132423b8531069a13dc480890b0c0617bc08c87cd0522341467383431c32060a071c15705260a5c146829b01fa04cc031811114de29f454f865f061e038c545411185360a3414b8293065609d423f809902220f7c208811b069a29d45548aa5154e197c23285c109521cd208dc0b3150a29b45408a87095211942e0843a82232a8c5388a7f0cbe0c3c0718a8c81fb0a6c1468297052628245058a170cbe0c3c39680e382320b9a03ec14501ea02dc0548023003e008403f808102ae01f400580090036044407188ed122e0184098813300c6243c48d811b01fa196433286671542248c04e86c3123903f616987cf02b6182404e891d028614642908471123e02cc338891312420bec199820f01fa07ac1bd837900ad046e05489110236196433286671542383c491411b9222245c1ef87cf02b6182408d891d0286116428c852108e211f448f89230ce20a042e08921087612cc258892512320de41ac83a702f3161c29a4143923a0f7c208834d124219c448f411b922e11dc48b83df0f9e056c05484c90a6213c448f80b312260bec08d8333041e05f408c835b19b9046e3e7891705660b5c16d817d121a2a8425b89190682046c66e40e38152055c6f280e3012e026422c85190a42120423a8a0f14de2a6454f8a9b00c6170432f82810ce22a5c21d8a9d0962092c54a4111828a03d405b8023003e008403f808102ae017400580090036050c0cc88f900c204c40998939047a05e408840fd81fa001a0bcc6590cca199c4bc8977013a1b0c4b7411185a608440ad833305f6255404e8119022205e41a48cf70362094c675423d8422056c4a686b5047a0ccc32c86650cce25e47078976847b1ad410882cd05b625e432e864b046d066600d80090016020403f8021003e008c07a81450286056c05b80a902ae066416986a3026204cc11e84590a321484294847108fa11dc33a821106660c0c17d870f0de625744c98e0511e21a944c646f386060bec4ca86a511f519d603080a902ae1dac3e88941128a24fc32f86710dea250a11ec063026604c40ab805d0de608f432c86650cce027433a834d130a261c4bf86c388ca239a33ac6750cce198c30188e112ba264c70286c291c3199c33180b312c625842f288e08e1f256c059898a847b0844169815b06660c0c17d855d132a08f41a6898912b226142f3809d12fe11944788983098613a429883e50e1e25f211ec2d302b60844199830305f615744ca823d07be104404e88fb12ba263c4c9898b131a119470288f091f702cc4ad867112bd1bce09980610152055c3b5834d1282027449f845b0de619643328667128e2514473c5bd09661cd628a8e2708291bce1ef8411128619c432f855d12891a8e0ab805d0de61a8c28c852108e211f423b8901120e23fc32f867112061a9608c81eb007a24d2351c67511ea1cd447e834d1202157448385eb0d4a1a8c48047358cea23d439a86590cc6199c334890b120e241427182eb0bce271439c47358cea23d410882d302b60ccc16e83031216138c473855d120e179c04e88ff08ca1cd44788903098624f2478c65b09521bea473c2d302b608441998303121619d447a89010bde1574301809d11c304644e4473589c6196c1f288fb0e1f12c437dc5150e72386c3ae46f38f9a055c3b586f30a321484238847d08ee240448388ff0cbe19c448186f5800e03f41bd81ea8de70f7c1a689010aba241c32f809d11fe19c44818411063a1bcc39a88ee8d4b198c30186c28d47241c32f83df0822240c338809d11fd10460ad86a48333006c004800b010201fc010801f004603d40a2814303321a8c208423d930219d411e46c382322e02352c4c311cd1a8e10889b911d119d617d86a28823018405481570ed61f44499841108b211c423e84771282251449f82810b8210ec2588e15127510461ef8061026604c40ab855d128a197c140834d128202cc13d8675082219944a382c11c1910460ad84110a6119d626184c9128619c449f44118502197c27b89490bca15c449b867d042e104449445718502197c37d41bb8cc619a42d0419980360024005808100fe008400f802301ea05140a180b702ae017447981bb03c608440cc86a311ea378c0a2815b01ea007c03f81570012000432f8281061e15c447b8067059a1a4419986750cca1a9448480b9058216fc22f811e8d470844325c19503ed15c6140865f02b60c3c47b82cd0666198c332890b12120bac2f382c10c8e192a0ddc0a902ae1dac6f98e170375096e02888fa8377056c4798e110aba241c32f83df069a24040dd857104b614c22b8c2810cbe134c27b890b0bca0bbc2b8867d0df623da33ec15b059a0bcc199457185de0a0432f821711de104615e8e1e837723cc0ad8e110aba241c32f828107be240422f81bb11fe170421d8671094e239c48141bb920e23d448085eb07be1f340ad84c90a6213dc301811919ce34146fe8343008a060a0a1c0a902ae379407180970132116428c8521090211d40dd80610262050c10886c3082215c433e82770502) (q (ReplayFast.packedGroup 6 0x6020bec16102f9060e0b08182828f05640a3414b82b2052a34dc15f0d351bd611586c303911bce317862a80a30e3402846ef8b4e0ea42d1405187060e1c1c580510dc70c4c28a87070e2d01465ce8051175d0aae18982ab0f061c32369c70d06251b2618987190e2d1b1e11581cb0d8737c437f46c1878a0d5235ac6290c5e15dc2d385a081f704f407d46b3811201ca358c247045519de33b80028d271d6c34946ad8ada2baa352c7710f151a8e031806514451a7e09380150d23019c0018db70d211a76013820506f5174e2e985348d370fb411080948d2f0f9425f85308b5719842d5468b82ba02fc0a646898cca0a542e7861e8d0f0b1c31a468588e213c41ef853087230cdc1e983908d07054c15c80eb022519d623080ad01a5045e0ab84b9022d0b0e0a982c3022d19c632e84b30b8618da077c0030dde03ba142c28708da145414280d2887719a4333835b0875045608a833c872f0e5c01e80548cb31d9c34e464b8a7214d2304c44f018d16b63d285878ece1b1a2b4c569140627ac07689b28ad315a452380e9162915c634586d28ad303ac0738a6488271a143a784128a5b15241a44529858e12ec291c153022d14760aa84bb065512de3c986ac88d31c44189443b8a76157a1bdc15501ae021c1acc6ad0f261a621a1c7670d610cc6020800686570b1c08b42e78a2a0a1635687930ec109ee343869a84b71eac364423d8f321e1a11cc6670cc60cac18e826b04da11542fe423781b20322028c42f00a1081e2df82c10472183c382879f0f1d05ee1b4834682ef0cfc08dc11b02e5050e345869e826b0cec08ac11b02e1042e34387788047198c3348af900462ba41eb866715fa199457f8143156215bc32c82070b5a1de434387630e261ddc34286ad0eea1a0c360823d02162f442df8ad3022a258c1438155046e11a404e80d3026a276a0a1c6630cce2bf4011810b0cca2bfc1978325028616fc56981e10cd2199c0bd81770ad1092e34586e28287198c08a8963047a19a457c810b0cca2bfc5e8856d15da050c331811512c6008c5748027009e236a08ac2370cc6199c57e825b0496026c04c8ad313b60a0408a424b846e198c3338afd0cca092c57f425b847a08dc331866915f2199c57e810b0cca2bfc558856f17a2092e2df809b15a508f633486670046092a0a1c6630cd22be43338afd00462ba423483d70cb20a1c30787910d0a04540aa869913b6012c46d820d010d0456331866915f2199c57e802315d211a43328aff0cb2050c08a856d11b6013c5764237804637d4332866315fe2bcc3348af900462ba408588850a5a148c11e823715d9092e29c855e847b15b419b8bc880a315141a5402384f6198c3348af90cca2bfc11e8aed0ada014400d810b0a5a0cc4197803b0072008c5bb8095168a28d446d812700c62d4c577834d019508f60858663110a14b4291824b0cc6199c57e823d15120a14085866515fe221432c852d0a462bcc2de84650966183c3c786830e9a105419a8236847b08f4085825b17a2155417386670cca1762187c00b06750b9e085852d0a460d041d3803d04f7198c442800684b7042c331866715fa199457f88850a5a148c2de8af304970d0411bc3a703ab00f400341158cca198c57f82c7097619a457c83db041a055c3338afd0cb20cc4307878f0f221a0c34286c10d321d8408a80830a2a0394096805d004628d209ac0a90cca198c57f86590a3a0cc418e84bb058e145408a8313026a03940a48a3480a3198c3348af90cca2bfc0ea856f0ada2ac4576804f00a2236c4ed8157041a12ec16382370d2e1a0c3608116847b198c3348af90cca2bfc2b68aed0ade2ac44428a30846f013c46d81ad82ae06b20eac10b06c62cc20d6c3db010d042e29b810a8333054c25d82c70c6e1e9434486c7022d051610683db0b59050e16384bb0c1e18dc3c781338f3e1e72098c5bd08ca12cc30784131c4a1e3a08fc00d067e1c8c36e817482371b6c088c75b0e41042e33188850a6903f634586b281f700fc08540f587f2038e00187470ee219da05bc6690cc6167a040c44f06a901fe33184f70a6101f603e82bb056e273203ec9c7058a27a2011c31d0a3a052a010c023003e008403f808102ae002c00480b701ea051403e82750656038c07e88ed122e1f3c03081310266018c487891b0c1203ec48e814308b211c423e891f124602cc48982891222170421d84b11c2a246207dc3df0f9e0cac0ad84c908ee14c427b84f1124e247c0598913051e0a2449189110bca15c448a80fb063e37da07ec0e302ae0174148828b053203f421a811b026204cc031811f12ee197c0888236823f10d414c828b052209d40cc81d5047a0d34387895d12a2263c23285c1023e0af4160892f13220a644c7828b12ba0c9c18f831703ee06b42ce81e10c06264c02885890bce0d2c69a423d886a0a64145829104ea253c4ac898512fe11942e0811f057a1bdc49641d5886602cc387894b12c211942e0843b096238544ab4199886a0a641458291033207541a6895d12a2263c32f830f022225a20eac43505320a2c148894f12b2261432f830f0222259a0ccc477099210d414c828b05220cac0ad80b312b2252c4b083df0a6213dc4b185e50ae204444a9411b85320a2c148815711e623d4483865f061e1cb402e843502230b9c07dc0fb000d) (ReplayFast.packedGroup 6 0x74c2f485e100a20d441a9874d07520ec41e0823901f607246f586ed0dd60e2c6e58dbd17462e7c6a183f51b7e08a412b84051aa608b465d85390bbe112431d853081f70a7c2048ba3173e350c675825701f508e60e985e9047207246f586eb071636f41158d428473074c2f483ef053e102467582390152115c237847502320282204c1d307160034377837312221b5c38e872502ea05c419f8505056a102c20485790af6199c150c63302661dd211ccba3173e33ac07dccbb089214c424a873c80a3074c2f4835706c623644888c0d00a21bb46e5867b0e5a0fe4008800f19d6120c65d8c6d007e04f4067c119020901460e985e906ae0d8c46c89111a8630345d0836106ba07240e382e1177633ac15080fb1976095c008876d0cf619cc33b8901045e08cc36d86ef1b92033c0b883f903fa122402840fb853e350c11c822502ea1b6c6e5867b07f2003c24180fb18d908e66a18b9f17461db41198d530a7214d4002823908a614c424a86ac8473001443e8355078208e2488c38b122117a629d835b087637a41a883530e9a00141d483b107820d241a3846f098a0e0c2988deb02b605645af829f0205008e21c85e10be217a42f6802292270e2c006891186761bbc38e48ef97f634641c5830f1b560dca46cc00d00123032011c43306aa0f141a9835b06c60d5c01186208f3b08cc11347838aae1682310cbfb1a32316c005800f061e15b638d8002804710cc1aa83c107520d4c1ad836106ba008c37686eb022236bc6de83770f3a120c2468d4319d608ac01d829f0d59008e0e9843306aa0f141e083530ad607240e380230ada188429a878311b20c5418c865311c3078442748d9829609b43c2c28d018d1e0e1aa83c50782221447080ca8c43078c1aa83c507820d4c1b1835d0aa6153c2d0865302961884065456d99720aa4651402383a6072414f83c507820ea41ad836306c20d742b5856d0a6a001401182390d5a12543c2884f0f06189a3c2c6630f091ab6316862b0212198c46c4239847223bc24a84110d5a14c2477c62d02121ddc0ad807e8047001401188850f0a18ac08488d982b6133c2984785892a104403f86ad82b2040a2b6c1d3038e078c0e4829f0ad6154c29c854f0b42198c32986210ada04446d783770f3a120c1f88b9f0c562bc426385308c430b841368327063e09d4144828d012a0784557893111b22aec15a815503fe23ba2b6c56b06da2bdc2b684950c420e9c3568afa8adb1e143b7890b15ea0e2c2b683f10b8a354a487c1d302e924360f481c6921707242bd829f0de51d4e6e58daf091a0dd41fb8383080a1d4a484c257044d241e0d0819c82fb06bc0be4905801e19fa480c0bb0d4e19da47fc00f0cf523f612b88fb8cf61c0411348f9821616aa47ac2ad055e0cca478c481014923be1ed86e691db19442cf41ab83da06ac0cd48e78e121be2470c65302950c3e1c5830e91b72f9c0058cb08f5700240b8479f848e067a3cec38b001a0cfc1f883748ebf12343af87610f331cb43c5c5c706ed1d461d483548e9b12341a88353075210cc3a1c3770ea21cb235ac2a90f0217c437a468f891a1d32103c38b0f161da2100c0090002074c3a187450e82384c11e8da30e521c3436a81c9038e1a3c14f81e305c2067c0cd86b5048e068432180bd017605bc2f9815104fe11b406b82b5040e12dc2bb820108d11d7e3a287411b461b543af475b8eb605c23cbc3510e8a0ea439483768f27004433d479183e6066a3c7c38b0ed200343c5c6ef07521c743c4c35106ae0cea3c3c3c506a11bbe6d187290e1a071c1b9857903c61bba3c1c2d90c811de60cf819d03c606843bc4781891a1cb415487451b8e368c12381cb03c6067a3bdc35707520d423bcc6e9038d1dde31d862a8d4b168c2cf81e30c86071c2f986a50dd51dc6119876d844e37040ba476b85260cca3b4c1d3071600343b083728ecf0aa437a47638e3a1c342bd47618e4a1cbc36a86810ebf05c43aec1c70eb706840f1819a8eaf0aa411481c90eab08b40e681828ea715241a5474f82c2093a3a6cbb70e591d1e1fa8dcf067d13760b084dc8e7b00ec08c81088e671234154837704561c0c39746b58d6a169424183a906ed1cb624683f88e430464053470b8b52042c383469d87b21a72142c1550509081e32e820682631974098467582aa19d21c8c4b107211a1e32e86868657054c195460f8cbe183a306c65f0c19044e0a98112821f054c08746498cb61922322c65b0c89182e32f860a8c631974318408782ae021a041c1570105035e0aa80d681a7055406940d182aa034206ac15501a918ce32e86328c6f197431b46358cba18d22d4c6610b511b463b386d08cff1c2c33f47038e161c0a35ec70b0d791aee3ad86ba8e331dec39e47178ef61cca38ac7930ea51c4e3c9874e8e231e7c3ab470f8f561d5235cc7710d711c363c4876c8e131e5c3c045158ed21452383c7630a291c163b085148dff1d7c28a46f78eba1452189c715062519ae3898312800719ac001467f8cfe000a337c66f000504de0a881368273054409c408582ae021209dc15102751a2e27a868a8ce30b043384683895e1a0a0a2c661028919e61488678812b057c04a414d82b205320a4c1590291199e3308d9c8337058c0cd46418cca19020cec1630339187e333861e82ff05840bf418182c2)))) (q (q (ReplayFast.packedGroup 6 0x1d441bb41a783a600240b881a702ea01440f681630a6a153c1b0864b0a7615ac201843308960d3405b86a5082e08d42df857b0aee0e341c385ab0efa161c29189130992131c4fb836f1401244e298832302b6078432089cc882f2f2c20b4911965a2cac11f84030896107c298490b86c606e41a8835303360674221859b0ace1e3e147861e8ec3074c0b185350a76192c0b787610f1e074c00487790542058c29a83610aaa066c0f8840107fe113c1a680b7047e0ca4137476183a6058c29a853b0c9605bc3b0878f86a20ea41bb876b890610023b0c2a102c614d429d835706c2081c5968b2b047e1002150c3b106ba0d420b7c7250e5e1d8436a8681001a00240e381e3033606840dc816f185608cc60c427384ae08aa103c1d3122507b60288023040e008c0f68d3107161784150837307520d441b1827318061c6c005830f03e6318c0078002861f066c2ad85a285431c94394871b061e07cc63182730ed60a84601476b837200d406c89148543002c150430f8e4a1c6c394819b0372300c005830f06ae0d441e28c630543003c339427386ae0d8c3b541ed80462e445c981ec840f1784139878f0b76074c150820703a61de412387711ad90a8600680090542309c1a989150892246a3c7c27303a6058c325878f1b1507b60f6813c84e7058c6f4427184e60c5c13847a98552370a3b5c30f180501462a5805087af14ec11cc35b068d014602880231a3a0f5c11c8d188ebf101420ec56d067d08e61c5841d06e60ea41a8808106c608e46578bfb0e46002c008867e883b2e0c5c287250e3608e41a8835307620f04221823f082f10ec29843d7804634745c18b850a760d6c1a48351083a105c1d887a880a3008c028854b001a0e2c35a875f03a6071c0e4800d071624441ab835106a60ea41d8844306e61c9428283d71216053c590823e8ebf074c0e381c9001a0e2c5d383d712221c9431046b58dda04446d7833b0c431dec1b9449984aa2faa210c5630abe0a6430f43fd837e187a156c1e1100908fe24984990a6101460288023047e110c225844f055a1bb46d7854b07fa32ec5cf8ba308420d441d483b106ee14c4241843b883e1002210c3630eda30321fec53b06b60d441d48ded068d0ab60e9856b0392152c14f844b08860ff41a883b108422e7c5d182ac8843112c221843b1bea0fec20e84210c561904191853087fb112c221834d06ba0d6c05b8b9f055b14c4249862b098e1002150c35b06c6309a11fc54b1a9e2ea45d581ed86b60d4427883b10c4101460e9802306aa0d4c1ef813d06c20d8c1e281ed0dda152c636805111fe30320f6c1c9038e0a7c1e083c503da152c5cf8ba30a62124c1fe84c70c5507b66a781e9190d06ce0458052823308fc2ee40c18076046439e81050142029c15682af02b21daa011c023036607b4150868f0182058c35a892100451bbe38d833a8d6b192c672840b0be30fd43a287410e521c6c1b9877b067108062b6833a836706cc06082010045097e0db825f03390a8601180c103660e2c100c1ed124233743c08d2483db008c0f68433036603041aa835307520d5c1b183730e4a1c6c2f882010e6634941878bfc840310cc1aa83a906e61c9438d835306c60d5c4908cdd061e2fca0f6c023018206cc1c5843306aa0ea4692892119ba17c439941b386b604f41a883a903660dcc3958dc906b610cc1fa84051be906ce1ad853b07060d1a07dc1ed0366066a060c02301f61ad40e985e1040203043b08375090a074c3b0837307521de412386ef0dae05c40ba81a10336078c0e386e50a0a15e42bd85a704160f3c16086a50b5616fc15040c1801a0024060868f02c60fbc48a891e84030e2c01180fb0d6a074c100875f123924860b1824e923f093c5fb491d8ef2091c0b1864b049e340c3b88cf691c704140ad88e2923706e41b1819b033a0d442cd825f0c3e159a100c38b07de178400480c1040224560dc836306a20d4c01a83c108ea115a100c0090716058c5f6824f17ee1e04100872c8183058c48a891b03720d8c0ce80c10069246e0b1824f17ee1e0460c491586aa0d4c1d48363049e2fdc3a1c48d0e851ad621981d306aa0ea43b486b48d271a4c37646b58be210cc1aa835307520f141b186b50ec20ddc241816311d2066c0f1859d038e1bb4375867b1b7a24541158919853e18b248acc19001e31e235ac1630012093c5fb86b518310da61b48df481f7245407d491781c60fd207dc53b03a603ea48ac43302790f5e170800d0daa1c6c282817502e20cec2bc82b504fa07f41eb86e691df0d541a983a906ae36cc1b947ab8d02071a3c9c35b06a11dd60d287aa8edb00243c946ad838608aa011c54b004517a6368831288131c64383413d86b60d4a028c36306b62362011c0230ad60db42f08051170a2e0c2f481cd027a0d441a9874d07520ec41e083c519b200ec3108d1907160dcc39581191b92016420483a70e7a041426282af0d160282310c53b1bea0d1c23784c50a6104f61f7835706c20d8c1ad8bfb11de346418783a907161c7438f83550e5237241ba872d0906336401d8119020a18840a0813d08ad17a601180510bd234641c586ef0e3a1d1411c835107520dcc392872f0a0a1a04204890a892b11cc30f440989060fe211cc35706c60c3c5fd40fb86b637d41a3840507060fd4377874480a3) (q (ReplayFast.packedGroup 6 0x29d638a843e94e7057c0ac88cf041a2902538c15902b6290c07489e692f305640ad897891cb05640ad815d11ca03a447b49ff93fe039c5304a6f81ce12ec531490382b2056c0ae890301ce23aa536c08504f619aa2f4c0ab04f217a409d497992f22912535c1db0a612556196832302b6057c4aa4777897e1dda504c35106aa0d5c2198a0894d30d8c3a64a67806a0252532c1d3039129561a983df06a9294e6e88174949f0dfc1ee8380949b18e43154a4b82be056c02a432f8652056418d815d018a0cbc063493f82c2057c0ad8323065a24fc4aa4a498872371a523c15f02b201d251ac15f02b20eec03a4a29834a04d2304c15902ba1822510c6110bb5287625b84689407139c1788138836b0b1c3194037836a280c01b4a1b85220a240ce418383ba060a4b7c4bd09d225ba50cc36306a1285e01a803108e20fac2984a13841a0f6c2d54359850e11b406a83590109284603082ed0275283e1c283890e09282e27d814c83b711dc237835283af075c0ed833294130fd4503cdcf0679281602083bb06f90996132819e929306bc29e8417030225240ddc19d05f60a240dd4a03851a06724fbc30509f6052a4f9c35106aa27a627489e8927713d449d4941928218ca4f8c6bd0e5d27b60f9819e93d7131429849e988e21a5a4edc4f50299275e27c84fb0b49273e10b82cb066527360d885649393057c0ae81af0061271638d8964937b057c0ac8072936b13d40a349b389e214c24ccc64d0bf9264e1c58372822b003408a49918b3e01b42d0498f8bf21e3a4c6c46f07f6115a2d6c4bb026618d2061c1130b5a18d201fc07900ee13d406182fd007e05224c5c47108fe03224c4c64b0c81261e22a8354930b14cc2b0498387460d1a4c0c5af13020c0c2cf49818b5e168a4bfc5210242107c05380a1052637924bec5af0b25246e01e839906f906ee0dd891a82df06ec0b740c183760302471c1bb11c5081e0dd8206847f06ec11f48f5837623d234bc1bb0d2d1a160dd8684882306ec208467d837619f2298c1bb0a610cce0dd83328cc7074c33143f988660fe24bdc32514c525e607489e892ef1c0c114411b801a046c19e46fb89ce0bc437d497585e219224b9c9f314ae039c5844971933228740758a1892df0fec252496d80c601841c349698c4a04043134089811200ca498c7a50b0e044a187c1e3061d19a61aa871d075224c2332c1e3070d198e0048778863b094c11341bb863a06ea197c45504d90c9658980e714010c7633186650c4e255c33186650c4a120c14f86690b42078c2cf83a9064a0c740e586ed0a7614e429e832f09420ac24b3c48d07ed2596006833a92c7102c19e49619b7a089a4afcdb106e92576386857892b700346ec49598a66001a4abc53303a925560f08052837737bc0dd4953826e15c428a494f801a0cfa4a6c29f1bad25260d7817e826b003409a49479b9e0fd22b3c00d1b650e1e1c38372865f36bc1bb8b8f179e2f145e6800d0acd06ee0dd86690cc60cbc18e81f7078a167a4a2c71b0679019e09380668acf372c088840b067a159c1f9494382c2150c29a494182661bfa49fc03d07360df249ec07112770c040a549398942100249bc3570ac524d617d8933851a09b21fccdcb07f11e7e0f1879e92631ca41b9492f86ae0d4a496c03918a124a6099868c8ed70e2c19f8375080a1daa493c247033924966ec81c892470bdc1584921880a0ffa48fc4a10805247600a823c92370b44107833292272dbc5b58332922337640e347ab8816172a34fc15d0a4a056c2958431014117c634f871d0e520dcc1d485f106a91da6001871b00a11d860de81808aeb15d424747578c8e19223a9c5a3044201da3a8c40509060fda393c7530d631bb438087568d4b17cc011469f86720d5c1a985f1886617c2321c48d07ee181e3a2874b1b461c0c3ab45f38a7a15422dfc3f50acf0d5c21983528aa3058429a44178362066a1c3c7ab0e5d0c3e358819e83db0aa436341b780162fea0b7c44f01020d4c1ef85be816f002c008867280a30e2c19f402380a207b40b1816f0ad617846f4864b0542242c0118405082e159c2a8838b067e1ad438e8729070e0dcc20183a9088602dc1a8830f03c6072c14f862b098e06dc19186408aa30a840b18de90aa116fe1a9840306c208fa2b3c00b0aa3107c20d8b89171606da20bc2a1164e2ca420f841b036d08f633982010e521882098c22b01f736f433b40238bc201440f681630c96242c15080fb1bd205bc2b5836d08020ffc24184930866110c1d384170aa20e2c00583750d6a1c9c392823d0e36141419d833f06ae0d441e2809500460734098815b00b504c61e283a907fe113c221840109261284103807f0cd22cec5a58b5b0b42078c34f402380a205bc01181c9038e15ec14f81e30c5e189c0cf864300fe091c2f98b950c0e04c22a8cb891716081a20bcb271652081e20083ff088608fa0dbc23f0a62112c2014195855208aa0b7c5e100a207b40b1864b12160a8429a853b03a61d840b7835106a60ea4221844f0ed2244400487790f1e081c0db81950aa21684329826e871b0b5432042078336069e2cd856682df07b402881d302c614d429d864b02de17844858761070e0a8407d83570aaa081c0cd819d03c6091c0e386e50daa14141b081ed00a2058c29a853b034e24421c3c48307f6) (ReplayFast.packedGroup 6 0xea400f8386825f152c5af40658072291a00fc1e300e500760af815902b6007c00e80ed01d6231c03289ad041a0f6c09781ff0ad20b9417641ff825e056c00f801d01da057c0ac80eb118e01944d683db0cc21f8c0a783230a4a06b4509877d0eca12b425489b105be269a0d6c15b02b2057446f87e308c211b44d48307135d04be0ad801f003a03ac07681590fc60c8c292812f05760ad44d8899d0c82175429a412f803a007c07680eb02b2056c26c856909ae26942ce899b05c2057446f87e309aa26a418389af050e057c4638065135a0f6c106814f0dcd019600f801d01d603b40ac815b00ca136426b85690b2e2692032c01f003a03b4075812f00ca05640ad87e3150226c415d84ad0cba057c463815d11be14ac194814f0eca14543d280fd0c6616ec0d689a1004e07fc4d7861f0c9a18a20ffc15902ba056c46f828701ad06b6097815902b6057c463815d11be155c2ad89af132e0a1c01280d6825f05640ae815b11be11ac23689a10aae26ba032c01d02b2007c07680eb02b61f8c54089b1057619740af88c702ba237c0a7850307a20f644d289a10b2e166c2ab8569133626bc17281ff050e1d5a00ec01f02be05640a7815b06461494472812f133e233c40685d3003a29c414380650a060f6c1e88a411472165c2cd89890ad2287c4bc82ef03fe0b1c3ab4065803e239400e8a7108da0a1c2e9815902b604bc4cf84af02be233c0a780650ad2136428a80fd035a29fc2fb8a37004a156c50640658ba6007c472801d14e211b40ac815b025e267c257814f0a3a14540a1815f119e0c9451c85ab0b32287c0ff8065010516ae0ac812f0ba6007c472801d14e211b40ad899f095e053c28e87650efa290453985aa8bef03f406b451d825e056400f84d714720c962cb81ad825e0564520801f101a057c4678a81142625e43be8587064900762e98159025e203400f815b0a3a06b400e84d509b228f418385688ba70564097880d0646149432e8989148906b60ac812f003e23942358a370aae29cc0ac8a410a3a057c467855d141a00940438659035914760ac815f119e13961ed83d91482155c51b401d803e05640ad812f133e12bc0a787650dfe14543d286f11c4a03f400f815902b604bc4cf84af11ca0c8c292801d0b76190428e8978864b05640ad8529133d00760ac815f119e056c4cf83230a4a06d452286410b9a173c51d8a2704fe0afc53f801c85db192447c87b085bf174c32041ad8efa16aa097c15b003e03a43f68a810c55007e0ac815b003e28fc0978b0f035a0bc417685690b322afa0d6c15b003e278c0ac8a3f111a04bc5878a81064a0b1c25d815d12d606b4588846d050e0b7c0af88dd029e13942b484e70c921ecc3da87650d920f440ff8b0b0b362afa272c15f11ba056451f814f0b32165c55f8b0b03fe13941e886e2850b139c4ba412f82ba007c4b581ad16220b7c0ad89e302be23740ac8a3f029e0c8c292812f064a1904446864a825f08342368287058e0a14097812b06260d0c0694285858e12ec1ed820d08da0a1c3718129050906b616f801f111a05744b5815b13c6057c46e8159147e14ac194814f064614942fc81ad050609e413f8a9315be2b542ac8469161e15a41ed84e70bee190430f855d064a178458284bb08d61bea2fbc15d12d6056c4f18159147e053c2dd85d10b9e2c3419284b508ce250216fc01f111a056451f815b0646149432e8989064906b600f86890bf20b7c0ae896b02be23740a783130cb2143c58285f7152600942ab81ad161d17de00f86890bf20b7c2fb4689911a056451f815b05e20ba42b4846915bd17e60ad801f13c6056451f83230a4a0afc1638ad50d120c922fbc15d12d6057c46e814f0626143c2ae8b048a1f0d0c2358a7e85bf057c46e8209041a2a4c2ac8b0e803f057c0ac814f02b6240c37980e70572234440c801f0a02143c284846708c211ac2368a5b14ba294453082df060e15a4100837b0d9208241068a150ab6297a1bdc1590506157450a42018a560ca40ac87b50f4e1ce42f0861f0b76173410043078a560ca42fa864b0c3d0b7e0ac881902b60b7c1728a3300f311a42b4401f82b21bcc073815f11a20ae4481815b003e2854012820905060c1c2b4807914be0f6c1bd407982be0564468814f0b2e166452c807914460f4435182e1163a29b2183c9030506057c0ac80e711a20ae40a7865b05ca280200fc1590de6039c40c815f11a2240c0a7815b0646149453e801f060e09e4143827f14662984516855914be0f6c23485690bee17842fc8a5d09be1ce43d9876514de1a262e786408bef0564073815f11a20ae429586890f1e29bc53185bb0c6629ec3d144698a5617dc325878e803f1bcc07381591206056c00f82e105ca288c2b4859914be11a4528815914f12a061918525131111a60af815911a211a43578a7b8216284a234c15f02b229fc468401f8de6039c0af815911a2007c0ff820d1446297c2cc862c840318cc531401f829e1bcc0738a7d057211a425b890314f6035a00ec0d7022e105400e801f040129fe01380d694fb0564330865f14be15645304a7b8de60564073890302be23440138a5114f320644744a1d82b6057420280a2940300941048a1d01ad1bce0ad86f314f228022f1c5e30e7129e60ad8525064619043fc864a93f317444fc4a778e0a))) (q (ReplayFast.packedGroup 6 0x1df4287876504f2136403c85aa810f018408380d101d205640758a0d020e018406880eb02ba056407488f702be233c0128209148600742b584e5010e05640af88cf09ca057447b802504120a0c34c8659096e1df42d48a410aae080451b40d180c2041c00e856b02be056c13d812d035a239446580d105860f6c1ec89e50aae2772161c15f02b6232c4dd802504120b0c04240d182be056c46589bb004a0a0c0ac899f0ad6049c2d789e5028a1df41a180d085cf11541a942c382be056c46589bb004a082414186990cb212dc3be85a913ca155c4ee820188d6035a0d6c06104021784083801d02b2056c07687e30586265c0d685af135906b60ac815d02b6041c03080ed11be057c4638025003a15ac0a287730efa386c17381ad0bf215a2173c3430506035a096c10700c209ec00e856b025a1574183815f02b6239446589e505ce2772183c061020e00742b5815f02b2056c0ae80ed118e237c4d689a105cf08341ed8145004e1df432c808685870184083815902b6136426a8569060e26a213dc15902b629c407689ae8403018429583290d12187a096c15b025a15644f3412d80c2041c0ac815b01da15644d74061803a0804030810702b6278c0af88cd041a18dc10289cb0afe1fe429a412b824e04b417380d480c305640ad82011356057c466812b00c2018c4e889f50b3a18b2095c15d02b60804475815f119a04ac01289c3004e27bc3fc88e8825700742958329025609ec2fb8a4d0c3d09ee0ad815f04022334161815913560574475832906360d6405480ab04de2762095c15b02be080446682c3010a1a5470d865913c605644d582e302ba23ac08385e104f617dc1ac80ab015a04ac4ec89fb0e7217ec2b4427b84f6056c10089e302b226ac17187f9003a053c192837b06260adc4e585890a690dee0ad820113c61fe4083801d0cc218dc2be8534864b05740ad820111d61fe413c832513b109ee314815b02b208044d5815f119a14044fa827b00c216744e8427b8402056c28089f50c660dec0ac84ff13c60aec32e82c313560b8c0ae88eb02be23343fc814f0bd2276423485f7050e19ac189827b0da2021409d8027015a27bc1a689fa8a03056c100863306f6056427f89e30576197416189ab05c60574475815f119a1fe40a780630bd2276423485f7050e1afa1bdc63302b608044f182bb0cba0b0c0ac89ab05c6057447587f9020e00742b5852b0652053c31a879b0f4a1e9c70d86c904f20a1c13f89d90bee274c234856909ce1ce43b285e108ce27e430f42c382b608044f1815913560b8c0ae88eb02be2334083801d0ad6053c288850b07aa0f6c4b986370b0a1604319807d0c6a1e9c3648283050e270c2ac85f68403041c35182c306f60a9c100437b82be056408386a301ce00740ad86610cba18dc53185810b06016a161c15f02b2041c35180e711a2083431b801d02b608144b8858514ae160c5378633057215ac34387a50b0e045a100c159020e1a8c07388190572240c0a7815b05861404284846108ce11b42358a5d14b617dc528830706f615a436482008587056408386a301ce206448182c304f20a1c51985f7064b11a431642c382be056408386a301ce234415c801d0ad6053c0ad866b0d921a3408587a70de216b416186e314de12e44b98581064a18da161c1070d460ae400e856b09fe16a431b82c30c6a18ca161c159020e1a8c073801d02b6160c16189708b5b057c0ac81070d46039c46882b9003a15ac0ad83d507b625cc31b85810b5a18ca35fc66b04f6020a351c88d17360072350c10b0b511a26344801d02b61fb46c64689803a041c0ac815b01d603b43f18d8c8c6f05640ad89fd01ce297a2fbc1070bee2c42319c10702b2056c4bd45f985ca1ce22fbc15902b627fa2d5c10702b2056c56f8a2f01d22752083c52d020d0eae11983ab07e9041e0ad801d02be18ac083805b0b1204be29a800500a9041e0ac815b020e2df42d5812e8bab00f41bf45d38a6e16bc2af45418a820d6c4c145ab803a18ac0b181788a5b1934316451d8b5e16821cbc44d08050c9610683db0dc20b7e10685a8847312ec16389310c6d07fe10683db0e15017e0b086a0803b05640ad8107003a017c0e6815f16e6014c01e81ff16cd017e02f8323065a0784191852509ba190431541ff85be18b202fc05f003a056c192852b0a3e057c0ae88c511a6235c46482e309b612bc15c81130d7e096c3878137091e02a405683ef11aa18b4326845680bf00740ac815b020e017c0ff8b67007a0e0c1bf41ff87062dcc0af815b06460cb41c58b6300b607842a4823880bf05640ad8107003a2dcc192815f0a5e149402f81cd03a62d6402d8053007200f459b8b67074e2ee4031817f06e61cac6e481b106520c8c196831b16be152c1ad813d16fa14b4219844d080a0fd4489405f803a05640ad8107064a057c02f8b6712da07fc59b401f803e071a02fc01d02b2056c08385d3164a057c2d5839716c61474024832500be28d459b405f8016017a2e9c32d064616ac0f081bd82be05740de80308b57057c0ad803d00a5017e030805f1221147600e815902b6041c1928a4b007200f459b896d16cd0e1e29c86110ac10c9600e815902b6041c3158525064619045b98159065a2a0426e8b5903c2074c40242ef83d20e1a16fc64d0d4a2df20ffc039148e) (q (ReplayFast.packedGroup 6 0xf041ff84bd14d50206649800d193a0e2c028871d0e461ca42458c4d010236841d4848306e1062616f81890a9610cc006853318de31c41aa835307520d5c19e871d0e52093c628848d06ed062663b8c93001a14dc0c48c9c85bf0f542a58c6f18e20fd400687410e36014416f43d59926326400683f50e821c6c028853719390f4608a83d109b2152c20283d5007a2cf463a840b077231c448d838107fe125c23444d987aa2d1c64f84d908160ee464c891b089611a6221853087a30a0c08a846907a210cc2a584d987aa00f45a383b912360e041a784ad86c2153c29884ed0b3d0f4623483d1007a0ee424f838087a300f42a583d087e7120c2ea43d199320ee41c0837d09060e0c1e883f288d300f41eccb3d03590f5601e83af072a0df21e8c7410e36253a141c1150413316c2a58c6882e30ea450c41158a6e255c1e88283022a101426c84db02e20f5464a4171801a0e2c0e98171031f00340c74171800619ec36a86ed02e104561418209022a139464a844d0a022f8400983d888370d5c17343d99686003433f8723067a0d5c1a783ff0836107c1d883c10a6104566478c8d03a6113408a4283801a0a0c4ac840b007631d46488c9b18b20e2c0e984af031f1ad40c781c6850700341418c751922062464d428384120f642728c7f046611a4624845505ce12b42a98283044d1396006818980a21c743918da30dba05c60e981c7031205c21eccc8f07b231ea08ac50117ba0694497811487a3316c6308c6718ca1394631844d0a022f54005892107a114061b1835289cb14cc20584e500162f541b1874d049e313a272c0510e3a1ca44c983a9130e30fc00c876889b70f5463844d9880a0f5464644af891a36ea256c00d0e020444497833c8917006433f4469801a006407d831d84660c721ecc00d0466119c1738c4704a6089c3b887010df2044438483d9129d119e1ab8363023606945ee43d98ae61eaa1eac44d07fd0f461c5866900a10826326800d18de31cc0e980510e3a368c39481c70412264a1bdcc7b071631fa1accc4707163122192c00d129e05dc39181a50dba243c5f04307855203ec6df42df8a6e31ca161c1d314a62992153c59f0a9a17fa141c2470c0109ee1548dbe84130ea40f185a4840b074c64a42018b6e07da0ffc3b9143106d60e98c72835b0ee41be818393e60e020bcc3b91411038e07183f6810b119c042414f82a21bea0a2c03b11c5050e25d81b4825b151421783488257001449f412989d22632085c4bb0d0d041e0208a3481fb150c0c140eb860a282a068c9c91291021e239898e80fb16bc2b0407984d2067a030c20f03ed00760ac815b003a15ac083806100fa03ac07680d10ad2021c27f850309ae269403c89b1057618d43d1810b02b6057c0ac88c70b2e0b7c4d6407982b2056c083806100fa03b4075801d010e122c28184ff00f2057446f82870fc6057c463865f0ad6053c0bc8535134616244b8838f0e6e0a9c0944087820e01f4153815902b6041c03c806100fa03ac0ae80ed11be11b40af88c70cbe00742b580fd0efe04ac4b882b7040a021c28584ad095626c44d185810b5226b2043c7a70ad605640a7815b0a2a18d404389b08257056c0af8159118e053c095851507aa0f6c4d18585135904ae0ac815b025503f603c810700c201f4075815902ba056c07688df050e057c463865f003a053c094897101fa04ae25684ab136216344d140fd820e056c0ac806100fa03b40a780790cbe03ac0af88c702ba237c143812912e211b400e856b01fa26c42c181ff135904a615b82050d9103f603c810700c201f4075815902ba056c07688df050e11b40af88c70cbe00742b5814f057618d436487a5041a08143b289ad12e20f542c289a281a301e4083806100fa03ac0ac815d02b603b446f828708da057c463865f003a15ac0a784d905ca03444d884ad057618d43d287a70eca1b241ea83db040a268c4d6858512e1034603e82e500c2136403c810701d605640ae815b01da237c143815f118e197c00e814f01a212ac4d185810b1a26b44b8820d056e1d5a068c01d020e018403e80eb01da021c17284d900f205640ae815b11be11b432f814f0dee386c2f1408782b6057c0ac88c707aa0f6c4d185811359021606b84151c4a1aaa03ec15f02b60184083808701d2232c472807d004a03444dd407d803a041c030808701d2056c0af88cb00fa27941ed820d00f22394143846d0ad6021409380d50d421aba068c15b0fda057c465802711d22772042c15f02b6232c1ed820d010a19643be814480fb056c0308107010e03a426d807911ca11b432f801d029e04b403e89bb01a2145407e815f02b6232c472828708da035c013855b13b903460308107010e03a40ad815f119601e447282870cbe00740ac83d507a2277c4f08585138e165c102856905e2034203ec01d020e018403c88e5050e11b432f80e902b6057c465814f11ca136c096812b07aa277c2c089790b0a01f401282090ad6034431a81290f4212dc06a412d82b612b425589790b02277a095c025041204ac28a8143010903460af815b119615ac0a7850b07aa277c2c2858100fa25e436487a70c69021e00e8159101a2e6a03cc061020e00742b5815f02b2053c0ad815d01a203a425780eb119e203447b8a43010e15742ac8a3709ca29042358661028a) (ReplayFast.packedGroup 6 0x1d2c39181b48dc3005433f444786c2111c1a94183940a0eec0c146d9891a36b236bc4a50c591b5629b8d728ccf0e2c33346c385ee05221d2c53b07491afe2d3873e8d3314dc34c46218a7a1882357c53d0a723392350c5370d411aae15489248d3314f434c46a18a72359234cc5391a8115b629b856c8d1314dc29c8cd28cd314dc29c8d948ccf12345db86338816259a310c5391a7117e629c8d088bef14dc29c8d7c8bd314e429d8d8a8b7f14dc29c8d128adb14e46cc424b8ada18d20d4c6670352092c3bf456d8f361c3c248450981e61aec38044978cf61422245c3830ebd05e63178178861f0c3c0e5446983a61b6c376875d1b69119e376890c87ab0aa44bb43a58a7214dc6c7437b855236fc3618a6486b3074c19ec2a903910ce64a3894e826b00cc0188357034204d2153c64d054d038e24680e28507257438e418f84260cca0bbc62f0c49011e02381770a6e063a102c3a50a61063e0c7820505a60a0c20283ff089e069c34480a08507063c1028323062a286c1168533049e001c01e8283001a0ce40b7837b04de125a19cc4d9089a100c52a823e850731946278c6118ba0aa41c582290e0204446d783390ef6264a102ca1b0489063e29b822d031e00344ab82050bd21afc2fc838b02ea1b6c104c1111b5e18844b2420592ae256401d818f001a08b4104820506a60d541ab83a9067a1c74394837306ee1a641c5848d18ad0816116818f12ae256401d82090866003410286a1067a014434c83570e9a315a0d3ca190372066c0ce8087034d08260068c8d191e074c0ba86db0222372c0dac5bf0679063e632828318c611a4630838b12b200ec3194177808e14dc0bb818f080a0ffc200844d089e120c4ab820906b20ea450c81b486b30034233854b192631341bb80191b7106d6006822d036a152c5f28c93193a06940b986db022236bc3b541b5801a1014200848318e631bc5eb8c41071600446dd418f82ee255c1ac822d031e14040da418f801a1134233854b192632741ea838b03a6063a233cc7318de008c63b43d58ada122a1accc5b0a9631a4226850117aa004c33441b5836a0d4a192c4330a0105de4ac803d007608b40bb86d7001a0d641a9835507521b540dac357001a0c9419e811b0e461b740ba81b508ce06941c58be086b308b41ac84050bee115422384510d120a84050815b0d550d6621983250d320d6422a83d50a9631cc1c58c6e86b3003435783588daf316c6328bd518c2002c00984db871608f20bbc50106c628641d484db001a05dc36ac5e90bf205d436d8daf13261afe648840b191905de006843302ee068401a80d90d420d6434c86af87ea1d043a586d50cfe05d400c81b482ef0034219817702e61b6c6e583f50d3332541c58c8c89b7318c627874d18c10c96006894f064a1c8c26d8c728bef1a642a585f686f71b646de86db022200344a7848b06b224241bd46ab824214c2351c21b0442015a350c00d129e0816391871f0dba37240ba83f504090f561ea85f78bee326234ccc75081631c234ac2d103c11a3612282d301411a2614984751bc91a1e0ad815f00a519ae08680f08cd331846328bd50716002c20e463785920912319cc4f0bab12345de457b824202820bcc1750af61c3436b40819b8a0fd2023c081008e05e205ac2a90e0619fc05a822a808f14dc023441181f608a2023ca1d080a011c1ff8401014a11d42748410808f0a0c4ab85d5080a029c2f487210a66001c02280470bf218cc64b8c9118b212341c582a912bd18ce2058233191a0e2c55645f983a617a22fbc40b193d17a664a840b1935178e15481d30ef2091c37a45d598fa102c64042c385520b0a2d6c2f3066516ae0dc819c8b530d7c019458d8702293c4d945899bee0ac417a819e8aff1934312457d860216922b4cad1144a02b44a541db83b628ac055895083b702cc05788f282f305e40ed80808aab048405341db8a9a076c221844b0823113c22684108a9b05740ad809e88230a84485897f0a61076e1ff835514aa100c20f81db09d61044298815d013d15161098094834f0d340d344d988860d841a9448b993a014464943ab82e6258436c41df83be07641994179810214dc0bc848b0756323464b8c9518fa08cc26c43ab96820dc20bcc48b001a14cc0bc83ab1922093c62c8515891a1d341fb8357140d1366006805107161c8c26c8176875705e424585330a6e093c1d587230e3e1c0c6e483f707ea10cc1a98555033a091c3ce8c7b091a314a1d5c00d129e0cf41bd835706a60d4421983a90756323c3a18c5682f3122c00681788a2308cc27244d98e061362287c8e70b95142e24683748a131b6c38084e589b205ca26dc6dd121d0eae119800d07ea0eac3a086d50e3605d42b9894e89b306844938226892f241c0b9448b88d231846318533049e313c24683f70e8a1ca41ba838b0a6e3192234cb3906e300f40d6428398ce102c631418986c211241a94115897a13141bf4081822a0a0c00680810312152c1b843d18cfe1d2c3964371943a101463a840b18e20ffc053844b0886048415085308313101464f8c77081632641ff80a50866113c0668c4d003224041298c828103045414183d1031202042a58b3d06e205bc620437198de003429b8c730716014438e87230e5219fc1b98011075228645eb408198ee14dc04042df8762))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0461940a38872095c3c8890901022f8a01bc0b7006e005409386e10cf619dc37187010d4e1014154855b01de028c1144037816a011c0548181032a00440c180d1006e31a436e8c9e832b1e0433f88df1b2d060e3c08c34806f28641b181b9033616ac03682fb006e09ba0c0c047016a07fc1988c9f17ca102c2a840818816020205bc1a7016b011c0548271016a14e405b800d0302095c2a5818309ba171c68d418381ca02a426e853503061eac0ca8c5a8303002c00685390302240c1218d2283030034129818109ba09ea0c0c00d09ba060205bc0b5008e02dc0ea82a907a210e412b879111f6123463782730362232a0eac3d10872095c3c8864b000a060c1ec40b78e1e0aa40ea8d5d091a02dc5348c1683ab2ecc325800503590656093880a82e3369c3ba40b5808e05c420580b5001a002c040840b03aa0c943a58703032a094c691853d0c0d0c96205863307ea0c9461a427b8b8e34ea0eac27b03aa348a13dc253055208ac3808dcb121906065cb8370816b05c420580470a2a02d4040870f1ab902d6205808108161c3c15480b50706281463b812707e637ea0b8c047030205c4005854f07aa152c13d8d5a87ab35a41ea8d968a9f002c0ea81ff180d0f4600c8272830300340b8c17103020f4413941818872095c3c889090e1e30540c08c7487a300642a78d5a83ab05840ea41718e1e35a2023c04702e2069e0b1864a808f05c40b18185008e069c006800b173600fc1e88b33180e178c0bf41a782e2011c0d380110e6d069e0b18b9b007e06140d383d18cce238a0d3c1a718750dde0cd819d03c61bea0b8c04707a20034005817107aa13745348bfa82e30f44005800d008e0f540b8853d0a6e1e9c3338d1e82e3123413d86330e8a372c39486b106ee05c45fd45e38a7a29a460343d1808e02a42f1853907a2111c28a8405120218e431d81a7002200643c48bad18260f0c50c43d18c2214e41e880e3086610142fe8601119a193c144826a8bc7011c3b8848d0a9e0f4421985010bc60aa405b45e38e1e30522a7c0190e190f5612985c684f729a460a40478a9e09ec02383d50a7a14e401f86211802102c005855180221b9a1eacdef008f09ec1ea85330a7a14e468d82531b4a011c0f6c1e903d90f5613d83d5001615443a384050816178c480863b088e13745c6871f85421c7a2a8c5511a351d1e154825304561c046e583f5086614042a88c008bc7154469c43d584f60f543a389130dc61014466870f0486346a1eac40b0dc61c0c154870f0cfe08a468d88cb045a1d8213dc00d04f6058c5cd86dd0bc614e41ea45e39bde09ea1eac5e31b2909ee006827b0a721d1c161c40b07a909ee006827b0dc610142058747119a240411686390e1e0b0c6ac427b801a1c0c489827b0e8d244e3708703088e0aa4387867f04522e9463788cb045a2864466842d07851d1e3878d5a8a9f1d1c1dc873f0a9e0d42488c6131331243e11680a68e8f14d400283b9025606b20c1c00503050cfe2788604816b0cfc3a380b50e4524361dc850d07e9142609382530a110cc60b18330808301040c1490b8c721652484c01104e502061548080920f19ec23449039a461d8460b49018c22176247dc257149123e631c858e91ef077402f48f38b5e158a477c8ff0d6d23ae0058c0884e710e412b867701ea1a9c6de80bd01da09ca0f9c5af03e51b76006840b0dba1b8a473c6250c560be415848e58c72177a3d5c9b5028e0edc1aa4733801e1b9a2e3c48d05521ccc2e38dc68f4700643d14789803200546394131803204c2387c0190f111ade38086ed0f5502de00880b70cee03d435b8dbd0e1d238e3c08c1291bf102c371478b8cfe03d4397878a836b102c0da443d887a11020c6c18d04551dc63b8840b140e18ca46ec3571289235e10c8694873f1c8c397839e91ab094c12b8d628f6310b44664791802a049c46a86768ecf074c3b346ef83a60d6415486ed0f621bd22adc015024e1bbc33b4179845a05e21e2c3c50f2207cc2ad835091ab1a9c05e408188720204139430f8e060c3a469c13b0ae315c43da48cd8c22177226dc6110bf9105e3768dda8777006426d41bb8a9635120d8c3c5143106061dd8a1882ff105c0d88181037605fa465c0110032303a0f9c3c503e6168a1cfc99307160e7a464c38b11dd231e656825319e9231622a86c08f3f074c233c01708cd1e06154848d0f0210cc1aa83a90e661e7c6eb43d584660f54371488d9bb2376a3d8c1910cf51eae154830e8f4f14e469047a384a623ea3c4c2a90263094c098439f87521e22102c39f04091e763bd84688f3707a43ccc1d3038d1e3e4c98dab00a11b7636e87030a211dfe29b853919351dee1c5820887870f0c1d985308ee70e2c48e477186ae1d323afc0190dcd130626084a481e70dd44f880f28a131424115475d86320782396c48d0e591cde246867f0e5b1d2c39787988e3f14c4228c45107820d5205cc40b0dcd028e116810d07e2028c06680b888cf19ec233471d80321072141c283067d142e1c585f0834f0e2c285402d805a31ea01fc1a70a0100b636083c503e627b43c8803f005a0d42387c0f3016608aa377c6b901e5142e285874d0e4a0d5c377470d8e9a00441b18c148e17142c3a6872506ae271237dc24703d91be60fb85a28de70bec0fb4183820e060a373c67f0dc7) (q (ReplayFast.packedGroup 6 0xf0e26a83f108b6104c382431185621dda15dc311085a0aea188c4c9098a15ac1dc42bb82c2026c25e843b0992131c2628533078616542c782d104b20c5c13a829505120aec1f9831107b21f7a1f9c3d9117d0c460a9865f08da0f6445088b70c4a18ac15880e50622165c45343d98a52161c3d2810a8577129c3fc87ff0fe21f2c3fe87eb0cba055423683d90f4218d415d87ed0562039431283110b2e1fca188c4d707960c421ecc46d0a42145c4df84b701a602a405787f708ae178430643c3899213141dcc00502c2015446b80588747001402c439b8d06044c42080e506ff0bdc0cb401d884600721afc35514aa13ac02d434584d211541aa8353033e06742ae859d0c050cee06c80c686672fe46188c0118660dec60d432d87ba0d941a3426f89e20d1c1ee81d4846f1ba40e4404389f201ac1f183f313ee052c18a831706320bf417b8095046e03641378043007a02844b781d70c510c8e676854b1a150c6e69f854b1a390b7e6cd854b1abd09be1f180951bfa03641378121013e02842168244822b04541bf804d014109be06c844900b60d7c1dc85a8803b00741ff423f87be0fa439f4207912614d2102c2c90091007600e826e831f00740c741d5803a07520efc01d0855075e00e8506837b00741ec4115803a04520cac01d088d05be00e819482bf007410240a3803a028a0aec01d0785056e00e84ac82b300740ef4145803a075a09ac01d142d04be00e89ce825700740b74107803a081a07ac01d047d03ce00e88f4817b007434b407f803a1a12032c01d00fd016e00e8530809300741994039803a0b7c1aa4021977e02f200ec021003a056c19d83a302ba02841a2832d064607840a28534804310dc00e401f8b5e164200ec01f007a0cec2d5801c803f1494297833b003a007c1d38021001a002c4a18b268043007c19d801d0a5600e4010815d02b6122c050402188ce016a00fc33b003a04d40a28048803b04bc0af815b00422cfc00e801f16c5008601c85ac803b039419d838300b6049c00e8bc301e60aa45da401d80ba00745e380651656127c0104065803a2f1c0ae815b014210942a6803d0d0e057c33c8030803b0074292806507de147c2c584a4803f007c4db401d803a0a7c0ad815d0a9a028411684051b9a2ed2032c05b02b2056c01e8065020e2cfc0828b63024e20640034021967e007414f805b02be05645b1855b024e0084468406586760de4095806501ea369459f40f5807a0cec1bc812b0736016c0af815906460c6c4aa81bd165600841278b63176a0ac409382a9119d019619d837901ea019459f40f586760de402d80150a1a03d22ebc1cd0b8f14fc485446780220054591433b82be056c2334145800a1a1a02dc1450b5a00f401d815f02b6007c02d852f0a4a2d245a7838302ba028420285d516a20cec1d38005173516b600f86868b5704d4343455b828a2d8c59f855b169901260af815d0091163600b888c82e700340b9458b803e057c0ad89b68a57057c0ad8687026a01520a2c6090289119e00f805a8677056c0ae842301410cbe00481a51b510ca608282b083bb0d6c6fa4145865e058c0ad815d028a1a7c050854d0bae14d20a2c32f028a14ac194815b064605742a680a1085e187c122854906b627320a2c15902ba1154063412f8906051200fc5f3003e057c0ad81dd025d0bbe0e0856283bb0cb4191853703c1012601988e90061007e09a832d064607841d1801f1656057c0ae83630065007e09a832d064607841d18b89009207340af8159001207745cf801308ce19ec59f86ed003d07760b18a3082e3004c0b84135826a01246fe4135809204d41c18323065a07841cd858b0b0a163209ac049034e04d20a2c52b0a3e0564191852f063600740a282b0826b1494297833506da0e9c2c2858b03ba07341c1831b0b5601842d183a9026a2e0c1778b38826b0ca41968135038200341b987250e3624dc19d45ab8092057c0ac8075070601240e683a90cca26f209ac1cd026916360e68b8d026a069c2c6413582be057409a458d965e2e34194832d03822e9449b8a288857109c21585308ad311e4478451388ea11ec1ff450788de131c298414785fa03240a3449181920522188c36f09561bfc184c71109210bb628983110612141c176426b82c609aa0c7c2fb031d08ee3d08b990475154640680068a9f0b341584515851601f2268c0170cf513064fb85a4888f0a242d643d18c72293431384ed097a1292132c0fb0f5107c60f8826483b7076c2b44115822a0f42210c2b504fa1b4a1f9c4f900d6051a1ecc2fb042a0cca1eac3c111d90f46237858c87730f8c1a8426f84de0d221b8c12109a1037606e80df06631594192c55f043e26e213dc2fd04d9033e00280ce84e713cc316426f869627a420041ff8a660a4414a856483ab0d241a3846f13d506e62998420835b217c41e856f10c5069e0b18006833300f41dc81ad0256001a0cac4470e3d053e32d814e830719740cc41818a7228820bfc539120101f629b807c81770a4c12240478176011c11340ef83d21b1a068c4c10c4d033629f8dee816f0b2c15840b58c721892040c10d121d011e11680cd014900de05483ef008e02d40b18037001a002c0038915016e00f40d38080816f302459a80a38a7a05fa01bc0b5034e00dc05a803f01460cc448480818102) (ReplayFast.packedGroup 6 0x181414d83cf09f20a6414a8083006200d41d687828107058c0b083f304ba020c0ed8be887e705843ea8867015a0fca222c47d07be016a21bc42d00b510ae1c0804f0a660a6430e843700b50f6632b859e84bb097424c8bf0879f031427a80c884bb058c1ec825d18450e06150804f0c3a0e0402d43b18f661b44501438191da155c1a8433f8a6616d42b140d58b6a168a041cc0b182a08cc5fd40638b6a167a013c61905321854222833f01060a6419f882f0c2a1864222802705361f3c0aa8295104a0a3c413804f000a058413a832700b6134c0318557106a19841e78415019220c41d88461080203542f786a9096e20ec12d870509da13ec1c08833100610ac24382e9026d1056279859e80c7134c3e78827006a20ac20a846b09e613d406b883b1006018c35482eb0156299c12d805d02750cfe22282950532209430c8533051e0a6c21b833e888b009c14a8299104a1864147829b08e611f401a8414886f0f7c216c3e10ac510ae6658cb30466330a211c3ed0b3d018e3dd8031105e1f3c4138005018a200c03a80ab00c62f4a20ac7cf02c203241d883f397ce2fac1198bee804f185414c829b0f9e009c1f9861d0c32020e1e485b50b4620d40dc843507d601743dd820d14261df432c8082804f187414a8299104a0a6c1478619067e0d5430e861905320a6c1478295104a0cfc027805b09a61f3c41384f509e6200c41d80ab05d2009c41585570b3d009e401801b0a660d5c01385630f761a6c02e813b0da21ecc142433f809e016c032833f0f9e209c027816100b6019427c84f1107603140568831082717bc200ccc7196e08cc66b43f387c60f7c3dd802710550f6612b8253182d0f0e2798624828f051c02d43b9904e00a443c43b1904e02bc41840ad815a21f40558816815b02b4057880a875b01b421a437189e20dc21d1c83f00961faa152c2a509ce0e8a17fc16305160bfa1d1c2a9073704dc2b887388733138427388b4871f1704140860a8247048c1a9438785e624ca1a6c3c106aa0d34002816109d213d4279807b03c60e1c1c78d2d0c5a0a7c0e586250dca167c31785050b4e16bc6bf81d30aed0e3e12989190d8d0e1e229812306a10d360b1835509d213cc1a6859f042a07dc17a862c86e313cc2d2434d8ca21692188c163018e092c06585a5051a0bfe17f826c85f311bc222893902910b4610881f6859711dc23883fe858f013c1a9835109e20aee1d8805a8497058c06389350195048e1b0804f024633440a3816986ba016a0a3c44b0f1a0d52091c1631982048c009836317e1048e1b0804f06b60d8c1ae8cc917e2016c00583c10cfe0d5439684f509d2033c656412181c2028208ec53308fe0a5c192410b842e26e2061c1470295013e00282c7098a132408e8059058e132426384c5097a013c253853304b20b2c2b5858f0c4a0be415880e50186165c08587f30ffe1fc41b784d70582092a085c0c3058e131c262804f094e0afc08986c50b0e1c5c3d2810b1142229c1b783cb071d030e16384c9098e12f402784a7116e1fe416080c2823b0b1c2638120811705840b4404f8576013c261811d0246239a027c04f014e12f4315804f09921fa426284bd0a660b442b5808b0b290b4626484c5000a016412cc00502c20b2c12c42c7809e155215dc04f098e133c0534293801a014212cc05504320782045c2cb0c4a0be404542398a66157a0d9c15f0b1d06b616c81610b0605a610d81e081170ac4072808a824312f431540fb87960dbc1d640bf86c60b9a045c04f10e60b1c25380c2809f14cc15d804f017e09642ec8295052612fc3bb862505920be40248311009e048414982590eee0b2405f82bb0a66176414a84bf0c4a0be402481ad05a2074c15880e5053e16ec1168163000a014c045821d012206cc0b482391a9231cc6098229001e03ea11cc1a50b1a2f820d9c83904721f920d6c1b3069a0a4c12c8777059202fc15d85330bb20a5425f862505f20124090804f0a42145c002816102be014c0458d2b0442084c62e81e9035906ce116829304b21ddc14f82290dfa368c1a682c9017e0aec29985d9052a12fc31282f900920484027800502c2376c2bf854b036631a21a6c293097e02fc290851702c605840af83991a3e346c011857f1a450c462d9859085a3013c05f884d02421f9c1638293097e212412c85bb094e00143bb862502860b2417c87a50562161c1cd81048527048416842598242058405f804f057600140508293048a0b2412c862a85a3013c1d14259897e016205fc4cb009e133c1d1402f805e26e2027c0bf009e132c267863f077102fe15d816104b20a4c2bd404f85760fcc24183710a42145c0b0804f02be1a52027c04f082614cc2dd8219042e0b4405f856285a30f643e340bf87e6104c027820f02a616ec1ec82bb0b76129c45688bb0cc20f6c1e188b3069a168a027c5210a2e057c26684130ff61ffc32e82bb0fea058416880a107e6120c20085bb0a42145c25380050d2a013c18c82170f6e055c1ed83c30fee0e1c22b80bf020a0c42209c1610436161434a43f388260fcc26684bf0ff10fce15d85330bb216ec253812107721fd43f8856b0b1e155c1f987ee88270aec29985d90b76129c08683d9116e22b425f88a1077215ac2c7855711360fce231833707221054389873087b314a42c387a50285))) (q (ReplayFast.packedGroup 6 0xbec13580c7090202a41cc815101ce00bc2f0804f0c4613ac243805b07c20ebc25280e5040e096445a8891117a12c422d82e30cc2254a0b3c0e70bfa00bc0128605009e059c18a8321059e09ac31680c709d612040ef805a82cf00bc2fe804f089618440a9c5af0c81053e04c88ae81cf17f401780250c0a039c31682cf0b4a06f439f40e78c0a039c17d85a481eb214441181530416080c42f81ad1079039e01786230bfa009430285e102c609ac05480e701ea0e640d3814e82a721542108822829f224440082db0e7e06b40de810f909e04360e1886481eb05842fe802f098a009430285e1000a154440b88210fc6202417284df05b61ce40248e1b01ea200c10f873e81eb07e432d82e50842055c17687b90442206a073c6050bfa009413580c7015200bc3118161098a1784002810d02a603d4073865b0306137c0a7855105ca1ce470d810f014d053e2f08163034d043e04d855d0aae2024401881b04161082073c02f1042188c44880e705c618142fe802504d602a445a84e1026e1b2c378862311220ae408740f581ea22d44108891113a138417180e708ba04dc22087150d9903d60a7818301ea221c0b3880e8307205c445816781ce081a07ac00508ba0acc2a882e5099e1ce2017c5fd004a18142f0804f0c4e1894179826b0152031c2408183090e00bc11d80f5029e0d040b3889b11660acc40f43418fc61fdc0a787ef0567130c22e84ce847703fc2a7414f89fe053a0b3c02f009e18942fe8605004a189c179826b018e12040c184870bc212ec07a8167029f140c26f84e3029e225a0b3c5fd0c4e189430282f3004a09ac06384810306013c24380f50976054c017865b015217840b18167034f0bc426187b30da204ec02e81a682cf205c409834f101d03d602784870aae1cfa017c04f0c4a17f430280250c4e0bcc13580c70902060c24380a90bc222d441088c3115213840a8865d06ae0ac405b832105660b24166884f10ea200425d834f113a0f9401780f5107609f40b38391047622bc1a084db08610e462b7855711790d3e22e83cd069d0d5e32e804f093a03fc05e805b100222741e484bb08ba0d3e21e86f684b32044451820787320bc41cd414f914a204c454845d029d060e2fe80250c4e189430282f304d6031c2408183094203d4158832103bf16d428241838bfa189c30282f3004a09ac054862504b20d5c10380c709b60094313862504b2120402781df06ca0d3c19085050b6a155c02d88951086226c43584eb059a1fbc2b985c303050d960b0863683bf013c2998431068e0d940ef855709d60f621a7c02502c209142564207804a14cc0b08207102221144508399058a0e442dd855d0c6e0d3a256c2b101fe029a1abc53306ae0d1c2fe80250c4e189430282f304d6031c24084db095a065428285b501ea19f4240804f0862029a282c04f02c6112c39f81f709d60ed402d44ad8a6616dc2b182110895096605b80ff02b209621c8c8a311420bc414287ad0f6604cc3688143026e1fc4072854e869f2044451882d10da21140a8839905e209f410184628307054c0c188ad1136229c450839111850c0e18182f50c4d0a561a78c70840b0bcc1364125824a10cc05680b30fa9076627388d30c89057e27383d2803f16bc31c853f0bb2185c00f84ad052a18e429f858f02b207640af898109d6081200fc53f0c72007a102c0b5149a1954102434f98a231ac620803718d9099e226834e84c3099c130804889ef0aa4276c2330a1e36fa26cc1111b9606d226ac00911fd0c0618089da899f1ebc38a8440899b01a449d44cb82ae1d92263c5cd098e10c2264c4cb0991131616a84c4899316041d34391879a196c271839087e70cdc258808487a70f4c25883f288c7196c3ab43918962118c38387170721131614a85cf0489130e1788738897f11c423985d2897b0f9c02d44ad8a7e239200ec53b0039129e1c5856706e9127e1ef83eb00e909be29d826e85770f0415d406d87c601b20d3c73f0b4a0854379403d8146002c006849f1806069c01d8bf3007a30043c08bfc893f00e4227897f006112666888d0d0d4a341a245c44d007102be13c80af01a504be17a812e832b0b240ca448789d60f7402d423b8b8608ec338436988fa187a196c4f103a905ee29d850106d205ec50c846f098a13c4196805a808f1a9c6de804688d70c5419081f68233186c214811884df04f43c9835b04dd01b6036854488cf0a2413683150489051613082670289098e01282630c01119634680a488070c841938244807300e4201445786aa29540324299860a0a621dcc4df0771097626f825c88a7096c09b421f843e0a2c024444b8c9a1682223c06b01d510ae14b81c0882710941ff43f388c60cdc39a437d86fa12921e7c7b30c910ee62f28738875b173430f438f88ca0e3a1c0c3f109aa29da14dc29b0902379214cc4fb02910a3e240829b0c3d09762f7873883b717d424a414785920bd402440838b5e167a018c2a109b2051a013c53711e5009614c8295051e0a6c30c8027070210ac28d851909f213dc27883cf006200943ea83b90aae020a012c605004a02b43e680b30fb900960b081db04ba00943e987e108261f7212ec1610f921f1420987be83b7006c027832702ba0252041c01b064e1f5401287c113220252018c42b0c320a3c1c084f709e2) (q (ReplayFast.packedGroup 6 0x26e1a98361034d02660578399005e02740698627022e221443e84c30f5e1ecc3da8e1b137e1b4443b82a5024a026c43382b505e2196c0a882a91406017404c8275052e10d436481e701e9026604d886708f600140b083ad01322204081845f0502339c119860a822f034c31684830c4e027420280af005e058c13880a90496031c146847b04da0eb416e83150632045c09782a9112221540f481d8825f18bc0b181611a460aa427b8d690c72359c0f081d31081045e1cc815102c605841038137116a219444888c10d9a096c32f845f137e1c5421f83f70e961c0c11382b505021b4c30581e50466348a069c02f01a6044e0c180ca81a70a7c04e80af07320544017816304e2221443e865b05e2130c3d987b50da202dc092809b10ce034c50180ef00ba058c0b08d2319ea08bc11882af0d9207e40f381f710a5034e04e802f02c609c4057887d024a026c433847b02c2034c69182331ad210942178d63006e3552069c0af024e00bc0b1827110fa049444282f10732054436381e303ca034a07fc22f0462118a069c16304e200140b0822b02621bf46d180d3104e0a5c6f281c9005605b40398c6881a700140b0827d02d6118c63482bf057a0e8c03940b78732058c138888509861ecc36882f11982081c09d80e500ba07a408b8852813b02bc1cc8151005e058c0b0824705d2032c08988b5016633045ab8cb70492027407f80e5016e213c0e7812f03a21004369831310ea096c1a180d303d204ea097c161196e074c0e78b570b7604bc46182c5125218c205bc1631982001405b831706320bd4432818703d220ec62686b3137104be0b08cb7059e18e41588cd50632074c47040ff853e22d42028399195a04dc48f86cb0d9a334409989bf025e16ec07f85cd02ce230207fc625118603fc0a18800825f058465b8cd708023734276848302ed02760028891044a0aa404e8874822710141cc816302c2130c3d687af0de226fc0898cc1196e081c0978249054a189c445862f09ee335c2e6888f02cf117c3054113880a058c0b080ab0166094c3ee8d23013621bc11982311ad21094217809911aa35543fb8037067212e4089412f853e0e6426187b30da21ebc25b87b50cb60ba40a8816302c2330465b820702760924072805d03d2005c069811710a2100411886c9085e073c664895b0389045e0b182f508d60ac2069c2c901360ac417a885d0cea1f42057c02f02c6205c410816704e2202c175825d0f5e12dc06987cd08c202ba069c02f1042034c40a8167031e077c40b816304e2202c175825d0f6a17bc32d816108f6026c4048277025e094c6918bb1046608c40d381170d92189405a81f9039e0b3c156412f82c609c4405827702c22d546608cb704621b240f281cf0346201c4028803052e04ba0efc81702c609c440585ef198e02b43e6847b037b058c6a5804f14aa0d5402d834d076e35da0c7c817104200bc0b1816704e2202c175825d0f6a17bc06988150cb600140b086270aa2063c05687cd0136202415a8277044a2f046a58d2d0d9207e40e781a3100a200c0d6842b0056206c10687b8834f013c1af418f800a15440b182711016331c11282a910120276656809d0205059e01780050496032c0638807051a053c313855103862014073c1ad0b41034e4108817005e058c20283ff01ce034c316881907e2059c13881838f0a053a0b3c81702c6032c40585ef1af6055e6b1825319a1039e4108817005e189c40f80e7004a053c065880b05d617bc12e87ad0f5e04cc25b81570b76170c1b2880882af053c405881f08b6101429981170bbe050c3f18097015e1f320a7c1630409039e40f8405102e14cc0b185d9103a16f42f280e7022e0e1c06541179b02058c6b4827119ae094c40540e782c6031c3e68271015a335a069c81708b620840178163000a188c2a882e501ce20742f283b90f5a1ebc37889bf096e0e3c4048117018e1f3413880ad050e034a08bc0970fc60ae425a852281cf208400286230aa2205c017816302c2009407385ef101609c4136824b018e0c5418c8807051e18e40f081c31009039e0b084c5101200143118551005e039c065880b044a331c05687cd020b140414d40e79042205c26f80050c46154417287390f66116c32d802f02c609c4063848102ae0c42017c0050bc218142fe8025005e039c0a788171042137c32d8105102a116c08b86230aa20b9439c87b30c26055e275804f090e016c40883c907c612c426587b8822f116c41084df0c5a206416782f3056212a41f8826b01ca123c0548a750eb104160a78821102e137c073802f0bfa009430285e1000a045c31682cf05e60ac413581050132031a08bc4790cb605842628809009e001431184eb090e154402d881105ca0ad41f083e30e72206c3dc87ad0f6a08340ab86f10d92045c13f87e301321f320a7c0e70bfa0094302804f02ce0bec13580c70902053c275844500b60f8401285330ac60cec10889b8829f178430285fd004a00bc073816705f609ac0638481031e060c05480050c5a0b3c15880e5020a081c0a7418f85f609ac054804f0792016c275862d059e0ac40c781bd01ca081c45e83db0f91060e30285fd004a059c17d826b0152054401785e1030618b416782b1037a039410388b5117222f422d84a90cc20e020c1c40507fe17f4302802502ce) (ReplayFast.packedGroup 6 0x7c2e3859108de12f2064c0610b45026e0b084c5004a00bc4b481db02c2174426280b7014101f601784f5009e11c40b4404187660d42017c04f02c600bc52a807d01b6016c04d848100820bf4309826c8137295402780db00b601f4017899901ba03ac04d804181c2010406d802f009e030c06480e881d703840208a55009e036c02d802f08fe262c06180e985321b0c07483bf0dad03a614c857d029103860208a55009e036c02d807d005e0ffc28982cb083211e44cc80dd0192124414c86c3062a189c2e98640815b0ac416682c9013d01c62998324808300bc02080c7060a01f403882d70092085c05b81ad14aa013c06d805b0a6602b423e8562815b00bc02080c7060a01f403882d70092085c05b81ad1309010652a804f01b6016c02089c106a5025e08585648083295402780db00b611fc020407194aa013c06d805b0a6601c40568481012d02b606d802f00e2295409f804f00b601f40b180c9122209b2038ca55009e036c02d80ad08fe01c2056c0ad00e301c41aa8a55009e036c02d807d005e00140b0809f014210a41228315029a01ac02940ad80e2295402780db00b6010623d8121090214cc020407186aa295402780db00b601f401780c701ce0c1402480e9090202b40a6859700e2038408e40e9805e031c07b80f90d8201f401780eb0a5a0374064407180d601c411140e785b602da06fc00503de1d4a06ec16304f5036e03e802f09f213bc27d80e90c4a0bdc16782b101ee24ac2cf8005044206b4029407d94aa00bc0278163062e0c9c03e80db01be11fc06e40df80fa009429982970ac9036e03e831f062e2954017804f124603a402d80df029101f603e831f005e0c5c49180e90922009428a80da81bb037402d407d804a039c03e80da81cf00bc14880e7018e027a073c29114aa00bc02784fb00b6385c01285d301b7039c080831f14aa00bc027853301b6031c3208923023203a402d41018202165c1aa410181ce0c7c0128317005e013c080864101b602dc27d82990922098c17f89848203039c18f8317005e04041458103018e248c0748490820714cc01282910bba2954017804f09f6016c23b855e820300944c240e989de13ec31640e7863e0c9c18b802f02c6039c07440ff804a03d6299856481d32954027805b0cda009429980a108ee1592073c4ef09f618b415880dd828207dc4eb40db863e0c5c313862502020ac205dc1610175034e0b083150eb9033e29988f8818f03e407b862c816f03e405b40bd8a66158a015c16302c2087401581c0816f03dc31540b3800a015a058c20f042e03541ef833e815316d429385330c3e06e42b080a907be08442d140af82c60f8c04e85a2815703ec255840880ef0ed4002807707da168a047c3b5000a07bc0478076815316d4299816302c215842af836b038101ce002807307c601ea04ec21303ed026e240853301c20102017c02f009e0d4c1b08456812f11fc06e4041823a1592017c02f0082027404b8041005e02a42f6816304e202cc0588161110a095412b80ab10ea131404d8624815705840b18caf045a08cc65f84130ad2041404d813d014a131c31240a9812e01040578399005e058c0b080a90496032c063828d029e09b431382dd062a0c6405b863903c202ac05e80d3098a033c43440d3817a05440678855108207ec15e828508c61ecc13e86d1105228444dc802b0f85033e15481370da20f3a05ec10f112102ae05580bd0bca043444840bd911e070c43040b782c600bc06580c7051a09b418c82dd029e092c0548097008202bc1cc815102c20a3c23380b706760704067865b0bca223c4308837055202f2067c15111222194460883b0552197c05ec1fd08a6108205bc8750bca21c2055c84f0bca212a04bc0ab008202bc017804f02c6025c138835306aa02cc058802501360da422281050c4a18e41db8125198a1a9466140b38bca17ac44240b1918217bc4404097805e025c06540ad81b6016a055c041005e027604e824b0196031c42e828d029e189c44581c301ce211a04ec8b5009e058c138887d0bce22c41a983550782111204dc35308fa069a04cc29106c901060578399005e058c0208d4b0132032c66380ad013602cc12687dd116a130c3d789bf037a1164240860d1161026e020802f0132032c66380af10fa04941a9847f03790266017816304e2025e063828d029e18b404e80c6808302bc017809901360104089829f07fe0e640b18271016e221443d887d024a130c3d986d1012e280c05583f1013a21fa055c16301de358a04bc39902c609c444284c30f5a1bc4178887d016e049443d829f07fe0544027816101ca049c0558d631a7e326436381e303ca169407f83bf078e219c0f5809710fe03a43f540ab853e0fc4115887f0e02188c35d888301e212cc195404181360a7c04c83ff015e00bc027853302c6091c0658157008202ac05982530fba02c401b81271aaa31dc1a5834907060f9423f868f00b6357424d83bd09f902c60578399005e026404d829f048e032c02080b3116a130c3d986d102c2058c1298d2301620ba40a88533118e280c069800d0012355460b80cf06960d241b3849d0179034e33b8ddd1b7a079c07f82288083034c0b18cc102c232dc29980f50082163462640f5801a374c66440d38246333204dc09b0c5902761a9847f034d)))) (q (q (ReplayFast.packedGroup 6 0x13cc02d80d5009e00bc279805b07c60f7402580b2806b05440aa87cc805700ac03a807d006a010c017804f00d60284045805902a6019203ec31500f901ae017804f00d600bc23a846f00ea00d43138099014901d601a8043005e013c2798653011a0c9c14b829100e90236017864d09e60584048846f0119024602780a900b501d603a809b00b5022e027800500b6022c05b808782c6021a045c3b5084601da043c2f505a1014e01784f1012a021c048402b806a022c04c809f000a012c01a82970056014a045c02f01160274050c061008600bc027805b01620c541908074811700bc030804f0086194c326808b00b6027623784750141022e03a8327015101d6293804f02c6001403a82c6806b00bc0b08043006a022c05d824505aa0d9431586270c9a031423a8315015a100c0278163000a01d404e40c5818a04a423240bb806a02b40b08403008600bc0278163000a0c5c0ff807580fe11c4039805b00ea0fa437c40ad82c2100c021802f009e058c26984f109d213cc02c8061012a01942d2838d098a051c05d82f503ee1604056805d01ca030605580939022228c1d88284806b00bc027803500fe024c2798059012a020c32040ab818202ac09c86cf0da21c643d98649115203ec45c40c19026206425580fb06de0c2439d40ab82a20c2c17882e91152230445c8885079602ac146846d0fc1024e027802f006a11c402d800500fe0fa411f8043093e168c21a80a8806b013c01a8321067e02f42d9864100b2016c04b802e806b00bc01a84750126025404e4093805e00d423a804f01fe012432980c100b613c404940c18ca602c417a80b78b420f842d240b18096013c29986270c8216c42cf83dd0b250246021802f000a13a4048409380c2021e17a85a4806b00d40438093009200bc04a8097013b013c19f805a812b0164167806080fb0b6c03e4093804a0a7201ac093006a03844c240938ca60c54043802f009e024c2ff84730b6a009c02d864100b1024e18b802f092a03d2043c02f0a66021c2b2409186520182046c47508c9022e017816302c2100c1448467032a09142fd82d50c4d01ce23883eb00b5018601784e904e5015612980ee809700bc0278055009601fc23883eb00b613cc04880588097015403080930a6600bc027804b0abe11cc036c05b00cb13c420a404b80aa01840178093009e06b402c805b009611bc090406180c2042c04e831f004a174c045406180aa01940368061011a00bc02785330ac615940d6847300b2016a032c055012a010c017804f0a660014039807b09e2019402d409584321a6c04a83e30b450276299810b004a157a032c47300c9025e29980dc80ab00bc02a84710a6611cc23a803300cb01942b2406182c601841818653012306b42cf406588e211cc299810b097e157c18f808a80ab010c017804f02c600140b08055035a0b6403b8065041e01840f08981011f01fc1634065805e013c0b085a30b42112c03f806503720f7405880cf03c101de0ae807480d30a14322881d0bce202a02ac04f000a058402c805b00d20f9c351805505ae16c40f04069809e016402d804302c6001403480d300ee0f7403a80c880fb189411d862680ef00140b0805900d2015416b81e1009e02c402d40698a6606ca02cc02f09d20f0a021c07d008600bc27a804f00b2016c1f5835080b301dc017846f08ea016407c80a080b300bc021806900fa1334260404380fa010c027802f09ea01f403483e300fe14cc196805b00ee001425180f90892111c04b83010b4206b4264805880ef01a403e802f09ea013c299808f07c601fc02d847300ee1a6c2af407780fa0244027802f09ea01f404783e300b611bc0608076811f01a404e807d060a00bc345807709ea013c05b869b044204d40df808e816f0274034807d060a02242d1409d80fa01a431682f70b4a02260b1809c80ef01a401784f5029627dc17b862c80d300bc03b847508e20224034853308e611bc027856501d201c42ee831f00d712fc3204069805e13d403b8069060a0be423a846f00fa01ac0278005014202dc07b804d06fa18aa04dc46f014901a603e806b00d2169203bc07d00d200bc27a804f00ee016a047c005009203cc073810880fb00bc047807d08ea0b1a04bc969005e13d414c86c30c4d023e01784f5009e058404b80c705a603ac01284730136131402d837f0c4e0c144fb808f009103ae03e8033018e03a629981ff0661031e04b807d005e13d4027853301d60b6c06380e90bba190408184bf00b503a623982c6818f025c07480c701d60b6c03e802f09ea013c0eb81010c82040c01281da820714cc2dc855e820300bc27a80eb03ae01f42e6823907c20d42074c0eb00fa00bc27a804f0a66001407b80a503ae0404182862d12de03a41ca863901a6015a080c02f09ea03ac05281d700fa01040a540eb812e01f4019802f09ea013c299816302c202dc052846f00b603ac2ed802501ee189c4fb808f03820cfa07bc2f7015903ae01784f5009e11bc02d80b70a6603a4312862b060a02b2074c46f01d5025e03e8033005e13d40278533000a058402a805301d2086c2c283e703c2016c18f8473012d03a60748217017903ae1fd896f08620e4c1a340e18a66058c0b080e081d300cc299816302c208e4070c02505dd0376239856481b700bc02785330c72) (q (ReplayFast.packedGroup 6 0x25401781810c9e065a00dc00119b22d845ae8039000e00d40358cf1003633ca035c035013233c202ac013065d0006137803900fa01ac01a8d010002074c1f78cf7010e2fdc280836308aa1e1c0208ca518aa0a7c02a406b807201f40358000800b00141274071800a3692035c039006a001c002800d0bc2022429a804900e2102c035878f0716074c1d486bf050501c60068d13077632aa035c40b16e232a400c80710e3a000c33f8489090a1c6c384874b00d6258c22e83f481230244149409983a601ca04bc18b03220eaa04ac01f016a25bc26d400199ba001c0028b9b19c60e2c66d80950002002c5f98501143210cc22a83a90be232844c9840504a6011c3954095800a0e2c325853500923394650840b0e3901f6044807d19fe33846878005000e2e6c04a8d0c8093115402482e680370e2c00d81111b5e0a4c4b2899306ea103420783cd09ae15d204acb6d16d21dec00d407d891600e2039c38b001a01f42028073023e18bc1168180807309bc01c40938046344a013c02707fa174a03bc02319f501461c185d68073001c044807700722dec5bf8ce71a0a345c006840b006a345402880918222006a03bc0070072339c67a8d051a22003401a812b1a2a32b400c80668073001c01a8023007100fe0118ce28073152c678403380463402003c0330146001a019c26f19be33f40448d090072001c00684d90db61c042888cf8805707340314029800a3632003c26f19da00ac19185f319be33f467c8005007200fc684800d000e00cc65380190f4619fc11680290dc500fe002800d0072001c0198077194d00ae67e8ced005634245fc800b002602e401c402b89ba00e467c832317f233f46768cdf034a00ac684840b0466024c08d841b194d00ae67e8cdf19da33e41918bf9034a002c01f83ab045a00ac0b7403f8c22091c129860108aa329a014c405005100e667c800500722e1c66f40399a0e00e401f801d19f900fe036844d1a16152c67685390bf200fc119809117f1024e00481a504a60eaa01cc0391a0d0246005844f194e004447e406f800a0242019c455130e00cc037833a8123192c01f408f8b761aba046c4550195022e33580a68113001432540658e5e0192043c00902e10216006800b1805010e0218c1880ff06940b9407d805205e40bf40379a4e337c69b8037196501ee00a840b0872245a03bc40b0ebd01c6205807080eb09540f6407385260e2c3b1407187ee1d0446e879680db001429a406b80d60e1450786ff137e04cc036860d061a0a0431a85ca80db17242e282c10c6901ae32e865f0b8901a6034877f12ae19a4299806b002a005c34486a1049e04ac2df85f70f0215b2035c699074a0034299806b0bee016412785be80d717dc03586a103c6066c0d0819f048e1a641d2800d0cf61b6c38086ad1b6901ae034877f0d320e940068533049e16fc0f480590bed01a62998da480cf19cc33f872900cb1c8c3b540638a6e25f201dc03b1259015e3cc8693002a019a029c0570032014a02bc0571882004c5e94057802e005402b40618032005c623405d801e125a02bc00f17d1014e00a801117ad013e12b8790809b1d6c3cc404b8a9635c2024c5531331010e615837b18510106228864d01a214b201ac005173500ce22a89870676036427c80c2805f0f4400f402b8a721ec2014c539119900961ae815a803700340e986db0dda36d40ba81c9038e09f40fe8233046a0b841554005800a0104017802508e611c4299859b0abd0016020802b005e009423985330096146406d84710a4e075423a8459009e0014019883d10c21f4442b8287003621641d38379022a1a743de401b805e0094237803310b612c42388857066e11d43e8847310c20a1c01585bb0a660464042801b005201c44114033808200ac017802508e614cc23785d90c7a010c23a80350bba012c23884590b76014c1488071013a006c019821d0abe01242cb82dd009a017402b82f300c22114408889f114622240fd82850cbe0192030c061113a230403188ae80c3196c030880f10862264443828503f6019614382b70c8d0186030881d102a018e14383f280c3196c273828507a61ebc45589bf050e183a02ec0350f9a1f5c3ed89950fc2057c3ec405780ae035c35483431c361e54034860f1181015e13c82871101014e017802508e2025a020c02f004a11c41a84025808216d4020802500ba00bc027805b00c20dc40b1806a808300bc027806d00960014029802500ba167c32980af00820f9402b4041808202f2029c041005e013c03f84f100b614cc2164025808200bc0278533004a01fc2788436804b010c017804f02c60014012806307ce016c279806100a60dc417a804d042a01dc0fb4063804a0104017804f0a66019402d83e50ac500960208043005e013c299800500c601dc012806500e6158a012c0050086018c03d81f5009e01dc06f802f07da166402d84d309d2018404a82b10092039401280c080c700bc027816300c6016c030806506e201ae17a820080c7012c00285b50b3e168c329808900ad0106017804f011e010202cc2a91bb901060208043005e013c00285a50b3e08442ac806300b6134c2748061012a014c04382f50562012402e807701ca02ac02680928083010c017804f02c60014279865300b6016410881f7093e010202cc04f005e) (ReplayFast.packedGroup 6 0x861b68001003600842a08027001200c41ad802d0dde011c01582de805b357c1bd812d1ac1009e1b6800300620074608402186da000400d8021004e0024154802d0026010a016c03106da000400d8021004e00b40388c70805b00240188047001e0c1c0148d60804f0db400180311822309c0428041005230e2010c03106da000c000801b004200240188027005a357c023802a805b0dec0e986ef1ac201cc6a7402b8062357c64a870f118a333a013c03105be0d6437786ed0ef6353a010cc11184e30dc04286ee803709bc1b68001000600c400d8c031a62002c0108d3d11de07cc631402185520e2c1cf86b5061d006e1b680010006006c3ce86b700420db400082a900361adc0188003010a08241c18377034200ac11b4021806230dc26a83c51929006e1b68001000600c4613801b1b1200840f98c86804300c41b68003184e0174013401b8ece091c3314003800617cc00c400382f600dc001801b1a8a00742f98d26803700dc001801b1a4e0084035401b806e000c03580e50036330c0278d6b005a00340728031002a1b8433d874b0e4611a40da8d73005e35d2035c003006e35dc03781ba806f000c03b806b00ea152c03c85f30006039401880bf006d01e62f98d3a80eb01dc001807480d701dc001806f00d501de00e804f00ee01e400682c280f3000c044806f1ab501de001806f1a9901d62f98d2e80d717cc68d404f8062000c0378d57003a17cc69b400382f6000a013c0cd1b15000e0d885f3000500860d781ab033a09840a2824102f9000e53480270062140450c8035086611541d4806f00d6000c6948c631a7a32d468e838b024e0054129802106e5000e018806b01ca000c0068d5f197a1dcc14a402794d200c4013806f0635009e1b1804f031200c4001806f0112358c01380231abd013e01889150a0210cc50c83a914d201d4072831b0006003465e8d63052a013c6a340758e8601ae6a7801d1a61019e604879d1879007e00f8d5880cb31bc00e8c6080ab152c02a406180c200340058bfc80c334940048c1880a72364029405980b22f540068bda80b300240058c5e80af302c0058d4280ab23ac69a4053836e3462028c06900d900ce0e98032809b082c0d4401d82ca0072008c01117b200545f54011801e0044621404b891a0002017c67b0dda00bc00f829f080a0724028841c808719ec02c8701031901061838233012d0076038801c804b1c843a8873c803b06640018019800a0002001c00300320074004801304de00d40958025008219fc3b686db0e02010c63c831d0112322a021c00900ca01fc63f82330112326a020cc4500ce3122012c1990032007463d805504660224648401d8032000c012800d008200745ed40258032000c0cc8041030a2f74137803502562f6c5f0805300cd006600c8041000601f40068009003a04ac5f68035185207a402b83a90a9601b46168397004a099a00cc047000601040cc80430096069401a80170ce6368c33786df03d200643cd81930752152c123806d054e35fa025c01d0086005c60c803500ce307a021c0170ce6368c01a879b1ae5010602080028033005c00c404194321404221807d057500660f4804d1bba03b46ef40038006002400c804117be00340bd8c86808300640018009033201045ee800d001202345ed4041800600640cc800d02f629a4642401980060064020800d03d20aa40e586eb1b7a36fc2f4806c808300640018009008205ec60e4041801a35b200cc019000606640468089091a002400680e5009600d40f480410085012e004800d009629a403a8c2c809700340254019800600240728199011200642a0817b06650066004800d1ad6361c1bd80350031010650c80410752253200ccc3102f63612001c019000600d464a8c7d06f6022464b4019800600d400b81e900b201aa001c03500060664030808d0112006464481d3010e29a45ed401980ee004c00c80790cce1a944648c4b08aa327a03cca6917c101de33f84af0e960e2c3198c9a80c3323c0e9808717ba1404030867b0dda0cf463d406180c2115403c4003806a022c1378199002e19dc6e480030e3619ec376879b1b0a06d403b408d86b61d32045c0170e6d01e62a58c9280ef19a4036406b8f3e35e2026c01703d21a42023c4d10552105a01fc01717a900e620283f1011500ce36d86ed009900061378000803701e41348987011a13e449e4001800200e40198cf719ba006c1f780351a02074c020829f0b120b3c37a81c90afe091c376848307f21d22019c0330072006c0008007006a00341a2809100d60f1403b80150cfe08f43c5867b0cee1b8c1c583850712122436d8701080a101c1f88b7516e21d942728047046208bc12382510626073c3bc40338072001c01a8ce3071617c42058ce5011e01b200dc03f000e006c0194093801e1e2a019c0331a090176119805c806700d4019405d80120172048c79d195101de3ce8c56803700e40008007006a006c03b86dd0112024a01fcce7000e00d401f4039800200e467f8ce1000e1e7401a8d0c8073122c01c407d892610ea031c38304be07c40ac806280d71e7467d4039806200d424c4031854200c420f8106803734143ce8d148003000400d826f19d5006e000803919b2006c1f78b6116ba001c0358cf30816024401a8cf080d7001c04c8cf10c72))) (q (q (ReplayFast.packedGroup 5 0x9bc636819918de00240188c71081600d42858c728013002463a85f3003a004a004c0a30011006e018801b1aad00ae00e85f3004f01c4009402388221d5449240118e5a190c24686bd0e060042010c5490e4d00660b28026802f0db40014015878a0022009c017002600c46314013802a022400b8c5f0012316c0cc806518ce102c001805900261da401a8c64802b005c0048199002a0192008c4050021005e01880170032066469b4019802e00c41b6802e802f022400b80090032005c0048d2104de34641b68009000a000433380351a3d00660cc8d1a802f02240cc80191a7209bc69780031802002c00b80b880330664001826f002e00640028001091a01543c540198332000c137801700da01240028001091a008433f80190e5e34cc36c80688043018446d82a90a110066246801709a219dc07187010d72101420580111a4900561eb83a103ba109c1ce805b080a0e0c00482bb0ca20f5415185a50b6e175427481f700020abc39e4011855203c40408228801300540048c5d04de34940cc800300c22ff40078011006a34aa008cd27071608f4693400981120054004801104de31e43ce803518fd0046004836d00620054008826f007e1e7401a8d78802300241b68003002a00641378061068a004433d867f00661d2c39180351afa06d46b7401980120054137836d0006018400c8d811ae2013c611401986da000c030802300560db40018c1f18323084205807b0be2018c5f54009802a06640018c7b1836003c00486d51bdd00260cc800904de35aa004c003183600244834015806200540cc80190036323200cc01918c21e040028c4e803309bc0448021008d0056018826f0332000c00a801b007e00bc6178037001e006406689071b210066018801b000630bc025802e802b09bc0cc80030086014c0668021002a003c697803d0cf6006200acbff1802301401e80230716019c11e8345002a2f9a029c1990006014c00780211a5e00f433f8d2f11be34e2029c00300423002021c26f03320224001804309aa006635b801880870084021404f88161cca025c05d1b25011e0188c91190a1b7464640438062309461786dd186501060cc8002807f360c00d8d6c806f00340048c24805f00bc6944013807e003c0098c5a805f006c69b402d855212346eb40298052304a013c26f003a009c1b6800300a601c40168c77004600d4639402d805a006c1b6802a805b0db40018c17004600d4609402b800a012c049402780360db4010c7810031006e002836d000600c4000801b0042300c68e80270062002c1378d30804f00c41b680031806004c023870f04ca318c65a88c51a7d) (ReplayFast.packedGroup 4 0xec017868f0e5a0aa412186bd0071002e00b800b0006015a00fc005003e004c1c580270046250c67840238716008400b8771005e090c02f81cd004623dc60940238716003c35580fd1a91008601880171a8e3044002800b00e233bc00482a9001e14f40114013805609bc0cc80070066001467585f31a32004c0104033806200ac6a74019805633a2008c67f0021004e68c800519d6350c00c836d07de193428e808303c60ea4009402180423542016c199000d00866a183590d0200460cc802c80070db40018bfb00223034010800517e9004619a836d000630340198c130a860db4001874f00222fd2019c50b080a102c017805f048637f402280a6802b028c00a402f80da00bc29e8d20805f00bc2b58050805f06640038d6504de354c1c580311ac200340e9802f0ef6001436d876f19e637546da8579091a09f402684a6805f00c46b08d5300e200240cc80071aca0e2c00784af000a33ca016c72d000f001c0188d56800f001c1378d4c800f001c0168d5a800f35140018071000d00b62058003181e002c3718905003d0096007801f80e20022003cc0f0012003c005801f1a36151c121805f039a19fc01186ab0e960a7c0128006803f303c004800f001619cc6d1867f000a1b8c003840506b2007a009cd4f1a9a00b46a140098112)) (q (ReplayFast.packedGroup 2 0x9c00e80310026000c00680050002351c00c807100820024605800f002100060028013000600340b28071008200240cc80070002006c3b8848d0e1600bc1c580930051000e016800504de004c01380210016007c00b80031816006401284ae800709bc00980270042002c00f80031bfa08f42f8800f0816) (ReplayFast.packedGroup 0 0x150be6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24459 : (runProg 6 (evenMask 217) (s24459,get4 s24459 0) p24459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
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
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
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
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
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
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h89 h99 h116 h119 h121 h125
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u125 (R u119 (R u113 Z2718 113) 119) 125)
  have u55 := (R u119 Z2787 119)
  have u61 := (R u125 Z3105 125)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s24459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4186,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z1210 32),Z5185,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6798,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨Z360,Z4502,Z360,Z360⟩,⟨(R u32 Z1426 32),Z5356,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),(R Z7125 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3328⟩,⟨⟨Z660,Z4931,Z660,Z660⟩,⟨(R u96 Z1606 96),Z5710,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2457 48),Z7448,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3560⟩,⟨⟨(R Z933 u66 66),Z5030,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6344,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2774,(R Z7730 u89 89),Z2774,Z2774⟩,Z3842⟩⟩,⟨⟨⟨Z153,Z4250,Z153,Z153⟩,⟨(R u96 Z1247 96),Z5225,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2170,(R Z6836 u89 89),Z2170,Z2170⟩,(R u125 Z3134 125)⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4614,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u21 Z1471 21),Z5380,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u125 Z2340 125),Z7293,(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3422⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4947,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u96 Z1649 96),Z5902,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2477 112),Z7498,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3639⟩,⟨⟨Z989,Z5063,Z989,Z989⟩,⟨(R u70 Z1968 70),Z6411,(R u70 Z1968 70),(R u70 Z1968 70)⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z3876⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4326,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u74 Z1350 74),Z5264,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2214 u35 35),Z7055,(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3210⟩,⟨⟨Z548,Z4726,Z548,Z548⟩,⟨(R u32 Z1532 32),Z5542,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),Z7330,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3452⟩,⟨⟨Z765,Z4973,Z765,Z765⟩,⟨Z1749,Z6142,Z1749,Z1749⟩,⟨(R u113 Z2554 113),Z7558,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3697⟩,⟨⟨Z1036,Z5082,Z1036,Z1036⟩,⟨(R u119 (R u99 Z2020 99) 119),(R Z6525 u89 89),(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,Z2962,Z4002⟩⟩,⟨⟨⟨Z308,Z4410,Z308,Z308⟩,⟨Z1395,Z5304,Z1395,Z1395⟩,⟨(R u48 Z2249 48),Z7087,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u74 Z606 74),Z4905,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1574 32),Z5665,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2408 48),Z7404,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4999,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6299,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7615,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3760⟩,⟨⟨(R Z1143 u85 85),Z5140,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2064 112),Z6743,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2999,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4202,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1218 32),Z5195,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2141,Z6804,Z2141,Z2141⟩,Z3068⟩,⟨⟨(R u70 Z380 70),Z4518,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u96 Z1440 96),Z5362,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2306,Z7132,Z2306,Z2306⟩,Z3337⟩,⟨⟨(R Z669 u73 73),Z4935,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1630 32),Z5720,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2461 48),Z7465,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3589⟩,⟨⟨(R u51 Z943 51),Z5035,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1929,Z6362,Z1929,Z1929⟩,⟨Z2778,Z7749,Z2778,Z2778⟩,Z3854⟩⟩,⟨⟨⟨Z161,Z4270,Z161,Z161⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5237,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2178 74),Z6843,(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R u125 (R Z3155 u117 117) 125)⟩,⟨⟨Z512,Z4646,Z512,Z512⟩,⟨(R u21 Z1483 21),Z5405,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2349 48),Z7302,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3432⟩,⟨⟨Z736,Z4952,Z736,Z736⟩,⟨(R u96 Z1653 96),Z5976,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),(R Z7515 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3665⟩,⟨⟨(R Z1014 u52 52),Z5067,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1977,Z6422,Z1977,Z1977⟩,(R Z2864 u55 55),Z3880⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4350,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1362,Z5268,Z1362,Z1362⟩,⟨(R u99 Z2224 99),Z7063,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4753,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1546 96),Z5546,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),Z7360,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3460⟩,⟨⟨Z773,Z4978,Z773,Z773⟩,⟨(R (R Z1762 u66 66) u97 97),Z6234,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2558 113),(R Z7583 u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3704⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5092,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z2030,Z6552,Z2030,Z2030⟩,(R (R Z2970 u50 50) u57 57),Z4046⟩⟩,⟨⟨⟨Z334,Z4426,Z334,Z334⟩,⟨Z1406,Z5328,Z1406,Z1406⟩,⟨(R u48 Z2259 48),Z7093,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z622,Z4913,Z622,Z622⟩,⟨(R u32 Z1578 32),Z5671,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R Z7412 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3521⟩,⟨⟨Z895,Z5006,Z895,Z895⟩,⟨(R u116 Z1860 116),Z6321,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2680 116),Z7630,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3764⟩,⟨⟨(R u21 Z1160 21),Z5146,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2073 112),Z6766,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u51 Z3007 51),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4218,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1232 96),Z5199,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2158 u10 10),Z6811,(R Z2158 u10 10),(R Z2158 u10 10)⟩,(R u116 Z3080 116)⟩,⟨⟨(R u70 Z391 70),Z4550,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u96 Z1450 96),Z5367,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2319 u61 61),Z7149,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3385⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4939,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R u32 Z1639 32),Z5744,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2468 48),Z7472,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3616⟩,⟨⟨(R u51 Z956 51),Z5045,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R Z1950 u6 6),Z6374,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R Z2782 u117 117),Z7798,(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4290,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1312,Z5248,Z1312,Z1312⟩,⟨Z2183,Z6858,Z2183,Z2183⟩,(R Z3180 u61 61)⟩,⟨⟨Z529,Z4682,Z529,Z529⟩,⟨(R (R Z1513 u85 85) u89 89),Z5453,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2359 48),Z7310,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3437⟩,⟨⟨Z741,Z4963,Z741,Z741⟩,⟨(R u96 Z1657 96),Z6012,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),Z7524,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3674⟩,⟨⟨(R u116 Z1019 116),Z5071,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u119 (R u99 Z2009 99) 119),Z6441,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,(R u119 Z2869 119),Z3884⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4370,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1372,Z5272,Z1372,Z1372⟩,⟨(R u99 Z2232 99),Z7069,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u125 (R u119 Z3251 119) 125)⟩,⟨⟨(R Z586 u10 10),Z4779,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1556 96),Z5592,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2399,Z7381,Z2399,Z2399⟩,Z3465⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4985,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6266,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u116 Z2667 116),Z7592,(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3716⟩,⟨⟨(R u21 Z1100 21),Z5110,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u48 Z2039 48),Z6680,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2988,Z4066⟩⟩,⟨⟨⟨Z346,Z4458,Z346,Z346⟩,⟨(R Z1410 u89 89),Z5344,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2273 112),Z7100,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3320⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4923,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z5690,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),Z7418,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3528⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5015,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6329,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2750,(R Z7695 u89 89),Z2750,Z2750⟩,Z3823⟩,⟨⟨(R u119 Z1192 119),Z5154,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2084,Z6777,Z2084,Z2084⟩,(R u51 Z3019 51),Z4154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4234,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1241 96),Z5211,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2165,(R Z6829 u89 89),Z2165,Z2165⟩,(R u116 Z3093 116)⟩,⟨⟨(R u74 Z498 74),Z4578,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1457 96),Z5375,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u125 Z2333 125),Z7156,(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3394⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4943,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨(R u96 Z1645 96),Z5776,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),Z7491,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3620⟩,⟨⟨(R Z984 u115 115),Z5058,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u70 Z1959 70),(R Z6406 u89 89),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u119 Z2822 119),Z7824,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4306,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1330 u10 10),Z5260,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2205,Z6866,Z2205,Z2205⟩,(R u125 Z3189 125)⟩,⟨⟨(R Z534 u9 9),Z4706,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1522 32),Z5470,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),(R Z7321 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3446⟩,⟨⟨Z748,Z4969,Z748,Z748⟩,⟨(R (R Z1733 u33 33) u50 50),Z6114,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7543,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3680⟩,⟨⟨(R u116 Z1025 116),Z5076,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u119 (R u99 Z2015 99) 119),(R Z6502 u89 89),(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,(R u116 Z2878 116),Z3982⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z4386,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1377,Z5287,Z1377,Z1377⟩,⟨Z2242,Z7079,Z2242,Z2242⟩,Z3264⟩,⟨⟨(R u74 Z593 74),Z4810,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1560 96),Z5611,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),Z7398,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3493⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4994,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u99 Z1846 99),Z6294,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u116 Z2672 116),Z7607,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3737⟩,⟨⟨(R u70 Z1137 70),Z5133,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u48 Z2048 48),(R Z6737 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z2993 u121 121),Z4086⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4474,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1419 32),Z5349,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2280 112),(R Z7118 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3324⟩,⟨⟨Z648,Z4927,Z648,Z648⟩,⟨(R u96 Z1602 96),Z5704,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2436 112),(R Z7436 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3553⟩,⟨⟨Z924,Z5019,Z924,Z924⟩,⟨Z1899,Z6340,Z1899,Z1899⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7713 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3829⟩,⟨⟨Z1201,Z5173,Z1201,Z1201⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6785,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3035,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4190,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1212 32),Z5186,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6799,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R Z3050 u115 115)⟩,⟨⟨(R Z377 u6 6),Z4506,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u32 Z1430 32),Z5357,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,(R Z7126 u89 89),Z2295,Z2295⟩,Z3331⟩,⟨⟨(R Z665 u73 73),Z4932,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1607 96),Z5711,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),Z7450,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3561⟩,⟨⟨(R Z934 u66 66),Z5031,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨Z2775,Z7741,Z2775,Z2775⟩,Z3845⟩⟩,⟨⟨⟨Z154,Z4258,Z154,Z154⟩,⟨Z1250,Z5230,Z1250,Z1250⟩,⟨(R u74 Z2171 74),(R Z6837 u89 89),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u125 Z3141 125)⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4618,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u21 Z1474 21),Z5394,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u125 Z2341 125),Z7294,(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3424⟩,⟨⟨(R u74 Z716 74),Z4949,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1650 96),Z5958,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),Z7499,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3641⟩,⟨⟨Z990,Z5064,Z990,Z990⟩,⟨(R u70 Z1969 70),Z6412,(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z3877⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4330,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u74 Z1353 74),Z5265,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u99 Z2217 99),(R Z7057 u89 89),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3211⟩,⟨⟨Z557,Z4730,Z557,Z557⟩,⟨(R u32 Z1533 32),Z5543,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),(R Z7345 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3454⟩,⟨⟨Z766,Z4974,Z766,Z766⟩,⟨Z1752,Z6150,Z1752,Z1752⟩,⟨(R u113 Z2555 113),(R Z7578 u89 89),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3699⟩,⟨⟨(R u21 Z1044 21),Z5083,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u99 Z2021 99),Z6538,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2965,Z4006⟩⟩,⟨⟨⟨Z309,Z4414,Z309,Z309⟩,⟨Z1396,Z5305,Z1396,Z1396⟩,⟨(R u48 Z2253 48),Z7088,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z616,Z4907,Z616,Z616⟩,⟨(R u32 Z1575 32),Z5666,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),Z7406,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3515⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5001,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6310,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7616,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3761⟩,⟨⟨Z1148,Z5143,Z1148,Z1148⟩,⟨(R u112 Z2065 112),Z6745,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u51 Z3004 51),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4206,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1219 32),Z5196,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2144,(R Z6807 u89 89),Z2144,Z2144⟩,Z3075⟩,⟨⟨(R u70 Z382 70),Z4530,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u96 Z1444 96),Z5363,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2310,Z7134,Z2310,Z2310⟩,Z3339⟩,⟨⟨(R Z670 u73 73),Z4936,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1631 32),Z5727,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2462 48),Z7466,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3613⟩,⟨⟨(R u51 Z946 51),Z5036,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1930,Z6364,Z1930,Z1930⟩,⟨Z2779,Z7751,Z2779,Z2779⟩,Z3855⟩⟩,⟨⟨⟨Z184,Z4274,Z184,Z184⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5241,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2180 74),Z6845,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u125 (R (R Z3156 u117 117) u121 121) 125)⟩,⟨⟨Z518,Z4662,Z518,Z518⟩,⟨(R Z1489 u61 61),Z5416,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2350 48),Z7304,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3433⟩,⟨⟨Z737,Z4956,Z737,Z737⟩,⟨(R u96 Z1654 96),Z5990,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),(R Z7517 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3666⟩,⟨⟨Z1016,Z5068,Z1016,Z1016⟩,⟨(R (R Z1998 u35 35) u55 55),Z6424,(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,(R (R Z2865 u52 52) u55 55),Z3881⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4358,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1363,Z5269,Z1363,Z1363⟩,⟨(R u99 Z2226 99),Z7065,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R Z3236 u55 55)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4757,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1547 96),Z5548,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),Z7374,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3462⟩,⟨⟨Z774,Z4979,Z774,Z774⟩,⟨(R (R Z1763 u66 66) u97 97),Z6240,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7586 u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3706⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5097,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2032 48),Z6558,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z2971 u50 50) u57 57),Z4050⟩⟩,⟨⟨⟨Z335,Z4430,Z335,Z335⟩,⟨(R Z1407 u89 89),Z5337,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2260 48),(R Z7096 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3317⟩,⟨⟨Z628,Z4916,Z628,Z628⟩,⟨(R u32 Z1579 32),Z5677,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),Z7413,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3522⟩,⟨⟨Z897,Z5007,Z897,Z897⟩,⟨(R u116 Z1863 116),Z6322,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2734,(R Z7689 u89 89),Z2734,Z2734⟩,Z3810⟩,⟨⟨(R u21 Z1162 21),Z5147,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u112 Z2074 112),(R Z6768 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3009,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4222,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1235 96),Z5201,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2159 u10 10),Z6813,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u116 Z3086 116)⟩,⟨⟨(R u70 Z392 70),Z4554,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u96 Z1451 96),Z5368,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u125 Z2327 125),Z7150,(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3388⟩,⟨⟨(R Z694 u10 10),Z4940,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1642 32),Z5745,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2469 48),Z7480,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3617⟩,⟨⟨(R Z957 u17 17),Z5046,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1951,Z6376,Z1951,Z1951⟩,⟨(R Z2783 u117 117),Z7800,(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4294,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1316,Z5253,Z1316,Z1316⟩,⟨Z2189,Z6860,Z2189,Z2189⟩,(R Z3181 u61 61)⟩,⟨⟨Z531,Z4686,Z531,Z531⟩,⟨Z1519,Z5454,Z1519,Z1519⟩,⟨(R u48 Z2360 48),Z7312,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3439⟩,⟨⟨Z742,Z4966,Z742,Z742⟩,⟨(R u96 Z1658 96),Z6018,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2510 113),Z7528,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3675⟩,⟨⟨(R u116 Z1022 116),Z5072,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u99 Z2010 99),Z6442,(R u99 Z2010 99),(R u99 Z2010 99)⟩,(R u119 Z2870 119),Z3885⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4374,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨Z1374,Z5274,Z1374,Z1374⟩,⟨(R u99 Z2233 99),(R Z7071 u89 89),(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u125 (R u119 Z3252 119) 125)⟩,⟨⟨(R Z588 u10 10),Z4802,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1557 96),Z5597,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2401,Z7389,Z2401,Z2401⟩,Z3467⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4991,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6276,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u116 Z2668 116),Z7594,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3719⟩,⟨⟨(R u21 Z1102 21),Z5122,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2041 48),Z6732,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2989,Z4070⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4462,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1412 u89 89),Z5345,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2274 112),Z7102,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3321⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4924,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5692,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),Z7420,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3530⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5016,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6330,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2754,(R Z7707 u89 89),Z2754,Z2754⟩,Z3826⟩,⟨⟨(R u119 Z1193 119),Z5160,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6779,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R Z3022 u57 57),Z4158⟩⟩⟩,⟨⟨⟨⟨Z141,Z4238,Z141,Z141⟩,⟨(R u96 Z1242 96),Z5212,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2166 74),(R Z6831 u89 89),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3094⟩,⟨⟨(R u74 Z501 74),Z4582,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1458 96),Z5376,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u125 Z2335 125),Z7164,(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3395⟩,⟨⟨(R u74 Z703 74),Z4944,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1646 96),Z5787,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2474 112),Z7493,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3632⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5059,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u70 Z1960 70),(R Z6408 u89 89),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u119 Z2823 119),Z7825,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3873⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4310,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1333 u10 10),Z5261,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2208,Z6875,Z2208,Z2208⟩,(R u125 Z3190 125)⟩,⟨⟨(R Z536 u9 9),Z4714,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1523 32),Z5503,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),Z7322,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3447⟩,⟨⟨Z749,Z4970,Z749,Z749⟩,⟨(R (R Z1735 u33 33) u50 50),Z6116,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7544,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3682⟩,⟨⟨(R u116 Z1028 116),Z5077,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u99 Z2016 99),(R Z6504 u89 89),(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2946,Z3986⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4394,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1379,Z5293,Z1379,Z1379⟩,⟨(R u48 Z2243 48),Z7082,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u74 Z595 74),Z4848,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1561 96),Z5612,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),(R Z7400 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3495⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4995,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6296,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 Z2673 116),Z7609,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3756⟩,⟨⟨(R u70 Z1138 70),Z5137,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u48 Z2050 48),Z6738,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z2994 u121 121),Z4094⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4486,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1420 32),Z5351,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),(R Z7120 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3325⟩,⟨⟨Z652,Z4928,Z652,Z652⟩,⟨(R u96 Z1603 96),Z5705,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2437 112),(R Z7439 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3555⟩,⟨⟨Z927,Z5020,Z927,Z927⟩,⟨Z1912,Z6341,Z1912,Z1912⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7716 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3830⟩,⟨⟨(R u32 Z1203 32),Z5178,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2110,Z6793,Z2110,Z2110⟩,Z3044,Z4174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4194,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1215 32),Z5193,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2136,Z6801,Z2136,Z2136⟩,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨Z378,Z4510,Z378,Z378⟩,⟨(R u32 Z1431 32),Z5358,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2300,Z7129,Z2300,Z2300⟩,Z3333⟩,⟨⟨(R Z666 u73 73),Z4933,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1608 96),Z5712,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2459 48),Z7451,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3564⟩,⟨⟨Z936,Z5033,Z936,Z936⟩,⟨Z1925,Z6352,Z1925,Z1925⟩,⟨Z2776,Z7743,Z2776,Z2776⟩,Z3848⟩⟩,⟨⟨⟨Z158,Z4262,Z158,Z158⟩,⟨Z1255,Z5235,Z1255,Z1255⟩,⟨(R u74 Z2172 74),Z6840,(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R u125 (R (R Z3152 u117 117) u121 121) 125)⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4626,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u21 Z1477 21),Z5397,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2343,Z7297,Z2343,Z2343⟩,Z3425⟩,⟨⟨Z724,Z4950,Z724,Z724⟩,⟨(R u96 Z1651 96),Z5970,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),(R Z7512 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3661⟩,⟨⟨Z992,Z5065,Z992,Z992⟩,⟨(R u70 Z1970 70),Z6418,(R u70 Z1970 70),(R u70 Z1970 70)⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z3878⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4334,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R Z1355 u89 89),Z5266,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2219,Z7058,Z2219,Z2219⟩,(R (R Z3233 u55 55) u61 61)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4736,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),Z5544,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R Z7348 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3455⟩,⟨⟨Z771,Z4976,Z771,Z771⟩,⟨Z1755,Z6152,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z7580 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3701⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5087,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u119 (R u99 Z2022 99) 119),Z6540,(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,(R (R Z2967 u50 50) u57 57),Z4026⟩⟩,⟨⟨⟨Z310,Z4418,Z310,Z310⟩,⟨Z1403,Z5306,Z1403,Z1403⟩,⟨(R u48 Z2254 48),Z7090,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z618,Z4910,Z618,Z618⟩,⟨(R u32 Z1576 32),Z5667,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2410 48),Z7408,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3517⟩,⟨⟨Z883,Z5002,Z883,Z883⟩,⟨(R u116 Z1856 116),Z6312,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7624,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3762⟩,⟨⟨(R u21 Z1149 21),Z5144,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2067 112),Z6746,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3005,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4210,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1221 32),Z5197,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2150,Z6808,Z2150,Z2150⟩,(R Z3077 u52 52)⟩,⟨⟨(R u70 Z383 70),Z4534,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u96 Z1445 96),Z5365,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,Z7145,Z2313,Z2313⟩,Z3341⟩,⟨⟨Z671,Z4937,Z671,Z671⟩,⟨(R u32 Z1632 32),Z5733,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2463 48),Z7469,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3614⟩,⟨⟨(R u51 Z954 51),Z5042,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1932,Z6370,Z1932,Z1932⟩,⟨Z2780,Z7752,Z2780,Z2780⟩,Z3858⟩⟩,⟨⟨⟨Z186,Z4278,Z186,Z186⟩,⟨Z1307,Z5242,Z1307,Z1307⟩,⟨(R u74 Z2181 74),Z6846,(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R u125 (R (R Z3157 u117 117) u121 121) 125)⟩,⟨⟨Z519,Z4666,Z519,Z519⟩,⟨(R u125 Z1502 125),Z5434,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u48 Z2351 48),Z7305,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3434⟩,⟨⟨Z739,Z4958,Z739,Z739⟩,⟨(R u96 Z1655 96),Z5992,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),(R Z7520 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3668⟩,⟨⟨Z1017,Z5069,Z1017,Z1017⟩,⟨(R Z2001 u55 55),Z6430,(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R Z2866 u52 52),Z3882⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4362,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1368,Z5270,Z1368,Z1368⟩,⟨(R u99 Z2229 99),Z7066,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R u125 (R u119 Z3248 119) 125)⟩,⟨⟨Z565,Z4763,Z565,Z565⟩,⟨(R u96 Z1548 96),Z5549,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),Z7375,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3463⟩,⟨⟨Z775,Z4981,Z775,Z775⟩,⟨(R u99 Z1796 99),Z6254,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u116 Z2665 116),Z7589,(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3708⟩,⟨⟨Z1095,Z5100,Z1095,Z1095⟩,⟨(R u48 Z2035 48),Z6604,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2984,Z4054⟩⟩,⟨⟨⟨Z336,Z4434,Z336,Z336⟩,⟨(R Z1408 u89 89),Z5340,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2261 48),Z7097,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3318⟩,⟨⟨Z634,Z4921,Z634,Z634⟩,⟨(R u32 Z1580 32),Z5679,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),Z7415,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3524⟩,⟨⟨Z900,Z5013,Z900,Z900⟩,⟨Z1871,Z6323,Z1871,Z1871⟩,⟨Z2748,(R Z7690 u89 89),Z2748,Z2748⟩,Z3813⟩,⟨⟨(R u119 Z1181 119),Z5151,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2076 112),Z6769,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u51 Z3016 51),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4226,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1236 96),Z5203,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2162 u10 10),Z6815,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u116 Z3087 116)⟩,⟨⟨Z404,Z4562,Z404,Z404⟩,⟨(R u96 Z1452 96),Z5373,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u125 Z2331 125),Z7153,(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3392⟩,⟨⟨(R Z695 u6 6),Z4941,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1643 96),Z5746,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2471 48),Z7481,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3618⟩,⟨⟨Z967,Z5055,Z967,Z967⟩,⟨(R u70 Z1954 70),Z6390,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R Z2785 u117 117),Z7809,(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4298,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1325,Z5257,Z1325,Z1325⟩,⟨Z2193,Z6861,Z2193,Z2193⟩,(R Z3182 u61 61)⟩,⟨⟨Z532,Z4690,Z532,Z532⟩,⟨(R u32 Z1520 32),Z5466,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),Z7313,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3443⟩,⟨⟨Z743,Z4967,Z743,Z743⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117) u121 121),Z7529,(R (R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117) u121 121),(R (R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117) u121 121)⟩,Z3677⟩,⟨⟨Z1023,Z5074,Z1023,Z1023⟩,⟨(R u119 Z2013 119),(R Z6494 u89 89),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u119 (R u116 Z2872 116) 119),Z3886⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4378,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨Z1375,Z5275,Z1375,Z1375⟩,⟨(R u99 Z2235 99),Z7072,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u125 Z3253 125)⟩,⟨⟨Z590,Z4807,Z590,Z590⟩,⟨(R u96 Z1558 96),Z5603,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),Z7390,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3488⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4992,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6285,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u116 Z2670 116),Z7595,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3733⟩,⟨⟨(R Z1121 u6 6),Z5127,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u48 Z2045 48),Z6734,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z2990,Z4074⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4466,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1413,Z5346,Z1413,Z1413⟩,⟨(R u112 Z2275 112),Z7104,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3322⟩,⟨⟨Z646,Z4925,Z646,Z646⟩,⟨(R u96 Z1600 96),Z5699,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2434 112),Z7421,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3531⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5017,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6331,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7709 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3827⟩,⟨⟨(R u119 Z1194 119),Z5167,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6780,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3031,Z4162⟩⟩⟩,⟨⟨⟨⟨Z146,Z4242,Z146,Z146⟩,⟨(R u96 Z1244 96),Z5217,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2167,(R Z6832 u89 89),Z2167,Z2167⟩,(R u116 Z3098 116)⟩,⟨⟨(R u74 Z504 74),Z4586,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1463,Z5377,Z1463,Z1463⟩,⟨(R u125 Z2337 125),Z7165,(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3397⟩,⟨⟨(R u74 Z704 74),Z4945,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1647 96),Z5883,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2475 112),Z7494,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3635⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5060,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u70 Z1963 70),Z6409,(R u70 Z1963 70),(R u70 Z1963 70)⟩,(R u119 Z2833 119),Z3874⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4314,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u74 Z1347 74),Z5262,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2210 u35 35),Z6876,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u125 Z3191 125)⟩,⟨⟨(R Z538 u9 9),Z4718,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1530 32),Z5511,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),Z7325,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3449⟩,⟨⟨Z761,Z4971,Z761,Z761⟩,⟨(R (R Z1736 u33 33) u50 50),Z6118,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7547,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3684⟩,⟨⟨(R u116 Z1031 116),Z5078,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2018,(R Z6515 u89 89),Z2018,Z2018⟩,Z2958,Z3994⟩⟩,⟨⟨⟨Z300,Z4398,Z300,Z300⟩,⟨Z1380,Z5298,Z1380,Z1380⟩,⟨(R u48 Z2247 48),(R Z7084 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z600,Z4854,Z600,Z600⟩,⟨Z1572,Z5653,Z1572,Z1572⟩,⟨(R u48 Z2406 48),Z7401,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3496⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4996,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6297,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u116 Z2674 116),Z7610,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3758⟩,⟨⟨(R u70 Z1140 70),Z5138,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u112 Z2058 112),Z6740,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z2996 u121 121),Z4098⟩⟩,⟨⟨⟨Z353,Z4490,Z353,Z353⟩,⟨(R u32 Z1424 32),Z5353,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2285 112),(R Z7121 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3326⟩,⟨⟨Z653,Z4929,Z653,Z653⟩,⟨(R u96 Z1604 96),Z5706,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2453,Z7445,Z2453,Z2453⟩,Z3557⟩,⟨⟨(R Z930 u66 66),Z5021,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6342,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2771,(R Z7724 u89 89),Z2771,Z2771⟩,Z3831⟩,⟨⟨(R u32 Z1206 32),Z5183,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6795 u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R (R Z3046 u115 115) u121 121),Z4178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z4198,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨(R u32 Z1216 32),Z5194,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2138,Z6803,Z2138,Z2138⟩,Z3056⟩,⟨⟨(R Z379 u6 6),Z4514,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1432 32),Z5360,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2304,Z7130,Z2304,Z2304⟩,Z3335⟩,⟨⟨(R Z667 u73 73),Z4934,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1628 32),Z5714,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2460 48),Z7461,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3566⟩,⟨⟨Z941,Z5034,Z941,Z941⟩,⟨Z1927,(R Z6359 u89 89),Z1927,Z1927⟩,⟨Z2777,Z7745,Z2777,Z2777⟩,Z3852⟩⟩,⟨⟨⟨Z159,Z4266,Z159,Z159⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5236,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2177 74),Z6841,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u125 (R (R Z3153 u117 117) u121 121) 125)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4642,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u21 Z1480 21),Z5403,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2348,Z7299,Z2348,Z2348⟩,Z3427⟩,⟨⟨Z735,Z4951,Z735,Z735⟩,⟨(R u96 Z1652 96),Z5974,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),(R Z7514 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3663⟩,⟨⟨Z1001,Z5066,Z1001,Z1001⟩,⟨Z1971,Z6421,Z1971,Z1971⟩,Z2840,Z3879⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4346,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1360,Z5267,Z1360,Z1360⟩,⟨(R u99 Z2223 99),Z7060,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R Z3234 u61 61)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4751,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1535 32),Z5545,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),(R Z7351 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3456⟩,⟨⟨Z772,Z4977,Z772,Z772⟩,⟨(R (R Z1761 u66 66) u97 97),Z6162,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2557 113),(R Z7581 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3703⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5091,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u119 Z2023 119),Z6542,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R (R Z2968 u50 50) u57 57),Z4042⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4422,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1404,Z5327,Z1404,Z1404⟩,⟨(R u48 Z2255 48),Z7092,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z621,Z4911,Z621,Z621⟩,⟨(R u32 Z1577 32),Z5669,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2411 48),Z7409,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3519⟩,⟨⟨Z894,Z5004,Z894,Z894⟩,⟨Z1859,Z6318,Z1859,Z1859⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7625,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3763⟩,⟨⟨(R u21 Z1151 21),Z5145,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2070 112),Z6765,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3006,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4214,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1229 96),Z5198,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2153,Z6810,Z2153,Z2153⟩,(R Z3078 u52 52)⟩,⟨⟨Z389,Z4542,Z389,Z389⟩,⟨(R u96 Z1446 96),Z5366,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2318 u61 61),Z7147,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3384⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4938,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u32 Z1635 32),Z5743,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2466 48),Z7471,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3615⟩,⟨⟨(R u51 Z955 51),Z5044,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R Z1948 u6 6),Z6372,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R Z2781 u117 117),Z7760,(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3859⟩⟩,⟨⟨⟨Z187,Z4282,Z187,Z187⟩,⟨Z1309,Z5247,Z1309,Z1309⟩,⟨(R u74 Z2182 74),Z6856,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3158⟩,⟨⟨Z522,Z4670,Z522,Z522⟩,⟨(R u125 Z1508 125),Z5440,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u48 Z2352 48),Z7307,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3436⟩,⟨⟨Z740,Z4960,Z740,Z740⟩,⟨(R u96 Z1656 96),Z5998,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),Z7523,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3670⟩,⟨⟨Z1018,Z5070,Z1018,Z1018⟩,⟨(R u119 Z2006 119),Z6437,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R u119 (R u116 Z2867 116) 119),Z3883⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4366,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1370,Z5271,Z1370,Z1370⟩,⟨(R u99 Z2230 99),Z7068,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u125 Z3250 125)⟩,⟨⟨Z574,Z4773,Z574,Z574⟩,⟨(R u96 Z1549 96),Z5588,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),Z7378,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3464⟩,⟨⟨Z777,Z4983,Z777,Z777⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z6262,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u116 Z2666 116),Z7590,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3710⟩,⟨⟨(R u21 Z1096 21),Z5105,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u48 Z2038 48),Z6620,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2985,Z4058⟩⟩,⟨⟨⟨Z341,Z4446,Z341,Z341⟩,⟨(R Z1409 u89 89),Z5342,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2269 112),Z7099,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3319⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4922,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z5686,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),Z7416,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3525⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5014,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1873,Z6324,Z1873,Z1873⟩,⟨Z2749,(R Z7692 u89 89),Z2749,Z2749⟩,Z3816⟩,⟨⟨(R u119 Z1184 119),Z5152,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2083,Z6776,Z2083,Z2083⟩,Z3018,Z4150⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4230,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1238 96),Z5205,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2164,Z6816,Z2164,Z2164⟩,(R u116 Z3092 116)⟩,⟨⟨(R u74 Z497 74),Z4566,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1456 96),Z5374,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2332,Z7155,Z2332,Z2332⟩,Z3393⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4942,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u96 Z1644 96),Z5771,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2472 112),Z7486,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3619⟩,⟨⟨(R Z983 u67 67),Z5057,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R u70 Z1957 70),Z6394,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u119 Z2821 119),Z7815,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3866⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4302,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1328 u10 10),Z5258,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2202,Z6864,Z2202,Z2202⟩,Z3184⟩,⟨⟨(R Z533 u9 9),Z4702,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1521 32),Z5467,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),Z7318,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3445⟩,⟨⟨Z747,Z4968,Z747,Z747⟩,⟨Z1723,Z6110,Z1723,Z1723⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7539,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3679⟩,⟨⟨(R u116 Z1024 116),Z5075,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u99 Z2014 99),(R Z6495 u89 89),(R u99 Z2014 99),(R u99 Z2014 99)⟩,(R u119 (R u116 Z2873 116) 119),Z3978⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4382,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨Z1376,Z5280,Z1376,Z1376⟩,⟨Z2238,Z7077,Z2238,Z2238⟩,(R u119 Z3254 119)⟩,⟨⟨(R Z591 u10 10),Z4808,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1559 96),Z5610,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),Z7395,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3491⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4993,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,Z6287,Z1818,Z1818⟩,⟨(R u116 Z2671 116),Z7605,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3735⟩,⟨⟨(R u70 Z1133 70),Z5128,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u48 Z2047 48),Z6735,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2992,Z4082⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4470,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1414 32),Z5347,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2279 112),Z7105,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3323⟩,⟨⟨Z647,Z4926,Z647,Z647⟩,⟨(R u96 Z1601 96),Z5702,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),(R Z7434 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3533⟩,⟨⟨Z920,Z5018,Z920,Z920⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6332,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7710 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3828⟩,⟨⟨(R Z1195 u85 85),Z5170,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6783,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3032,Z4166⟩⟩⟩,⟨⟨⟨⟨Z152,Z4246,Z152,Z152⟩,⟨(R u96 Z1245 96),Z5224,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2169 74),(R Z6834 u89 89),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3101⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4610,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1466,Z5379,Z1466,Z1466⟩,⟨(R u125 Z2338 125),Z7170,(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3399⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4946,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨(R u96 Z1648 96),Z5895,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2476 112),Z7496,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3637⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5062,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u70 Z1966 70),Z6410,(R u70 Z1966 70),(R u70 Z1966 70)⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4322,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u74 Z1349 74),Z5263,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2212,Z7054,Z2212,Z2212⟩,Z3201⟩,⟨⟨Z545,Z4722,Z545,Z545⟩,⟨(R u32 Z1531 32),Z5537,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),Z7329,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3451⟩,⟨⟨Z762,Z4972,Z762,Z762⟩,⟨(R (R Z1737 u33 33) u50 50),Z6130,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2553 113),Z7550,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3688⟩,⟨⟨(R u116 Z1035 116),Z5080,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u119 Z2019 119),(R Z6523 u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z2959,Z3998⟩⟩,⟨⟨⟨Z305,Z4406,Z305,Z305⟩,⟨Z1394,Z5303,Z1394,Z1394⟩,⟨(R u48 Z2248 48),Z7085,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z601,Z4904,Z601,Z601⟩,⟨(R u32 Z1573 32),Z5658,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2407 48),Z7403,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3500⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4997,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u99 Z1851 99),Z6298,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7613,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3759⟩,⟨⟨(R u70 Z1141 70),Z5139,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u112 Z2061 112),Z6741,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z2997 u121 121),Z4114⟩⟩,⟨⟨⟨Z359,Z4494,Z359,Z359⟩,⟨(R u32 Z1425 32),Z5355,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),(R Z7123 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3327⟩,⟨⟨Z654,Z4930,Z654,Z654⟩,⟨(R u96 Z1605 96),Z5707,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2456 48),Z7446,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3559⟩,⟨⟨(R Z932 u66 66),Z5029,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6343,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2773,(R Z7725 u89 89),Z2773,Z2773⟩,Z3832⟩,⟨⟨(R u32 Z1209 32),Z5184,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6796,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R (R Z3047 u115 115) u121 121),Z4182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24459 ok24459)
