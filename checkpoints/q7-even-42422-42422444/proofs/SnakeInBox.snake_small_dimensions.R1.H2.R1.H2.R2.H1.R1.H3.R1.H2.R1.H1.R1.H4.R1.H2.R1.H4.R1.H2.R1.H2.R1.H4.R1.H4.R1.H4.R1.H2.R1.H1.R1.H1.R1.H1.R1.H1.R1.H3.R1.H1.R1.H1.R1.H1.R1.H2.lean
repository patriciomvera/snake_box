import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28746 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1134993975838007326) (lf 548875) (lf 548875)) (node (lf 11879702701) (lf 9076897037348888281096) (lf 11879702701) (lf 11879702701)) (node (lf 5973385241) (lf 8560181047596826542106) (lf 5973385241) (lf 5973385241)) (lf 3490065)) (node (node (lf 25840603750411) (lf 981891933230809140) (lf 25840603750411) (lf 25840603750411)) (node (lf 1531963) (lf 882783596854001678) (lf 1531963) (lf 1531963)) (node (lf 136905372803273) (lf 1126035154961088548) (lf 136905372803273) (lf 136905372803273)) (lf 3260741)) (node (node (lf 84628054252200188107194376) (lf 1144031966183538774) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 104466222612656) (lf 7248166932) (lf 104466222612656) (lf 104466222612656)) (node (lf 16846348531) (lf 9002902928456405270596) (lf 16846348531) (lf 16846348531)) (lf 3309941)) (node (node (lf 1384489) (lf 1125984577896005658) (lf 1384489) (lf 1384489)) (node (lf 15973605518) (lf 9002893895968383074326) (lf 15973605518) (lf 15973605518)) (lf 140204578791643) (lf 783709902542848024))) (node (node (node (lf 40133852274697) (lf 981891932425502760) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325255864371) (lf 7748326142271943819276) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794253) (lf 9224480007033692536858) (lf 1794253) (lf 1794253)) (lf 3277083)) (node (node (lf 9346855575561) (lf 918836589504331834) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548349) (lf 137448483930126) (lf 1548349) (lf 1548349)) (node (lf 16779165931) (lf 945864778902454310) (lf 16779165931) (lf 16779165931)) (lf 3162451)) (node (node (lf 10404369013426501148682) (lf 6641539518842936737816) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 125908377215173) (lf 16778215444) (lf 125908377215173) (lf 125908377215173)) (node (lf 9298276040563618513108) (lf 115462009143366) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3277179)) (node (node (lf 3154485259) (lf 630578721870413832) (lf 3154485259) (lf 3154485259)) (node (lf 118211795902611) (lf 8560235088593331830806) (lf 118211795902611) (lf 118211795902611)) (lf 139105000128700) (lf 981891931351760920))) (node (node (node (lf 1812045835) (lf 963864889196724268) (lf 1812045835) (lf 1812045835)) (node (lf 30239992635415) (lf 1071933684510507020) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376054815) (lf 137447141163044) (lf 6376054815) (lf 6376054815)) (lf 3326245)) (node (node (lf 115459056910483) (lf 1135017065582231619) (lf 115459056910483) (lf 115459056910483)) (node (lf 12684992669) (lf 84665750994964) (lf 12684992669) (lf 12684992669)) (node (lf 13503584177088541573198) (lf 1108019656671526950) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3408225)) (node (node (lf 10537361549) (lf 6862999537914772619308) (lf 10537361549) (lf 10537361549)) (node (lf 1646665) (lf 7305604289999667413014) (lf 1646665) (lf 1646665)) (node (lf 136905775308983) (lf 127557442535506) (lf 136905775308983) (lf 136905775308983)) (lf 102265520676922)) (node (node (lf 3020201997) (lf 9224047651573859532808) (lf 3020201997) (lf 3020201997)) (node (lf 48933972254741) (lf 9224480004834669281302) (lf 48933972254741) (lf 48933972254741)) (lf 1056889) (lf 819744752848519196))) (node (node (node (lf 9887797121270329483274) (lf 963877534318641198) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825639449) (lf 9224470992137856385036) (lf 3825639449) (lf 3825639449)) (node (lf 16443580645) (lf 15972810788) (lf 16443580645) (lf 16443580645)) (lf 3195187)) (node (node (lf 118208171548823) (lf 1135020364117164099) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325087) (lf 130849265975316) (lf 12819325087) (lf 12819325087)) (node (lf 1974385) (lf 16509747250) (lf 1974385) (lf 1974385)) (lf 3309929)) (node (node (lf 104464276209806) (lf 7527091336166825705524) (lf 104464276209806) (lf 104464276209806)) (node (lf 127556839325892) (lf 1107967979624366102) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905708437688) (lf 135255903092846) (lf 136905708437688) (lf 136905708437688)) (lf 954852740864573456)) (node (node (lf 61026049777679) (lf 107761266884616) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 882790193923768346) (lf 65426780905495) (lf 65426780905495)) (lf 3514795) (lf 1144000075715338268)))) (node (node (node (node (lf 1335429) (lf 810740302842593320) (lf 1335429) (lf 1335429)) (node (lf 11879686313) (lf 9224011624975863758860) (lf 11879686313) (lf 11879686313)) (node (lf 67626341195859) (lf 130852219371546) (lf 67626341195859) (lf 67626341195859)) (lf 3326229)) (node (node (lf 9961593097067841052682) (lf 1116991671687995444) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4228341787) (lf 1107963581577969678) (lf 4228341787) (lf 4228341787)) (node (lf 1117024664621449416) (lf 115454224252966) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3211591)) (node (node (lf 12349284502) (lf 1144034163059310682) (lf 12349284502) (lf 12349284502)) (node (lf 680003) (lf 107759387836436) (lf 680003) (lf 680003)) (node (lf 68727597867093) (lf 13154222148) (lf 68727597867093) (lf 68727597867093)) (lf 3252619)) (node (node (lf 57727112241189) (lf 137447141163041) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465169) (lf 7748524306153106620438) (lf 5436465169) (lf 5436465169)) (lf 9372081034555501002938) (lf 837759151089598488))) (node (node (node (lf 84122371432581) (lf 1134999473396146216) (lf 84122371432581) (lf 84122371432581)) (node (lf 64324987412517) (lf 891789696731217932) (lf 64324987412517) (lf 64324987412517)) (node (lf 2072789) (lf 115454224154660) (lf 2072789) (lf 2072789)) (lf 3440925)) (node (node (lf 82209907429036952849072136) (lf 963872585778118714) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074909) (lf 82465788182548) (lf 4094074909) (lf 4094074909)) (node (lf 59930564993069) (lf 14093533222) (lf 59930564993069) (lf 59930564993069)) (lf 3342675)) (node (node (lf 120409073901723) (lf 6641611576436974796824) (lf 120409073901723) (lf 120409073901723)) (node (lf 8412634141899923931268) (lf 1098993765584617492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2023543) (lf 134153707094086) (lf 2023543) (lf 2023543)) (lf 3441021)) (node (node (lf 7181017099) (lf 74769206771720) (lf 7181017099) (lf 7181017099)) (node (lf 133605092909203) (lf 9224317875248083648534) (lf 133605092909203) (lf 133605092909203)) (lf 115457138711704186097745982) (lf 1134990677303123992))) (node (node (node (lf 221195) (lf 1116987276527599660) (lf 221195) (lf 221195)) (node (lf 65424633159703) (lf 882782500026875916) (lf 65424633159703) (lf 65424633159703)) (node (lf 876611) (lf 1098986069003108388) (lf 876611) (lf 876611)) (lf 3260711)) (node (node (lf 46732801187861) (lf 1080976071694614604) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341815) (lf 945840589646282772) (lf 4228341815) (lf 4228341815)) (node (lf 140203907735787) (lf 1126007667169984562) (lf 140203907735787) (lf 140203907735787)) (lf 3514795)) (node (node (lf 1302559) (lf 7822230229749414133804) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 8781343815899115896854) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117028513516011702) (lf 135254024044626) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 734172510832263184)) (node (node (lf 59926403915789) (lf 8559982879317617229832) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916741) (lf 945840589646364698) (lf 14295916741) (lf 14295916741)) (lf 3195139) (lf 918820090991370268))) (node (node (node (lf 95118293082253) (lf 819754099167117364) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639513) (lf 891790796242714638) (lf 8120639513) (lf 8120639513)) (node (lf 66528037642313) (lf 115455969345572) (lf 66528037642313) (lf 66528037642313)) (lf 3326259)) (node (node (lf 963870386017198226) (lf 1080980466318344259) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114325175) (lf 107756703236116) (lf 17114325175) (lf 17114325175)) (node (lf 111225898279995991999184944) (lf 1071972167417741362) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3211631)) (node (node (lf 270361) (lf 9150404814656219037748) (lf 270361) (lf 270361)) (node (lf 59928820162629) (lf 10066640918) (lf 59928820162629) (lf 59928820162629)) (node (lf 69827377979499) (lf 137455463252086) (lf 69827377979499) (lf 69827377979499)) (lf 963877532305375248)) (node (node (lf 104465417232526) (lf 108860778528776) (lf 104465417232526) (lf 104465417232526)) (node (lf 135804116164759) (lf 1044919782925025306) (lf 135804116164759) (lf 135804116164759)) (lf 3227913) (lf 878300893987373086)))) (node (node (node (node (lf 1335443) (lf 918826693899681832) (lf 1335443) (lf 1335443)) (node (lf 16174686377) (lf 76973061865484) (lf 16174686377) (lf 16174686377)) (node (lf 1558297154224275482) (lf 8560235090792355086362) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326231)) (node (node (lf 113810124972175) (lf 837769597188259894) (lf 113810124972175) (lf 113810124972175)) (node (lf 67623924949019) (lf 108861181181966) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925227) (lf 135247849472038) (lf 1925227) (lf 1925227)) (lf 3424585)) (node (node (lf 32437673631771) (lf 1135043456478969976) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 1098987168514752532) (lf 1613893) (lf 1613893)) (node (lf 1675407239156768820) (lf 137452107808836) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3408249)) (node (node (lf 57727112224777) (lf 14093533217) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965257) (lf 9224263832052555104278) (lf 7583965257) (lf 7583965257)) (lf 2072701) (lf 918823944382414872))) (node (node (node (lf 110512261177481) (lf 878300894926897196) (lf 110512261177481) (lf 110512261177481)) (node (lf 16376070325) (lf 1098955282677268492) (lf 16376070325) (lf 16376070325)) (node (lf 2072733) (lf 134148203528228) (lf 2072733) (lf 2072733)) (lf 3359007)) (node (node (lf 792713258540826760) (lf 1080966172667043898) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8389107741) (lf 945838390622994452) (lf 8389107741) (lf 8389107741)) (node (lf 68726792233005) (lf 16375513126) (lf 68726792233005) (lf 68726792233005)) (lf 3359063)) (node (node (lf 8043618172539877081226) (lf 6641602571436743295004) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 47834058006599) (lf 1099005860212703252) (lf 47834058006599) (lf 47834058006599)) (node (lf 1684415537923154006) (lf 9076743949046417866822) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3359103)) (node (node (lf 7181131787) (lf 9126969352) (lf 7181131787) (lf 7181131787)) (node (lf 8929206032956583854226) (lf 9224416954439885979670) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 140204578824383) (lf 756694358065217564))) (node (node (node (lf 84671925944459) (lf 1144008874291871788) (lf 84671925944459) (lf 84671925944459)) (node (lf 104465954168982) (lf 127552744914956) (lf 104465954168982) (lf 104465954168982)) (node (lf 1876163) (lf 108858899480612) (lf 1876163) (lf 1876163)) (lf 3195179)) (node (node (lf 47830836387863) (lf 1135019264605519939) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309039) (lf 2550431764) (lf 4228309039) (lf 4228309039)) (node (lf 132507191861423) (lf 1098987168514752562) (lf 132507191861423) (lf 132507191861423)) (lf 3228003)) (node (node (lf 86441664369572614550798350) (lf 9150395803058917769260) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 99135164195684672269221896) (lf 82466727821334) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528306077785) (lf 134155988795496) (lf 66528306077785) (lf 66528306077785)) (lf 774708755769425936)) (node (node (lf 103365905588364) (lf 1071931485487136776) (lf 103365905588364) (lf 103365905588364)) (node (lf 134154714497220) (lf 882790193923670042) (lf 134154714497220) (lf 134154714497220)) (lf 3260675) (lf 981874339434151964))) (node (node (node (lf 7527046280383705464964) (lf 918833285130903604) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622839) (lf 5682272792713718054926) (lf 16711622839) (lf 16711622839)) (node (lf 1621361844068098120) (lf 1071984262045827108) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3408193)) (node (node (lf 13745439023113) (lf 1135023665269669972) (lf 13745439023113) (lf 13745439023113)) (node (lf 1056831) (lf 7248068628) (lf 1056831) (lf 1056831)) (node (lf 132507192074417) (lf 1071984262045827122) (lf 132507192074417) (lf 132507192074417)) (lf 3342703)) (node (node (lf 160531650773029) (lf 9127862280) (lf 160531650773029) (lf 160531650773029)) (node (lf 13758922892) (lf 891795194289471510) (lf 13758922892) (lf 13758922892)) (node (lf 69827243630683) (lf 1099005860212736104) (lf 69827243630683) (lf 69827243630683)) (lf 1134986279256612880)) (node (node (lf 3288719401) (lf 127552476479496) (lf 3288719401) (lf 3288719401)) (node (lf 135254360342678) (lf 1125984577425653786) (lf 135254360342678) (lf 135254360342678)) (lf 3244301) (lf 918823944785068062)))) (node (node (node (node (lf 13221568645) (lf 954855485616971816) (lf 13221568645) (lf 13221568645)) (node (lf 168228903354419) (lf 82472767504396) (lf 168228903354419) (lf 168228903354419)) (node (lf 16846119067) (lf 1098962979259252762) (lf 16846119067) (lf 16846119067)) (lf 3490073)) (node (node (lf 927828394321764490) (lf 981884785264377910) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 104466222637210) (lf 9530343438) (lf 104466222637210) (lf 104466222637210)) (node (lf 8255299691) (lf 107759387836454) (lf 8255299691) (lf 8255299691)) (lf 3359055)) (node (node (lf 50031738740763) (lf 1144052852273938499) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459212463857246274) (lf 884756) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 139104933028021) (lf 1098986069003436100) (lf 139104933028021) (lf 139104933028021)) (lf 3539321)) (node (node (lf 127555161366664) (lf 5682227753418909384712) (lf 127555161366664) (lf 127555161366664)) (node (lf 1522263958689046594) (lf 130851950936086) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 14020102025498824900668) (lf 954846689523949592))) (node (node (node (lf 900812294115631236) (lf 918828887084392492) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 31339772796951) (lf 76973062012940) (lf 31339772796951) (lf 31339772796951)) (node (lf 8523604059) (lf 7248166948) (lf 8523604059) (lf 8523604059)) (lf 3195173)) (node (node (lf 96766755176584) (lf 1144016570873266234) (lf 96766755176584) (lf 96766755176584)) (node (lf 16980091067) (lf 1098960780235292692) (lf 16980091067) (lf 16980091067)) (node (lf 1957999) (lf 1108000964973576230) (lf 1957999) (lf 1957999)) (lf 3440987)) (node (node (lf 10478020867438799962132) (lf 7822230227550390878248) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 118211393167559) (lf 137447141638164) (lf 118211393167559) (lf 118211393167559)) (node (lf 140204444672243) (lf 9003083073541012045894) (lf 140204444672243) (lf 140204444672243)) (lf 3539327)) (node (node (lf 1342130966965354506) (lf 82472499068936) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 64327403610195) (lf 9076870023447705403414) (lf 64327403610195) (lf 64327403610195)) (lf 140204511707326) (lf 783712101566103580))) (node (node (node (lf 42333143965709) (lf 918829992434565166) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515577) (lf 137448349712396) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 1126008766681628708) (lf 1925283) (lf 1925283)) (lf 3326251)) (node (node (lf 1252047977422454807) (lf 981897974504865859) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8523341871) (lf 294932) (lf 8523341871) (lf 8523341871)) (node (lf 1144046262788374702) (lf 15570108466) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3178857)) (node (node (lf 105014031999119) (lf 9150539918246993887276) (lf 105014031999119) (lf 105014031999119)) (node (lf 128106595147973) (lf 945838390623109142) (lf 128106595147973) (lf 128106595147973)) (node (lf 113643749955257345633878072) (lf 16375513196) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 810727102260609040)) (node (node (lf 4228243495) (lf 9127215112) (lf 4228243495) (lf 4228243495)) (node (lf 65426781003847) (lf 84669643407386) (lf 65426781003847) (lf 65426781003847)) (lf 3326211) (lf 1116982328255512604))) (node (node (node (lf 1171471) (lf 954870335466537012) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 84671925010446) (lf 12416524441) (lf 12416524441)) (node (lf 136905372803301) (lf 137447141638180) (lf 136905372803301) (lf 136905372803301)) (lf 3522881)) (node (node (lf 48929945346057) (lf 981902379597906006) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564849) (lf 108856349179924) (lf 1564849) (lf 1564849)) (node (lf 16175136944) (lf 134148204101682) (lf 16175136944) (lf 16175136944)) (lf 3506545)) (node (node (lf 30239724216359) (lf 107760797122580) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 82470620250134) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13946297033705294348346) (lf 711652308504789016)) (node (node (lf 7583703085) (lf 135249057988616) (lf 7583703085) (lf 7583703085)) (node (lf 5973401673) (lf 9076680874462378754074) (lf 5973401673) (lf 5973401673)) (lf 3244303) (lf 981874339568369694))))) (node (node (node (node (node (lf 17314627594) (lf 774711505823563816) (lf 17314627594) (lf 17314627594)) (node (lf 11879702697) (lf 9224470989938833129480) (lf 11879702697) (lf 11879702697)) (node (lf 8120901705) (lf 115459056353306) (lf 8120901705) (lf 8120901705)) (lf 3178773)) (node (node (lf 43432789794827) (lf 1080962877555081268) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094124083) (lf 9529868302) (lf 4094124083) (lf 4094124083)) (node (lf 136905372803241) (lf 107756703334438) (lf 136905372803241) (lf 136905372803241)) (lf 3293509)) (node (node (lf 101715094462601) (lf 1117012567442522202) (lf 101715094462601) (lf 101715094462601)) (node (lf 1597507) (lf 137447141163028) (lf 1597507) (lf 1597507)) (node (lf 16577880275) (lf 9224263857341322543172) (lf 16577880275) (lf 16577880275)) (lf 3342709)) (node (node (lf 26940786663461) (lf 294945) (lf 26940786663461) (lf 26940786663461)) (node (lf 130855776862350) (lf 9076680872263355498518) (lf 130855776862350) (lf 130855776862350)) (lf 140204578660539) (lf 810737553325326360))) (node (node (node (lf 40134926082057) (lf 1080956277062393896) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538661834773) (lf 693631315676971020) (lf 33538661834773) (lf 33538661834773)) (node (lf 2072795) (lf 3355754532) (lf 2072795) (lf 2072795)) (lf 3293467)) (node (node (lf 82208726765350394861289480) (lf 927843788759089210) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124085) (lf 1071934784022609934) (lf 4094124085) (lf 4094124085)) (node (lf 62129722712141) (lf 108858899480614) (lf 62129722712141) (lf 62129722712141)) (lf 3195219)) (node (node (lf 87421711769747) (lf 6641584554839210524696) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111747289221) (lf 1044950569250865172) (lf 117111747289221) (lf 117111747289221)) (node (lf 9298276040563618513076) (lf 127556637229126) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3375485)) (node (node (lf 7181033517) (lf 7231763262812585050120) (lf 7181033517) (lf 7181033517)) (node (lf 120410819158163) (lf 945838392368316438) (lf 120410819158163) (lf 120410819158163)) (lf 2089087) (lf 1080947480969371672))) (node (node (node (lf 106507) (lf 981879287706239020) (lf 106507) (lf 106507)) (node (lf 65424633258023) (lf 1098955282677383180) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523604047) (lf 891820483057057828) (lf 8523604047) (lf 8523604047)) (lf 3162407)) (node (node (lf 29139004497941) (lf 1144024264971190339) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091053) (lf 882790193923571732) (lf 16980091053) (lf 16980091053)) (node (lf 13503521126143666798638) (lf 13153894450) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3440993)) (node (node (lf 12684861595) (lf 7379508371979579588652) (lf 12684861595) (lf 12684861595)) (node (lf 44535120453701) (lf 84672461881366) (lf 44535120453701) (lf 44535120453701)) (node (lf 140204310192311) (lf 14093746258) (lf 140204310192311) (lf 140204310192311)) (lf 139648916504643)) (node (node (lf 7315234853) (lf 693629112761401352) (lf 7315234853) (lf 7315234853)) (node (lf 64327135043605) (lf 84665751076890) (lf 64327135043605) (lf 64327135043605)) (lf 1056881) (lf 837759151358033948))) (node (node (node (lf 9887797121271134789642) (lf 981891932828155950) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8120639541) (lf 675618010907705358) (lf 8120639541) (lf 8120639541)) (node (lf 15638241477) (lf 16375513124) (lf 15638241477) (lf 15638241477)) (lf 3227955)) (node (node (lf 118209782210711) (lf 963886881576763476) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325179) (lf 134148203511828) (lf 17114325179) (lf 17114325179)) (node (lf 62129856946281) (lf 16778215474) (lf 62129856946281) (lf 62129856946281)) (lf 3342697)) (node (node (lf 104464276177038) (lf 7600878312461798129716) (lf 104464276177038) (lf 104464276177038)) (node (lf 110514207752328) (lf 1125982378402283542) (lf 110514207752328) (lf 110514207752328)) (node (lf 136905708339384) (lf 137454926381166) (lf 136905708339384) (lf 136905708339384)) (lf 954842291477438480)) (node (node (lf 91277957943850287122137102) (lf 882780301003620360) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 103367511432038939215151126) (lf 891797393312727066) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3547567) (lf 774708756708950046)))) (node (node (node (node (lf 1204363) (lf 810740296400142376) (lf 1204363) (lf 1204363)) (node (lf 11879686289) (lf 76968230027276) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905947) (lf 134150754304026) (lf 52232909905947) (lf 52232909905947)) (lf 3211543)) (node (node (lf 9961593105863934074890) (lf 1135006073083625524) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8254906427) (lf 7305793436785970806798) (lf 8254906427) (lf 8254906427)) (node (lf 1117024664621449384) (lf 127550328553510) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3260743)) (node (node (lf 101165338640520) (lf 1117024657037197379) (lf 101165338640520) (lf 101165338640520)) (node (lf 1614019) (lf 1098986069003108372) (lf 1614019) (lf 1614019)) (node (lf 68727597867061) (lf 130855037943876) (lf 68727597867061) (lf 68727597867061)) (lf 3277175)) (node (node (lf 57727649128487) (lf 13153894433) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436448841) (lf 8560181045397803286550) (lf 5436448841) (lf 5436448841)) (lf 9372081034554964132026) (lf 837753098071392280))) (node (node (node (lf 110511187370117) (lf 783720904101576748) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987412501) (lf 9395535884) (lf 64324987412501) (lf 64324987412501)) (node (lf 1745053) (lf 127550328455204) (lf 1745053) (lf 1745053)) (lf 3473693)) (node (node (lf 82209907429036952849055752) (lf 981886984287633466) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107765) (lf 882787994900283412) (lf 8389107765) (lf 8389107765)) (node (lf 68727060930637) (lf 15570108454) (lf 68727060930637) (lf 68727060930637)) (lf 3391829)) (node (node (lf 6862900449933387776138) (lf 6715425574329711493144) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8412670170696942895236) (lf 1108000964973576212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69827109511223) (lf 135253218738246) (lf 69827109511223) (lf 69827109511223)) (lf 3473789)) (node (node (lf 3959808011) (lf 74769340989448) (lf 3959808011) (lf 3959808011)) (node (lf 8929206034056162730178) (lf 8781695096670051434518) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 115457138711701987074490430) (lf 1143997876692082712))) (node (node (node (lf 9597722763) (lf 1116987273641484332) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407757334) (lf 9224254819355742208012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 23757406274) (lf 13288128548) (lf 23757406274) (lf 23757406274)) (lf 3309863)) (node (node (lf 1243039680132481045) (lf 1117004868713644108) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228341807) (lf 1044919782924828692) (lf 4228341807) (lf 4228341807)) (node (lf 132507192090831) (lf 13288128562) (lf 132507192090831) (lf 132507192090831)) (lf 3539297)) (node (node (lf 17044242358287) (lf 7896017206044386557996) (lf 17044242358287) (lf 17044242358287)) (node (lf 57729796874311) (lf 9002704744784033169430) (lf 57729796874311) (lf 57729796874311)) (node (lf 1144050111280234678) (lf 137453047332946) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 702640711203520528)) (node (node (lf 103365905588364) (lf 9224065665972369047560) (lf 103365905588364) (lf 103365905588364)) (node (lf 16443416787) (lf 84669643391002) (lf 16443416787) (lf 16443416787)) (lf 3219847) (lf 927827290380328988))) (node (node (node (lf 112711552868493) (lf 837768497676632116) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639157) (lf 9529622542) (lf 12416639157) (lf 12416639157)) (node (lf 66528037642281) (lf 1071972167417741348) (lf 66528037642281) (lf 66528037642281)) (lf 3359031)) (node (node (lf 963870386419859607) (lf 1080980471888609364) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819226783) (lf 311316) (lf 12819226783) (lf 12819226783)) (node (lf 111225898279995991998988336) (lf 1098993765584617522) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3244399)) (node (node (lf 270353) (lf 7822320306140008218676) (lf 270353) (lf 270353)) (node (lf 59928551661581) (lf 945838390623125526) (lf 59928551661581) (lf 59928551661581)) (node (lf 69827377979483) (lf 1098993765584830546) (lf 69827377979483) (lf 69827377979483)) (lf 981863889644314640)) (node (node (lf 130854635831471) (lf 9002902895471056437256) (lf 130854635831471) (lf 130854635831471)) (node (lf 135804116066455) (lf 84669643505690) (lf 135804116066455) (lf 135804116066455)) (lf 3293449) (lf 837759151492251678)))) (node (node (node (node (lf 1597587) (lf 918826688061136936) (lf 1597587) (lf 1597587)) (node (lf 16174686353) (lf 1098955282677137420) (lf 16174686353) (lf 16174686353)) (node (lf 1558312547588464666) (lf 945840591391571994) (lf 1558312547588464666) (lf 1558312547588464666)) (lf 3375385)) (node (node (lf 113811198713999) (lf 837769590745808950) (lf 113811198713999) (lf 113811198713999)) (node (lf 8254873627) (lf 9224263827654508593166) (lf 8254873627) (lf 8254873627)) (node (lf 7449976939) (lf 13153894438) (lf 7449976939) (lf 7449976939)) (lf 3457353)) (node (node (lf 50029859676187) (lf 1135043453861691459) (lf 50029859676187) (lf 50029859676187)) (node (lf 46734412161093) (lf 1126008766681628692) (lf 46734412161093) (lf 46734412161093)) (node (lf 1675405039931916340) (lf 945863681135755332) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3424633)) (node (node (lf 128105521160329) (lf 14093918290) (lf 128105521160329) (lf 128105521160329)) (node (lf 7583965201) (lf 115458787917846) (lf 7583965201) (lf 7583965201)) (lf 68727732084845) (lf 918817891968114712))) (node (node (node (lf 110512261243017) (lf 837764099630121004) (lf 110512261243017) (lf 110512261243017)) (node (lf 16376103093) (lf 1125976880844144652) (lf 16376103093) (lf 16376103093)) (node (lf 1135026967093543068) (lf 107756703334436) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3490079)) (node (node (lf 79724123619464) (lf 1116994970222878778) (lf 79724123619464) (lf 79724123619464)) (node (lf 12685107381) (lf 1044917583901540372) (lf 12685107381) (lf 12685107381)) (node (lf 13429788193594314407980) (lf 16509747238) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3424599)) (node (node (lf 1286173) (lf 6641602572536254922782) (lf 1286173) (lf 1286173)) (node (lf 1468216364308684866) (lf 1126027458379579412) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1684415537923153974) (lf 9003056051943247773766) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3383707)) (node (node (lf 1342104577880981514) (lf 1044909887320129544) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 8929206034056095482002) (lf 1098960780235997206) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 140204310388927) (lf 774708756574732316))) (node (node (node (lf 1155085) (lf 810743601377476654) (lf 1155085) (lf 1155085)) (node (lf 135252682408119) (lf 9396125708) (lf 135252682408119) (lf 135252682408119)) (node (lf 1876131) (lf 1071965570347876388) (lf 1876131) (lf 1876131)) (lf 3244331)) (node (node (lf 47832447000599) (lf 1144026466477916236) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228309023) (lf 3355738132) (lf 4228309023) (lf 4228309023)) (node (lf 140203773485263) (lf 1107994367903711282) (lf 140203773485263) (lf 140203773485263)) (lf 3260771)) (node (node (lf 86441664369572614550765582) (lf 9297969755648862617644) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 99135754527523827993837576) (lf 882787994900398102) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528306077753) (lf 135255500439656) (lf 66528306077753) (lf 66528306077753)) (lf 774698305241579536)) (node (node (lf 12617883788) (lf 1125974681820889096) (lf 12617883788) (lf 12617883788)) (node (lf 1761367) (lf 891797393312628762) (lf 1761367) (lf 1761367)) (lf 3285391) (lf 981870486714081308))) (node (node (node (lf 7527046286980976582794) (lf 927840484519862324) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416622761) (lf 7231799294908138962958) (lf 12416622761) (lf 12416622761)) (node (lf 1621361844068098088) (lf 1126027458379579428) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3440961)) (node (node (lf 31337759301653) (lf 1135023662652096579) (lf 31337759301653) (lf 31337759301653)) (node (lf 96718788214909369626001440) (lf 134148203528212) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16175186152) (lf 1099005860212703282) (lf 16175186152) (lf 16175186152)) (lf 3408241)) (node (node (lf 160532187643941) (lf 9529729038) (lf 160532187643941) (lf 160532187643941)) (node (lf 1695823) (lf 10066739222) (lf 1695823) (lf 1695823)) (node (lf 69827243499579) (lf 9224480049914646020200) (lf 69827243499579) (lf 69827243499579)) (lf 1143993478645571600)) (node (node (lf 3288719377) (lf 9127690248) (lf 3288719377) (lf 3288719377)) (node (lf 135254360244374) (lf 7305793443383040573466) (lf 135254360244374) (lf 135254360244374)) (lf 3293453) (lf 927828389891956766)))) (node (node (node (node (lf 13221601413) (lf 954870334661230632) (lf 13221601413) (lf 13221601413)) (node (lf 168229171789875) (lf 693631310845132812) (lf 168229171789875) (lf 168229171789875)) (node (lf 138003407855771) (lf 1107970178648211482) (lf 138003407855771) (lf 138003407855771)) (lf 3522841)) (node (node (lf 927837190414786698) (lf 981891933365026870) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 137451705696443) (lf 130851414065166) (lf 137451705696443) (lf 137451705696443)) (node (lf 909419) (lf 1098986069003108390) (lf 909419) (lf 909419)) (lf 3408207)) (node (node (lf 50031738707979) (lf 6641512492847125954576) (lf 50031738707979) (lf 50031738707979)) (node (lf 117111747322053) (lf 15972810772) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905641205973) (lf 1107993268392394820) (lf 136905641205973) (lf 136905641205973)) (lf 3187075)) (node (node (lf 127555698237576) (lf 630578717978099720) (lf 127555698237576) (lf 127555698237576)) (node (lf 1522266157712302146) (lf 134150485868566) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 16980599029) (lf 954870333587488792))) (node (node (node (lf 900812294652502148) (lf 927836092177694764) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 34638307680295) (lf 882782497342373900) (lf 34638307680295) (lf 34638307680295)) (node (lf 6376087583) (lf 130849266090020) (lf 6376087583) (lf 6376087583)) (lf 3227941)) (node (node (lf 10403111059) (lf 954873077803057219) (lf 10403111059) (lf 10403111059)) (node (lf 12685058221) (lf 1107967979624251412) (lf 12685058221) (lf 12685058221)) (node (lf 62129856929871) (lf 1099005860212703270) (lf 62129856929871) (lf 62129856929871)) (lf 3539291)) (node (node (lf 10478020867438799962124) (lf 9297969753449839362088) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 113263121064130) (lf 1126034055449444372) (lf 113263121064130) (lf 113263121064130)) (node (lf 136905775538391) (lf 9076897071433748742214) (lf 136905775538391) (lf 136905775538391)) (lf 94568939282476)) (node (node (lf 1342130966965370890) (lf 8559964864919107715080) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 64327135158341) (lf 9224443976037650251798) (lf 64327135158341) (lf 64327135158341)) (lf 140204243271870) (lf 878297595318222876))) (node (node (node (lf 42334217707533) (lf 927848737299611694) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655833) (lf 945832894810177548) (lf 3825655833) (lf 3825655833)) (node (lf 1990851) (lf 14093533220) (lf 1990851) (lf 1990851)) (lf 3359023)) (node (node (lf 1252047979033067543) (lf 981897981551394894) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341855) (lf 115454224138260) (lf 8523341855) (lf 8523341855)) (node (lf 1080995317913600174) (lf 884786) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3211625)) (node (node (lf 855771350710796430) (lf 9298113870836938735660) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 110514274869385) (lf 82470620135446) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905775554793) (lf 16509747308) (lf 136905775554793) (lf 136905775554793)) (lf 837759150552727568)) (node (node (lf 3154436111) (lf 945830694041829384) (lf 3154436111) (lf 3154436111)) (node (lf 47834326425623) (lf 1098962979258679322) (lf 47834326425623) (lf 47834326425623)) (lf 3350935) (lf 1134996726765027356))) (node (node (node (lf 25840603766799) (lf 963869287243235380) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622825) (lf 9224065669270903930894) (lf 16711622825) (lf 16711622825)) (node (lf 132506789388489) (lf 1099009158747635748) (lf 132506789388489) (lf 132506789388489)) (lf 3547567)) (node (node (lf 84628054144109948558278664) (lf 1080981571400237142) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1548473) (lf 409620) (lf 1548473) (lf 1548473)) (node (lf 16577896691) (lf 137447141638194) (lf 16577896691) (lf 16577896691)) (lf 3178869)) (node (node (lf 161631296618535) (lf 84671052791834) (lf 161631296618535) (lf 161631296618535)) (node (lf 131405532684431) (lf 1098960780235522070) (lf 131405532684431) (lf 131405532684431)) (lf 140204713140467) (lf 756694357796782104)) (node (node (lf 3288670225) (lf 137448081276936) (lf 3288670225) (lf 3288670225)) (node (lf 5973401625) (lf 9224254827052323602458) (lf 5973401625) (lf 5973401625)) (lf 3293455) (lf 981891931754414110))))) (node (node (node (node (node (lf 1138821) (lf 774711499381112872) (lf 1138821) (lf 1138821)) (node (lf 11879702673) (lf 9224479997138087886856) (lf 11879702673) (lf 11879702673)) (node (lf 8120901657) (lf 127553684439066) (lf 8120901657) (lf 8120901657)) (lf 3277077)) (node (node (lf 43433863536651) (lf 1080962874132160564) (lf 43433863536651) (lf 43433863536651)) (node (lf 4094124059) (lf 1044913185855258638) (lf 4094124059) (lf 4094124059)) (node (lf 132506789159081) (lf 108856349179942) (lf 132506789159081) (lf 132506789159081)) (lf 3342661)) (node (node (lf 101165338640520) (lf 1135026963804553306) (lf 101165338640520) (lf 101165338640520)) (node (lf 565315) (lf 13153894420) (lf 565315) (lf 565315)) (node (lf 16846315731) (lf 115461874925636) (lf 16846315731) (lf 16846315731)) (lf 3162487)) (node (node (lf 31338833174565) (lf 409633) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436465229) (lf 9224254824853300346902) (lf 5436465229) (lf 5436465229)) (lf 9372081034555501134042) (lf 810731500307120152))) (node (node (node (lf 1188989886728896521) (lf 1116985074618228776) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 64325524299827) (lf 9224065668171392303116) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794205) (lf 108856349081636) (lf 1794205) (lf 1794205)) (lf 3375389)) (node (node (lf 82209907356971112272592904) (lf 954865386523361338) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094124077) (lf 1125977980356362254) (lf 4094124077) (lf 4094124077)) (node (lf 68726792478797) (lf 1098987168514752550) (lf 68726792478797) (lf 68726792478797)) (lf 3277139)) (node (node (lf 87421711769739) (lf 6641602569237720039448) (lf 87421711769739) (lf 87421711769739)) (node (lf 8412670172896167502018) (lf 115455969345556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9150688575524852891828) (lf 13288439878) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3391869)) (node (node (lf 3959791627) (lf 78074452492296) (lf 3959791627) (lf 3959791627)) (node (lf 133605361377491) (lf 9002956946363166375958) (lf 133605361377491) (lf 133605361377491)) (lf 69827243729007) (lf 1116976278525206552))) (node (node (node (lf 1812062219) (lf 981891932693938220) (lf 1812062219) (lf 1812062219)) (node (lf 65424633258007) (lf 1125976880844259340) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523603999) (lf 13153894436) (lf 8523603999) (lf 8523603999)) (lf 3211559)) (node (node (lf 46731190542357) (lf 954875282128011340) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091037) (lf 891797393312530452) (lf 16980091037) (lf 16980091037)) (node (lf 13503584177088541343790) (lf 107759387836466) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3473761)) (node (node (lf 12684861581) (lf 7527082324569524437036) (lf 12684861581) (lf 12684861581)) (node (lf 48933166964805) (lf 8559982887014198624278) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144050661371822294) (lf 130855977467986) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 734170311808974864)) (node (node (lf 7315234829) (lf 7231817306008113594376) (lf 7315234829) (lf 7315234829)) (node (lf 12544308436063486623812) (lf 891797393312612378) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3162371) (lf 900809546141335580))) (node (node (node (lf 86321394720907) (lf 1080971124630487086) (lf 86321394720907) (lf 86321394720907)) (node (lf 3825541145) (lf 78067875872782) (lf 3825541145) (lf 3825541145)) (node (lf 16443547845) (lf 16509747236) (lf 16443547845) (lf 16443547845)) (lf 3277107)) (node (node (lf 819742003801809042) (lf 981901277938794580) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819292335) (lf 137447141048340) (lf 12819292335) (lf 12819292335)) (node (lf 62129722695761) (lf 1044950569250865202) (lf 62129722695761) (lf 62129722695761)) (lf 3178861)) (node (node (lf 270367) (lf 7822239241346715402292) (lf 270367) (lf 270367)) (node (lf 127556839325832) (lf 82466727837718) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905574121656) (lf 135256305746036) (lf 136905574121656) (lf 136905574121656)) (lf 954870333050617872)) (node (node (lf 131403519221903) (lf 9002893888271801679880) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804116164807) (lf 10335174682) (lf 135804116164807) (lf 135804116164807)) (lf 3178761) (lf 810737553727979550)))) (node (node (node (node (lf 1335435) (lf 837761900606865448) (lf 1335435) (lf 1335435)) (node (lf 16174686381) (lf 891789696731086860) (lf 16174686381) (lf 16174686381)) (node (lf 67626072694811) (lf 135250265948186) (lf 67626072694811) (lf 67626072694811)) (lf 3277079)) (node (node (lf 9961593105864873598986) (lf 1135006070465912884) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3959840795) (lf 107761669537806) (lf 3959840795) (lf 3959840795)) (node (lf 1080992018976014504) (lf 7248166950) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3293511)) (node (node (lf 12349284488) (lf 1135039058432458864) (lf 12349284488) (lf 12349284488)) (node (lf 1630403) (lf 13288128532) (lf 1630403) (lf 1630403)) (node (lf 66528305913909) (lf 134153572876356) (lf 66528305913909) (lf 66528305913909)) (lf 3309943)) (node (node (lf 57727112241161) (lf 13288128545) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965261) (lf 891795196839772182) (lf 7583965261) (lf 7583965261)) (lf 9298289549712696230074) (lf 878304192119652376))) (node (node (node (lf 92919001391241) (lf 810742501865848876) (lf 92919001391241) (lf 92919001391241)) (node (lf 64324987297813) (lf 945832893064970252) (lf 64324987297813) (lf 64324987297813)) (node (lf 2072781) (lf 7248068644) (lf 2072781) (lf 2072781)) (lf 3490077)) (node (node (lf 79724190736521) (lf 981891933633462330) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094009373) (lf 891795194289242132) (lf 4094009373) (lf 4094009373)) (node (lf 68727060930605) (lf 884774) (lf 68727060930605) (lf 68727060930605)) (lf 3424597)) (node (node (lf 8043492070650799079562) (lf 6862999526919656341528) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8412670172895966150788) (lf 1126015363751493652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528440148023) (lf 137452242026566) (lf 66528440148023) (lf 66528440148023)) (lf 3506557)) (node (node (lf 7181131823) (lf 882780298318872584) (lf 7181131823) (lf 7181131823)) (node (lf 8043744303020015894674) (lf 9003056025554968707094) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204578889967) (lf 734173611149213724))) (node (node (node (lf 10403029131) (lf 1135001675037114412) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669463) (lf 108861046964236) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925349) (lf 945864778902454308) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 1243039680132513813) (lf 1117004865827602499) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341791) (lf 84669643309076) (lf 4228341791) (lf 4228341791)) (node (lf 140203907735759) (lf 945864778902454322) (lf 140203907735759) (lf 140203907735759)) (lf 3162467)) (node (node (lf 34636696870935) (lf 8043591158634331406380) (lf 34636696870935) (lf 34636696870935)) (node (lf 57729259986953) (lf 9076491721079005593622) (lf 57729259986953) (lf 57729259986953)) (node (lf 2039929) (lf 15570141288) (lf 2039929) (lf 2039929)) (lf 756694357259911184)) (node (node (lf 12617908397) (lf 882780298319003656) (lf 12617908397) (lf 12617908397)) (node (lf 134704470319301) (lf 1071941381091786778) (lf 134704470319301) (lf 134704470319301)) (lf 3227907) (lf 954852741669879836))) (node (node (node (lf 6346382602072256233604) (lf 900818892459933748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639145) (lf 1098956382188765198) (lf 12416639145) (lf 12416639145)) (node (lf 62129453998121) (lf 1098993765584617508) (lf 62129453998121) (lf 62129453998121)) (lf 3350935)) (node (node (lf 963870386419851410) (lf 1117009263874179139) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325167) (lf 115454224154644) (lf 17114325167) (lf 17114325167)) (node (lf 111225898279995991730552880) (lf 1108000964973576242) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3285391)) (node (node (lf 29140078370853) (lf 9298276037806919712880) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495254455284244548) (lf 1071939182068547606) (lf 1495254455284244548) (lf 1495254455284244548)) (node (lf 69827377979451) (lf 1108000964973789266) (lf 69827377979451) (lf 69827377979451)) (lf 1080943082922860560)) (node (node (lf 130853696299150) (lf 9224263824355973709832) (lf 130853696299150) (lf 130853696299150)) (node (lf 135254360342726) (lf 1098962979258777626) (lf 135254360342726) (lf 135254360342726)) (lf 3326217) (lf 837756396606275614)))) (node (node (node (node (lf 873787397950750852) (lf 927833887450095656) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 32439284441139) (lf 1125976880844013580) (lf 32439284441139) (lf 32439284441139)) (node (lf 16846119123) (lf 9224317877447106904090) (lf 16846119123) (lf 16846119123)) (lf 3408153)) (node (node (lf 113811198828687) (lf 954870335600754742) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001394393243) (lf 115458251046926) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255283307) (lf 945863679390810150) (lf 8255283307) (lf 8255283307)) (lf 3490121)) (node (node (lf 50029725442059) (lf 1144050653250650179) (lf 50029725442059) (lf 50029725442059)) (node (lf 1459208065542299714) (lf 14093533204) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1675407238955171892) (lf 9002956971651933814852) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3449251)) (node (node (lf 101166882300040) (lf 15570108449) (lf 101166882300040) (lf 101166882300040)) (node (lf 1728595) (lf 127553416003606) (lf 1728595) (lf 1728595)) (lf 14020102025499227619388) (lf 927825091357073432))) (node (node (node (lf 756688309946753156) (lf 900814494413422636) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 134153036562613) (lf 76969169698828) (lf 134153036562613) (lf 134153036562613)) (node (lf 6376087639) (lf 108856349179940) (lf 6376087639) (lf 6376087639)) (lf 3522847)) (node (node (lf 96766755192972) (lf 1135009371618508858) (lf 96766755192972) (lf 96766755192972)) (node (lf 12685107373) (lf 82470620020756) (lf 12685107373) (lf 12685107373)) (node (lf 13429734148749316948012) (lf 16778215462) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3359067)) (node (node (lf 15944730714125) (lf 6641602578033813061672) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468220762355195970) (lf 130849266565140) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1684412239320891446) (lf 9224416980828165046342) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3408255)) (node (node (lf 1342130966965370924) (lf 1125974681820758024) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1744981) (lf 1107967979624955926) (lf 1744981) (lf 1744981)) (lf 140204511772910) (lf 774704902311346204))) (node (node (node (lf 24740957888523) (lf 810743594935025710) (lf 24740957888523) (lf 24740957888523)) (node (lf 135252279746710) (lf 134149814779916) (lf 135252279746710) (lf 135252279746710)) (node (lf 1990891) (lf 1098987168514752548) (lf 1990891) (lf 1990891)) (lf 3260715)) (node (node (lf 47832447049751) (lf 954876376337989699) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 107756703219732) (lf 8523341879) (lf 8523341879)) (node (lf 140203773255855) (lf 1126008766681628722) (lf 140203773255855) (lf 140203773255855)) (lf 3309923)) (node (node (lf 87421577519247) (lf 9371756731943835041836) (lf 87421577519247) (lf 87421577519247)) (node (lf 99135754527527676485877768) (lf 891795194289356822) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 113643749955258445950812216) (lf 137454523727976) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878297594512916496)) (node (node (lf 103365905588364) (lf 9127116808) (lf 103365905588364) (lf 103365905588364)) (node (lf 48934106488855) (lf 10335076378) (lf 48934106488855) (lf 48934106488855)) (lf 3293443) (lf 1080953531236483100))) (node (node (node (lf 7527046286980775231620) (lf 954862087988478004) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622745) (lf 82472901722126) (lf 12416622745) (lf 12416622745)) (node (lf 1621357445551554600) (lf 130849266565156) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3473729)) (node (node (lf 48929945346069) (lf 1144030866671910996) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 135247849373716) (lf 1564861) (lf 1564861)) (node (lf 132507124957360) (lf 1108013059601662002) (lf 132507124957360) (lf 132507124957360)) (lf 3457393)) (node (node (lf 160532187676709) (lf 9530515470) (lf 160532187676709) (lf 160532187676709)) (node (lf 61028197523471) (lf 945838390623223830) (lf 61028197523471) (lf 61028197523471)) (node (lf 13946306041455445885018) (lf 1126034055449444460) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 734172511369134104)) (node (node (lf 7583703087) (lf 130851011411976) (lf 7583703087) (lf 7583703087)) (node (lf 1108003719927611542) (lf 107762474844186) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326221) (lf 954849988058832926)))) (node (node (node (node (lf 1122313) (lf 981877088682983464) (lf 1122313) (lf 1122313)) (node (lf 168229171806259) (lf 693631311784656908) (lf 168229171806259) (lf 168229171806259)) (node (lf 137453652033690) (lf 1125984577426128922) (lf 137453652033690) (lf 137453652033690)) (lf 3195163)) (node (node (lf 927837191354318991) (lf 1116992771199623222) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 137451571470490) (lf 134149948997646) (lf 137451571470490) (lf 137451571470490)) (node (lf 1007723) (lf 1107993268392067110) (lf 1007723) (lf 1007723)) (lf 3457359)) (node (node (lf 10404224882845128286218) (lf 6641602564839673528336) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 125907840344261) (lf 16375513108) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905641074869) (lf 1126007667170312260) (lf 136905641074869) (lf 136905641074869)) (lf 3219847)) (node (node (lf 1044936280432255112) (lf 76974940848136) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1522266157846519874) (lf 135249997512726) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 16980598973) (lf 981874339165716504))) (node (node (node (lf 1138699) (lf 954857689941966892) (lf 1138699) (lf 1138699)) (node (lf 34638307680279) (lf 9395650572) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376054863) (lf 134148203626532) (lf 6376054863) (lf 6376054863)) (lf 3260709)) (node (node (lf 14161207443) (lf 1080973869248479299) (lf 14161207443) (lf 14161207443)) (node (lf 12685058205) (lf 1125982378402168852) (lf 12685058205) (lf 12685058205)) (node (lf 69826572574799) (lf 134148204101670) (lf 69826572574799) (lf 69826572574799)) (lf 3318163)) (node (node (lf 10478020867438799912972) (lf 6641611587432091074604) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 117661167575234) (lf 1126035154961088532) (lf 117661167575234) (lf 117661167575234)) (node (lf 140204444672215) (lf 9224471024023693590598) (lf 140204444672215) (lf 140204444672215)) (lf 98966985793588)) (node (node (lf 1417261) (lf 8781325793804024987656) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 9076897045045469675542) (lf 46734814781461) (lf 46734814781461)) (lf 1056895) (lf 810737553593761820))) (node (node (node (lf 42334217805837) (lf 954858784151855150) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639543) (lf 1098955282677858316) (lf 8120639543) (lf 8120639543)) (node (lf 1990819) (lf 15570108452) (lf 1990819) (lf 1990819)) (lf 3522863)) (node (node (lf 1252047979033116695) (lf 1080977167783411779) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325111) (lf 127550328438804) (lf 12819325111) (lf 12819325111)) (node (lf 1144046262788145326) (lf 15972810802) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3228009)) (node (node (lf 87421510402190) (lf 9298276000423524368428) (lf 87421510402190) (lf 87421510402190)) (node (lf 128106595147913) (lf 1071939182068531222) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905775456441) (lf 16778215532) (lf 136905775456441) (lf 136905775456441)) (lf 918823943845543952)) (node (node (lf 7449468967) (lf 1044909887320375304) (lf 7449468967) (lf 7449468967)) (node (lf 65426781003799) (lf 1107970178647638042) (lf 65426781003799) (lf 65426781003799)) (lf 3449251) (lf 1134992876326379548))) (node (node (node (lf 43432789811215) (lf 963877534721294388) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622809) (lf 9529753614) (lf 16711622809) (lf 16711622809)) (node (lf 136904835899593) (lf 1126030756914511908) (lf 136904835899593) (lf 136904835899593)) (lf 3178821)) (node (node (lf 84628054252200188107210772) (lf 1117010363385823299) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548465) (lf 115454224252948) (lf 1548465) (lf 1548465)) (node (lf 16846332147) (lf 108864805060676) (lf 16846332147) (lf 16846332147)) (lf 3228021)) (node (node (lf 161631833489447) (lf 10335035418) (lf 161631833489447) (lf 161631833489447)) (node (lf 15973605574) (lf 107762206408726) (lf 15973605574) (lf 15973605574)) (lf 140204713140459) (lf 756688304778575896)) (node (node (lf 7583703081) (lf 9003056017858387312648) (lf 7583703081) (lf 7583703081)) (node (lf 5973385289) (lf 108861986488346) (lf 5973385289) (lf 5973385289)) (lf 3375377) (lf 1116979577060089886))))) (node (node (node (node (node (lf 1204357) (lf 783718698635870248) (lf 1204357) (lf 1204357)) (node (lf 16174686383) (lf 78074720927756) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 10335649818) (lf 1794139) (lf 1794139)) (lf 3293461)) (node (node (lf 43433863667727) (lf 1116991674574110772) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341811) (lf 1098956382189010958) (lf 4228341811) (lf 4228341811)) (node (lf 136904835670185) (lf 409638) (lf 136904835670185) (lf 136904835670185)) (lf 3162439)) (node (node (lf 10268885128) (lf 1135026961187029059) (lf 10268885128) (lf 10268885128)) (node (lf 581699) (lf 1044942872669356052) (lf 581699) (lf 581699)) (node (lf 2007157) (lf 127556503011396) (lf 2007157) (lf 2007157)) (lf 3211639)) (node (node (lf 22542605918217) (lf 1056818) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465225) (lf 108861718052886) (lf 5436465225) (lf 5436465225)) (lf 9372081034555501134010) (lf 878300893584719896))) (node (node (node (lf 1188989886728962057) (lf 1134999476013858856) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 29140480991253) (lf 76969169682444) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745101) (lf 311332) (lf 1745101) (lf 1745101)) (lf 3391773)) (node (node (lf 82209907429036952849072140) (lf 954865381221621818) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124061) (lf 693636807732150292) (lf 4094124061) (lf 4094124061)) (node (lf 68726792478765) (lf 1107994367903711270) (lf 68726792478765) (lf 68726792478765)) (lf 3293523)) (node (node (lf 102815008792731) (lf 7822194189957278826520) (lf 102815008792731) (lf 102815008792731)) (node (lf 7822338331541218279556) (lf 1071972167417741332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9298262528114529304756) (lf 130855172161606) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3416479)) (node (node (lf 7181131821) (lf 9224011622776840503304) (lf 7181131821) (lf 7181131821)) (node (lf 120410953375891) (lf 9076743922658138800150) (lf 120410953375891) (lf 120410953375891)) (lf 115457138711704186634616894) (lf 1134996726496591896))) (node (node (node (lf 122891) (lf 1080958479508570156) (lf 122891) (lf 122891)) (node (lf 65425170161703) (lf 107761535320076) (lf 65425170161703) (lf 65425170161703)) (node (lf 12987084340326780502048) (lf 945863679390810148) (lf 12987084340326780502048) (lf 12987084340326780502048)) (lf 3227943)) (node (node (lf 46732801155093) (lf 981896879892283468) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 10334978068) (lf 1564735) (lf 1564735)) (node (lf 13503584176538449985582) (lf 1098986069003108402) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3490145)) (node (node (lf 103364630364300) (lf 7600869300864496861228) (lf 103364630364300) (lf 103364630364300)) (node (lf 57729259987013) (lf 693636813235109910) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144050661371822262) (lf 134154512400466) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 684626312694005776)) (node (node (lf 59927477723173) (lf 84671522357256) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544182333624451366932) (lf 10335059994) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3187075) (lf 918823944650850332))) (node (node (node (lf 86321394720901) (lf 1135014320159031342) (lf 86321394720901) (lf 86321394720901)) (node (lf 8120639529) (lf 78068681179150) (lf 8120639529) (lf 8120639529)) (node (lf 1908841) (lf 16778215460) (lf 1908841) (lf 1908841)) (lf 3309875)) (node (node (lf 963857191877664914) (lf 981901280086278228) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819292319) (lf 3355754516) (lf 12819292319) (lf 12819292319)) (node (lf 111225898279995991999184976) (lf 115455969345586) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3244397)) (node (node (lf 270365) (lf 8043600170231632674868) (lf 270365) (lf 270365)) (node (lf 1679437) (lf 891795194289373206) (lf 1679437) (lf 1679437)) (node (lf 2056315) (lf 137455329034356) (lf 2056315) (lf 2056315)) (lf 963849490866397200)) (node (node (lf 131404458745999) (lf 9224254817156718952456) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211661586583) (lf 945840589646479386) (lf 118211661586583) (lf 118211661586583)) (lf 3211529) (lf 810734798842003486)))) (node (node (node (node (lf 1597579) (lf 900812289283219496) (lf 1597579) (lf 1597579)) (node (lf 11879653521) (lf 9395404812) (lf 11879653521) (lf 11879653521)) (node (lf 1558312547588464722) (lf 137449289236506) (lf 1558312547588464722) (lf 1558312547588464722)) (lf 3293463)) (node (node (lf 96217938927759) (lf 1144013272338382900) (lf 96217938927759) (lf 96217938927759)) (node (lf 8254873651) (lf 9224254820455253835790) (lf 8254873651) (lf 8254873651)) (node (lf 1117020815994978472) (lf 134148203626534) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342663)) (node (node (lf 1269787) (lf 1135039055815114819) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 1044943972181000212) (lf 1728707) (lf 1728707)) (node (lf 68727329169461) (lf 135253084520516) (lf 68727329169461) (lf 68727329169461)) (lf 3342711)) (node (node (lf 57727649128485) (lf 13288611910) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436448785) (lf 9002902903167637831702) (lf 5436448785) (lf 5436448785)) (lf 9372076526007534436538) (lf 900803493190197272))) (node (node (node (lf 110511187435657) (lf 810742495423397932) (lf 110511187435657) (lf 110511187435657)) (node (lf 12617973941) (lf 76973061996556) (lf 12617973941) (lf 12617973941)) (node (lf 1679517) (lf 130849265991716) (lf 1679517) (lf 1679517)) (lf 3522845)) (node (node (lf 97316510998665) (lf 1080966176089964602) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107757) (lf 10066509844) (lf 8389107757) (lf 8389107757)) (node (lf 62129722466349) (lf 15972810790) (lf 62129722466349) (lf 62129722466349)) (lf 3473749)) (node (node (lf 8043618171440365453450) (lf 6641584557038233780252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 127550597431316) (lf 1630279) (lf 1630279)) (node (lf 69826975031351) (lf 9002956972751445442630) (lf 69826975031351) (lf 69826975031351)) (lf 3539325)) (node (node (lf 7181033483) (lf 891787497707831304) (lf 7181033483) (lf 7181033483)) (node (lf 8929188018558074372242) (lf 9076843001849941131286) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204578889919) (lf 711654507528044572))) (node (node (node (lf 10403045515) (lf 1135001672419401772) (lf 10403045515) (lf 10403045515)) (node (lf 135802505322647) (lf 115458116829196) (lf 135802505322647) (lf 135802505322647)) (node (lf 1990885) (lf 1044943972181000228) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 1237015) (lf 1135019267223158860) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 1125984577425457172) (lf 8523341883) (lf 8523341883)) (node (lf 140203907735727) (lf 1044943972181000242) (lf 140203907735727) (lf 140203907735727)) (lf 3195235)) (node (node (lf 86441664369572614550798358) (lf 8855247897879028072492) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57729259970569) (lf 9224065673668950442006) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528440393833) (lf 130857453863016) (lf 66528440393833) (lf 66528440393833)) (lf 756683906732064784)) (node (node (lf 11812577420) (lf 9127100424) (lf 11812577420) (lf 11812577420)) (node (lf 16443416773) (lf 1125984577425539098) (lf 16443416773) (lf 16443416773)) (lf 3252619) (lf 954870333855924252))) (node (node (node (lf 7526974222789667537028) (lf 918833290969448500) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416639129) (lf 1125977980355641358) (lf 12416639129) (lf 12416639129)) (node (lf 66527500509225) (lf 1126015363751493668) (lf 66527500509225) (lf 66527500509225)) (lf 3375425)) (node (node (lf 1253401) (lf 1117009268907638868) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 127550328455188) (lf 17114325151) (lf 17114325151)) (node (lf 111225898279994892218925104) (lf 127550597431346) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3309935)) (node (node (lf 1315079681447624741) (lf 9127075848) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13758931085) (lf 1107967979624382486) (lf 13758931085) (lf 13758931085)) (node (lf 68727731871803) (lf 9076897078030818508882) (lf 68727731871803) (lf 68727731871803)) (lf 1116971880478695440)) (node (node (lf 130854635823246) (lf 115457848393736) (lf 130854635823246) (lf 130854635823246)) (node (lf 118211594469526) (lf 1107970178647736346) (lf 118211594469526) (lf 118211594469526)) (lf 3195149) (lf 878304192522305566)))) (node (node (node (node (lf 9463472261) (lf 954855490918711336) (lf 9463472261) (lf 9463472261)) (node (lf 1378133375436881971) (lf 675616913275142156) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14698569883) (lf 9003056027753991962650) (lf 14698569883) (lf 14698569883)) (lf 3424537)) (node (node (lf 783713206245908618) (lf 963877534855512118) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 138001528610971) (lf 127552879132686) (lf 138001528610971) (lf 138001528610971)) (node (lf 893035) (lf 1044942872669356070) (lf 893035) (lf 893035)) (lf 3440973)) (node (node (lf 50031738724379) (lf 1144052854756982908) (lf 50031738724379) (lf 50031738724379)) (node (lf 1459212463588810818) (lf 15570108436) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 139104933028083) (lf 1044942872938086468) (lf 139104933028083) (lf 139104933028083)) (lf 3506553)) (node (node (lf 127555698294953) (lf 15570313320) (lf 127555698294953) (lf 127555698294953)) (node (lf 50033618231379) (lf 10067214358) (lf 50033618231379) (lf 50033618231379)) (lf 14020102025499227553852) (lf 954852741401444376))) (node (node (node (lf 900803498022609028) (lf 918828892922937388) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1499191) (lf 9395552268) (lf 1499191) (lf 1499191)) (node (lf 6376087631) (lf 409636) (lf 6376087631) (lf 6376087631)) (lf 3178789)) (node (node (lf 96766755192968) (lf 1135009369000796218) (lf 96766755192968) (lf 96766755192968)) (node (lf 12685107357) (lf 1071939182068416532) (lf 12685107357) (lf 12685107357)) (node (lf 13429788191944845393964) (lf 1098993765584617510) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3391835)) (node (node (lf 85835946946058649289785356) (lf 7527082322370501181480) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1468220762757849154) (lf 134148204101652) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1684415537855774774) (lf 1126008766681940038) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3506559)) (node (node (lf 1342130966160048138) (lf 675614714251886600) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 48933972369477) (lf 9003083047152732979222) (lf 48933972369477) (lf 48933972369477)) (lf 140204511772862) (lf 783715955829489692))) (node (node (node (lf 24740957921293) (lf 837765199141748782) (lf 24740957921293) (lf 24740957921293)) (node (lf 135252682399894) (lf 135249326424076) (lf 135252682399894) (lf 135252682399894)) (node (lf 1925315) (lf 1107994367903711268) (lf 1925315) (lf 1925315)) (lf 3309867)) (node (node (lf 1252030385236410391) (lf 963883583041880142) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228243487) (lf 108856349065236) (lf 4228243487) (lf 4228243487)) (node (lf 1144046262788374734) (lf 14093533234) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3342691)) (node (node (lf 105014032031887) (lf 7527109346167288709164) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135754527527676485861384) (lf 10066624534) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 113643749955258445145505848) (lf 15972810860) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 810737552788455440)) (node (node (lf 1433647) (lf 882780298319118344) (lf 1433647) (lf 1433647)) (node (lf 52232641470487) (lf 1044919782924927002) (lf 52232641470487) (lf 52232641470487)) (lf 3318163) (lf 1080949679992627228))) (node (node (node (lf 7527046286980976582788) (lf 954862082686738484) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16711622837) (lf 7748308128972945932302) (lf 16711622837) (lf 16711622837)) (node (lf 1621361843598065704) (lf 135247849947172) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3506497)) (node (node (lf 31337759301641) (lf 981902377450422358) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564857) (lf 107756703334420) (lf 1564857) (lf 1564857)) (node (lf 16175186096) (lf 1126027458379579442) (lf 16175186096) (lf 16175186096)) (lf 3482023)) (node (node (lf 1315079681447624741) (lf 107756703195156) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12322920488879407095822) (lf 1044917583901769750) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 13946306041455445884986) (lf 1126035154961088620) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 702645109250031640)) (node (node (lf 3288703017) (lf 134149546344456) (lf 3288703017) (lf 3288703017)) (node (lf 5973401685) (lf 882790196608270362) (lf 5973401685) (lf 5973401685)) (lf 3211535) (lf 963877533244899358)))) (node (node (node (node (lf 22541666230281) (lf 981877083783847976) (lf 22541666230281) (lf 22541666230281)) (node (lf 1482805) (lf 84671790792716) (lf 1482805) (lf 1482805)) (node (lf 1794261) (lf 9224470999834437779482) (lf 1794261) (lf 1794261)) (lf 3244315)) (node (node (lf 927837191354310794) (lf 1135007169977540662) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 137451705688218) (lf 135249460641806) (lf 137451705688218) (lf 137451705688218)) (node (lf 16846282987) (lf 13288128550) (lf 16846282987) (lf 16846282987)) (lf 3539279)) (node (node (lf 10404368998033204142090) (lf 6641530511643681980440) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 112713432342661) (lf 16509747220) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104664461525) (lf 9076897070334237114436) (lf 139104664461525) (lf 139104664461525)) (lf 3244411)) (node (node (lf 3959808045) (lf 7748263089678137262088) (lf 3959808045) (lf 3959808045)) (node (lf 133605092925651) (lf 137449020801046) (lf 133605092925651) (lf 133605092925651)) (lf 16980549821) (lf 981868287690825752))) (node (node (node (lf 1006739467) (lf 954870334929666092) (lf 1006739467) (lf 1006739467)) (node (lf 65425170161715) (lf 76973062111244) (lf 65425170161715) (lf 65425170161715)) (node (lf 8523604055) (lf 135247849472036) (lf 8523604055) (lf 8523604055)) (lf 3309861)) (node (node (lf 14161240211) (lf 1117002666804314179) (lf 14161240211) (lf 14161240211)) (node (lf 16980091061) (lf 84664945688596) (lf 16980091061) (lf 16980091061)) (node (lf 62129856700463) (lf 137447141638182) (lf 62129856700463) (lf 62129856700463)) (lf 3375457)) (node (node (lf 103914386186381) (lf 7600842279266732589100) (lf 103914386186381) (lf 103914386186381)) (node (lf 117661570228418) (lf 693636808403271702) (lf 117661570228418) (lf 117661570228418)) (node (lf 140204444672183) (lf 9224480031222948347974) (lf 140204444672183) (lf 140204444672183)) (lf 100066497421366)) (node (node (lf 4094009381) (lf 9076473698983914684424) (lf 4094009381) (lf 4094009381)) (node (lf 64327135158293) (lf 9224470997635414523926) (lf 64327135158293) (lf 64327135158293)) (lf 1056893) (lf 810733699330375708))) (node (node (node (lf 9887797112474236461066) (lf 954870335063883822) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3825639465) (lf 1125976880844734476) (lf 3825639465) (lf 3825639465)) (node (lf 1089999767986520226) (lf 884772) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3162419)) (node (node (lf 100615985504407) (lf 1117005965339246659) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819325103) (lf 7248052244) (lf 12819325103) (lf 12819325103)) (node (lf 1144045712696787118) (lf 16375513138) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3260777)) (node (node (lf 104464276209814) (lf 7379517383576880857140) (lf 104464276209814) (lf 104464276209814)) (node (lf 128106595131529) (lf 1098960780235407382) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905708437736) (lf 134156391448686) (lf 136905708437736) (lf 136905708437736)) (lf 927820693310562320)) (node (node (lf 7449468943) (lf 74774038855688) (lf 7449468943) (lf 7449468943)) (node (lf 52232641372183) (lf 1125984577425555482) (lf 52232641372183) (lf 52232641372183)) (lf 3482023) (lf 1144003926019784732))) (node (node (node (lf 43433863553039) (lf 981883685752750132) (lf 43433863553039) (lf 43433863553039)) (node (lf 9150418326558640242840) (lf 9529769998) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 128108474212521) (lf 1126034055449444388) (lf 128108474212521) (lf 128108474212521)) (lf 3195205)) (node (node (lf 84628054252200188107210760) (lf 1135024764781297750) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515697) (lf 127550328553492) (lf 1515697) (lf 1515697)) (node (lf 16443662547) (lf 891820485607211076) (lf 16443662547) (lf 16443662547)) (lf 3277173)) (node (node (lf 161631833538599) (lf 1125984577425514522) (lf 161631833538599) (lf 161631833538599)) (node (lf 13893157006) (lf 7748515298953851863062) (lf 13893157006) (lf 13893157006)) (lf 140204713140411) (lf 774708756306296856)) (node (node (lf 7583703057) (lf 9224416946743304585224) (lf 7583703057) (lf 7583703057)) (node (lf 8120901717) (lf 7748524308352129875994) (lf 8120901717) (lf 8120901717)) (lf 3457297) (lf 1134996726899245086))))))
set_option maxRecDepth 524288 in
private def p28746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc241ce4659861619620a7c165029d05460b28150815305ac0544337860e0cda0a9c16502a5029e0b580a69c570c2c715432986160ca2193c30b064d0cb6185832c875f0c3c1d743ad861e0eb21d5c30f075507f62e181fc864b0c2c192433d861a0cf219dc30d06750ec618783b087670c3c1d94e678616399a75ac21d0cca06e2389c5910b1919e617984470e2619e2366c44b1b121b32337c66f05e53ace179867b0cf1387e10e81bb0ccb387c3324eb182aa0262724c37b067d37fe02580ad00e1360605d81551c911bae0278dfe83df112c6c086ea83db07b417c81ee9d5f07841ba85cc898f1264263464d860e193232dc7330cb53ab66c786389d5700641b24d95802e39da199cd95066505be114816e8bf71af42fd45cd808a1732754c54f0a691c2e376870a8e431bb43904d859b0a381a725c307066518de0ba844b1c9618da753c4931b8136461838d909bf30c1c6fc817e9d4b1c243754d898e3618dc0b8471f9b121c7a0bbc18902ed3a8e05d815501d9365e1838d969d43377c0be4e9f851e3912263c5a5098d37fe0aa809e8dd31c743744d919bfe05fa36bc6d7089517e62258d91066517360a5808d000617342fc4e9d82ce031413281009d37082c05a4e99842602da276c5c309d913ae0fa84ea9d2f082c0e84e958562165a733c01908c6399a749c481090600e21a8c3fd06260d42748c167054e045c09c4e8f845208b457c4dd38006374c08e4e1183b23842326c64d02f91c5e1ac87169ce3031473846018df21b2430040a783fe0e4c0534e5b809a396a746c4fb1d17118422f4e539ca63a142cc4e89861a00641ad83289d0f0ac42cc81391d0b1cb4316c6c90c593a0e27d845e9b0f0d6c01d467588ca117a31ac30d017a13fc6c345e38bc618d2277c67509dd3a061ad80389cff0a4c0dc4e7b82ce39ea73ec3ff02ce09a40628e7b8202189c09c4e798562165472885549caf013c72b4e7182d239c273bc0bb1ceb013400a467385e603fc33986178e2a185a38bc463091119ae399866a8d8f1b1c09d46198e2e1b2430c4e7383ea13ba729c2b1027917fe2858e528bbf177c2ff46318e6618c2738c1010c4e04f2737c5371cdb1984383c71d0e0d39ae6ee82189cd311542904e6786be0ca2732ce4f02e5398e6c8844a9cc308dc10c4e5f8cfa0c6272ec6cd0895189e31387270c291bd62ef86f49cb702fc00a46938dee1a4a72cc0170029395e05d80149cab36ac3434e5385561662728c7110e4b1c9c3924e4f8c7e1a0e35e86828c37178c30d4e4d9c261c4233ec44b0cfa392e38d86cc9c93013c09846a5873a174600186a50dda1742723c1550259179638d85e48d13377c0bf464d8c9a1a2419a4e45848237ea721c3e7067d390605f804f002938fe11681749c7b120c2b24e3b85e6155c2ee8672867f0c3419f4e398b7a15cc22385a70e621afa71bc30f07dd38d627e845e9c670c2c20f8421065919c633882f29b07112c6c181b69c63138c261432b86160caa717ce2f05e5376628085448e27178c365460b9bb2182a2eec5dd0e251b1e22386270e4e1b0209bce21026d1aae39386aa8bc3178436384469c5f19bc398c7330e61187630e8e2d8e3a182a30fc7090c3d38ae231832a9c530e540604e27890e1592712c4870a41388e280845e9c4318b417985e10ced387e37686549be7125c62f46459be6191270ac2b11c29387638485f89c3716b42a54e19893e117a2d5c5bd088616aa70bc5bd0b5538562df82f3027a19c4709c7270c4d38462e184ed0ceb0bcc37a86f70ce912ce2df85c309651ac6384871e8d4f1ccc35846998e661a622ebc6a70a2a175c3804e0f8c9e1b9638d86e49c1b377c0bd46cf8d9e112a705c3e50a913826324860d8dda18326fccdf906651a3635e868c9c0f011c0ed81ba9c0b36f43214dd38b9a187a32cc04b1ba5176e2ed86589c07175432b4e018bb619326ffc64d066e1a262ed868e8b97172c1838689066d17de38e85f69bfb0f9c0764dfb9ba205fa6e5c2431b96370a6fcc68d0d7a192a2e9c6650ba637de2e880029beb1a246f9c71d0d4537c618c85c78cfa171c2e2c5c50005194e33e871b0cbd173e32981710b9e18ea320c5db0c8137be24d8d8c87370c241cd4ded9b7a193a6f5cdab0d4137a60208d9a9b3b000c6ce81748c071c6c3014de78d7a1a9a369c44b07361b4c6f2c6ed0d49378e1ac84889bc307740db4ddf8896191438e86ce9bbb1a9c35e86669bb707840bf4dd98e3a19826ebc18902f937561218db5889636d410e4dd3803600526e8c6450b96198410e4dcf826a03326e6c2171b9705fc6e4cd7b0cc1371e3308dc58b9619140be4dc3848608726e0c6d3089536fe32f8dbd8e3618da6ddcdb91b6a112a6dcc229043536de115844b043636d63698db38dda19922e6c7090b9936c66c281b89b5f19442e5864502f536b62e680029b571c6c33e4da9851a08726d3c04b015a026a6d2c17f1b27364c3224da388961b542eac5d70baa000a6d0c1731b3f000c6cec6370e3617126cdc13500c5366602580149b2f0cdc6cac6891b27172c2e4c5c9000536463678d8f8e3a1a226c6c44b1b0606ea6c5c7090ca536262e786d18da2112a6c3c3e7076536162258d838ca6360638486d09aff05fc6bec6511af71c743224d798092077424d81ba83fb0e440fe846d09d9) (ReplayFast.packedGroup 6 0x3f27fac05d096204ec74285969fe7037c0844ff185d2150c2db4f85892e3e127f7c27d02193fb610980b89fd7063423b8f9f02f911fe23f845e9eb30fac19f4ec1838a3d647608f84925f248c49c80c5125d0a7e210842707610a761478293158108ce14e82f5053d08c611982fb046105be0e1816e9fd300fc2ea4fe78a2a0e6c7f2cde70e013f8e761839a9fc319a410d4fdf9cca0c5a7eec3731c953f6e1828da28b530b6c2d44fd984563eea7ebc6cf0d963c827eac3d31d793f4e39885a89fa302fc20d812c9f9f02b401b40a78276029c2ef862a9f9b06340bd4fcb838605c27e4c24104313f1e2ed81b89f8b367c7884fc3809e3ac27e0c3050dad3efe1f383b29bff005c6ff4fbd9b7a05ca263c5dd0d7d07be0f784c69f7737047dccdb304313ede23681709e933d2418b4fb5808e022a7d9c14903ae027a30ec14b008a048430e80dc9f63377c6ed4faf860e368a7d6cdbd02e917ee2fd808c9f570a3c6da4e73848a39ca363c167055a01743634fa98d8a39727d3c2431b213e960c4817a9c07380c7c24fa3845a05ca7c5cf8b04353e860c481711c0b38140bd4f9f9c021b8a7cecdf5066d17e61a385f88a63153c2984f9b89363e1232ac7210ca93e660d1863f02e13e5e0f0817a9f2b01142ea4f938cfa0c5a7c8c1dd02f5173e2e781b89f1f1c9433b4f8d83ba05fa299c5330e1637027c5cddd07353e260b88dc59b8a18e27c3c6cf0d9611da2f6c5ed0d1d360e0ee8d829f0b010c0db46cd83821b327c1ce551c953e0617581609eff00cc13c810c9efb141420d80bf076111ce2a784729ef70d042464f799afe35e27bbc09f01323dd610280b89e0f0a347834f738e4a19c27b8c24302f93dbe124817c9edb0f4c7b5c3b5075d3da61e98f29883602fc7944f67848a087272dc30f1cb539061878e40823f37dc310811e9ecb057c04f4f63877614527b0c243043114462a785109ebf0eec5794f5d8e16192278cc3dd1e313d6e1ec83349c5f38bc2d44f59838a01827abc39906823d561e9833c9ea70f4c19b4f0d86be3c327a8c3e70ca7105479440778ca6086a039c077000a01ca7a7c505082a0ec27a6cd9f02e13d2e13885609e7f01c479f806e9e93393c0b84f478c76362c0dc42578cca086a12ac25705ee09527a2c28d1b853d0e1a383149e8301bc1008f3f8582073279ec28d1b6d3cee0c6817c9e73118c1ac83289e6f11941e6832c9e6b091474e4f339e560ec2798cdbd1e213cbe1e68f2d875e3cae003832c9e5314141d945c78b8e0c52793c68d06693c962d185369e47127c33a4f2189c611d278fc14102593c761df83989d1713f474545fb8bf6195a245c56109153c6e1228efa9e33092406e45f58bea1a1278bc20503d53c5600c835b06553c4e1ac833a8b17168c2c4c58b08aa1622788c18702e13c3e0ef8d829e1b00647154f0b849205fa784ce2d01b93c1e1218e1e8c6718cc17946c183b605fa34ec69d0d813c161ac833c8e370a0438d4f039cc60cd2780c463003638ac77fc42706513bf6185846308bd3bee11482189df30d041da832a9def061c7064ef58a6a11bc0be429786820a5c1954ef383b606da778c1c302e93bbe1a383348e6f1cdc2d44eed815a00e2775c34d06693ba62a785129c7338e42254ee786520cb41a083b51dcb0cd46facdf507313b8e06d860d1bed3b862ea8edf8cce086276ec155012d0a5e1da8398852b0a5414b4edb8432031c1cc4ed98456086214bc29706011c4638887250b293b5e362865e9dab0dbc1964ed383863b1a768c34106693b3e10f85249d9b0d2419a4ecb87760efc56a4ec998920ef45714ec7832205c2762c18102e13b0e6f3863e9d8317cc32b4ebf844e3a5275ec3bf045639ae73583989d7713f42cd858c9d73075c27084da9d6f0ef46c34e9d84523a5610c8e879b7e05d2740c28d1d6939e6026801b0616005233ac30b09fa19d273bc54f1ce71b3c738c7070a691cde2f087369ca70c240014e399bce0e6270ac5c91b1e0cd26c3c3991bd60c62399c2190c16036a393c30d1ced1c761848da28e37101c2c74715842a05d209bc167026d1c261678e388dff16fc73c46fb82ce394a37bc4011ce11bb60b38e868dcf059c70a46db88023a72275c5c309d50d461c583508d9300646c346bd80323a0234ac5bf1d2917fe2e085fe8cf7170c7394319860a0c622acc5c10ab1155e2e085568277059c09d413982ce04e209ec1670279169e2de85a68b5316f42d440a382d6028a052c16b01490c5e1828316862b0c1418a45558b82155219ac307066902ae0b580aa89d3170c27444e78b86139a080c169020103ee0b480fa81fb05a407e40ff82d203fa2cac5bf0b2916662df85988b2f16fc2cb465d8cf61972317c67b0c5d19b636486948c671b2431940038cda000a334c66d0cd1184633686108c1319b430445f58cda17d22f6c66d0bd9188e35e86228c1f1af430746078d7a181a2f9c6bd0be517ae35e85ea8d3b1bdc34e46b38e2a1aca356c7150d591a4638a86908d6f1c9c35b46b58e661ad236cc6ed0dfd188637686208c0b1bb430246d58e121b9a2f8c7090be11b2e38e86da8bcf1c742f346c58e361bea361c71b0db1112e36a844a888f1b2c22346c18d8a111a35fc6c3088d19de36084468bb31afc22342f38cee0bca001c5d900050e661848398873b)) (q (ReplayFast.packedGroup 6 0x39561de8e54a25b02b4003912ca2670d247255131878635aa897c1cd00e144b6797908900713d06056800700163d046ff512b821200d2881d1031f4544a60e180491b3e38fa893cd9f1da5447e005911e9f6f3edc25a512583ae369a80ac44d0b5a40548265123869a0644806512187b60cda858c0492161425e003800b045a425a2e5c3db0b96407288fc0ad1b4e026488ec2eb02bd446e2e8901ca2330ef41a38e55862e395488a46c3868e36f46d586c302e23d0c88bc4af08e944561ed8334a227125c888d06f0dad443e0248ff4a21b082c0e6407180da10bc0384f579eae0c5a885c3e706794426106821300e1441e003835d0075441615d81cca20717ac31f4deba03a0d246f551018b2615e287fc175096e43f636a863aa1f70d1c87cc3051f2543de72e90ad9b7a3bc272fc44f21ad1a0672f90ad0d0137766ee8398a1eb41bc879c49b0dad36c6024828d1b6143c61469070a1df41bc34750ed8a9e39ca875c28d1b7543a6146821aa1cf0864872c0d30195438e2d68584a1c3174c10d50df80de0b0403850dd875e107c1d94a6d840a02da533ca6714da089c54350db82e63ee67dc863c8e33410c2f18718a1b31b642894a67845208b45334ed79dae145286bc5ad0a8d175e11483990bae1a846de8dab02ea12c418c50b79b5642dc18c50d584f61592869c1dd1f492a8e24d8aa2a1a30d2418b50cfa17e0cf2551c497154543360c4824902fa3d7475450cb84523d827c1cf83062d432624b8a98a18f0d2418b8e550669396622984511cb1430e18290c31c1943162a68ffca183062418290c12186068c0d78f4ca1871b5c6d18641034205c2860c1891f4a383432586430baa36f40d48170a17f0f4c71c50bd9b7a197c6dc46458c8a0e6285dc35d06793f261148fc89f7b08640c38fbd0cbd42e61f5833ca16f08b46de86c51c7e12c47b150b5845205ca859c2411f7541ae11484a99cbe12a4340c3190d0a1a0432086d920d605d2254c4a9094a05d4855d0ab0a29397e1828dc10dae397c36c86410a2a12c40ba50b19fea1b5a857c3db1e0542b625484a502ea3d8c855c6d90c7942a61479070a14f012414690a58ba636e2851c189068e3f7a850c51307a608dc84fc54d0a9142761468db8a1370d240c38fde9fcb3f942895099852210347c54aa5893a125c5525097819a38fc09981bd00e93e1e4128f869c63124c7184e39861238e22e3c3050b8d19ce0b4867289df05ac2774e3b82d238ea2fdc0470bf53b060218ec09faf124c7eb4f0780923c1a78fc04d1e3d1c2621c8708a0fb012483e46fb85621bea843c4ff210d3fd6183800287f7127c711426184c20fea7e7c2af1fe93cbe00b8fce8ddb119479745578b7e1bb20cdc4050aad06660cd82ff0331413624f904ca12b10148114fbf817a3efa7f9c26f1fe53e160e28f849c37140470d4ffd8a023ff271ec27b1c79038e17380e2a1270bbc2db509185de058a810c3072041423e13e8564a11b09f4084458385c6160a6facf5b07b237d21a7c34f062d422e00a80370176422613c8108a10f0f341d78007065513b610081e883eb07d4276466b85ca07a2309c2ff05fa08ba125c0ff049619ac309455784d2155a339c40504d219ca277c1ff072613ba6e7cdcf0c0617122ebc2290bae0e626c1c49b1b0542163688d8b1de515ee2bd8efca107140c1f283b2a103169429b507f88c2156c2444fa787b23e9a71dc269080a38ea2d4c4450b511c463888558a0e741cc2b046b38d7e1acc1f1507d83ba3c1a83dc4211d75407e19d833f1d970d041e9901e9d933b2c7645079838205c2779c0471de541de0b4816507b6036208fc16702ca047a781c307068e3c0a83ac1df0936130a839c5b71ff216ea071c0e302bd41c60e19046a0df0124001506d9c7e08b4225906b894e1452834c2bb045d17ee2fd81baa0cf006419350658d9618e2302cdf70c0a36cc0669063822e086a830c35b0679417e0e788369c8f001c0028e46a0bb126c2254ed580363b5282dc455089a416629082770a4d415e1de839aa0ab07046e7817520a7181431e4ea5802e366272fc3051cbd38c63688ea51c611b4e18486d2891b0d64231848c8b97172c3515051839205c2827c48706c141362d684d6a0970f6c1208ebca0930d040c0848ea08f3a1c10d4923844e248a822c55b0a45410e22282db02a141061588594a07f11842ad848ea07b174c10e503b9b5636f418b80c702e540e61b98098a06f0c142ea5035881a0e72819c4250255074e1ae833a839f073c17e81d2a063003c1078203013540be0ff839309d940b618684cd06f940ae22d84510a42149415f8273060140a6185830d06c1409e187830d07d94096186837ea04709a42aa5021860a33f280fc3991bd737ac18b454385d2150c2dd501d87b60e6280dc2ef02c1160e2c185b6a0330ba42db501789ae405626f820709f13e3e7c78594a0270fac0745011857a01d2807c2b700d94036078802695a70ef4569500b85ce038c0b1500984120ad4180500787860c5a802c6a90731400e02380029e63061c0bd8f310c85400634686e09fff037419b86110d1d3eae24e8faa9ffb16b42a24ffb800e363c2f38d7b066a009c0be83d301de08dc07445ef80c200942f385ee8a8315047a54ff9893e3a2a7fbc0bd07d2140c1d74e2784f6389a1fdc0c307f6) (ReplayFast.packedGroup 6 0x2ddc05d8be8850b047c5b98cdf017a02ec2308cd715f62f9466c83bd068e0c5c8878684831f2cbc08f818f060e070c142816f009236741168afa850b0eec8c686a1216e2bea0c7c11f060e261c4c28cdf092e070c2308cd9068e2cfc024906f0baa17146ce85c70d1e195c361825f06d20cd40dc818f07be0f5414482850cf133268bd8de7229505be0b78cd69793337c2308cd8967f047c0b78cd719be118457d911919b12cbe08f8cc282df02fc5f2411f82de047c62f44b3896602fc05e8b3e89672f2405d8b58823f05bc259811f060e2b648a891b2823f047c232816f18c51abe1b38dfe896705bc62f816f023e1194259830715b2454463144b3896605bc26344b382de047c23283db18c6125c71c83bf15b1047e0b7811f188905be35784b302de0c1c5cb80bb214e301a357c6af08ca12cc6ac46af8966047c6844239892e08e233fd16b0dad12ce35782291b610d2e5848463165d0a0e664846508c635c20b7c16f060e0d2c14190a722450ee66a280bf18110d2e1a5816f0506412c6564283869605bc08f91ab23360a0a1a5c16f16310a0e6588465192508e60e18f0282df0c1c7f386af04520c1c33f8497038643ac6dd86d71b821b443678fbb235e0a1c14186110c82379436a8d8f04720f6c71c907702de0e74259911522420ee40c78437069619e2714c10f019e38a27a1c493195d3c0e14691450cca36e233fc67f08c62c5a357d1530d5d36c618390f68d5f19fc349c465163919fe08f8b048beb1a4c35745558aaa35442318d0c8aab11842328d06823f047c33f8c5e823f125c8d2811f0cfe131e5ab80bb178d099e1de8f92823f0c1c8d88f0300920a346fb8db30bea3c0c1468307236201246fb8db31ece41bc37186850d1e033c08780c1092e36c422791a7068e3d0c18b833506d212bc1da83c107a60f7c23a84710756170413384070aaa047c26351a78cfe469a781cf030cfe46ca8dacd41017e30128d9cc5b017e2f1a8d8c497060e44448d8465b8cb6078a8d8cf03235d46960248fae9e07125c33f83db15b230461de8e388cff46c4781867f234a46ca5d0cba1017e02f45a24ba1982202ec5d051b3972e02f46a151a5892e070c8a4863b1b1645148b3d167017e02f45a15167980602ec5c946b3887a1aca8a2c049228903fe0cd861901fd19fe06791b1044e0c1c227867f22ce043c024828d20de429c06085d51bee1a3c34291ab0cce18841a38217066a0c5c1e980d5076a048420383aaa2cf19fc7819123980e02fc6a1467f860e46c4113919f1e06125c0e191491b62367431c863f008e363c2f386830cfe468c8d280bf22cd19fe067831108ce0d1c8918f431c960d9c1b9867f017e287c53c911f138d19fe33f8a4f152a3d046d351a3a34202fc8d151b19e062c6424b81c3235e36c61838db0a35f2c5405f8ac6a35b05d40d3821a9e073c0c1de9153044e46b41838b970176181460351ada236407435086a91b7a19a40ba81a504353c0e7818b19060e345c8d44f0396320f6c24b85d71e06304a5d1c34722292ad659280bd15692d1e5d180bf017a2d1a5adcc69017a2d6a564cc69017e2f2a553d1ad159202f455351ad821e02fc564513ba2762cda8d5cd4d08c235628d4cac701762aba7eecfdd1b4d469e631846118b9459e8b38ac6a34b459c58a51a39a8211846a351a1981611846024c13963a118458b45f58456086a031c5f500c52e8e5d180bb1825467e02181c11b39467668984651ad52b2655880bb15913d4e1b98f52a337450c0c48643233336f48b24b23965211845914b53845a43da253cb5308ca2d7a08ac22d22960efc25386070229465e0c49078a32b464457b514b8e0218fc8a55193845a33e28c8c1c11c7d463e1169054a31b0eec80e4dcf808208b46e7518b839238fa88dc307223546260218faea30f180c32f51858296037238fc40d0522125438f9100a3070ef41dd8b36a303083427c517f851a0704823517d844e284a8bdc3bf203945e602085d4a2ef3f246e49142a2eb04843118666a2e7199c10d5171845643a28b7c1a5000539160ed8e44a2db125c0dc4dc59b8a4592757c3071d5d45ae3209164a2d30f0c11684a8a2cf0f0c25445cd83be17328b2c22702e5458e11391618482457e0c3915d9b8a05ca8adc0451b4545660238da2a2af3874046512586e644928aac66721d11c4e20387130a29454e1838fe68c0b01243024f95860e3e528a8c4971e79045606681150ba943de24b90f69a2f125c0e18db0999334642308d1697f72fec1468cc8a29f0a341139070a29b089c854514b877e41b28a4c2271de1450e0c49142a1d7125c8754f099e121982583cb071616118c5984b0788c211945835147815a01b28a2c28d0371450e120817ca28303bc06d410181b2037412d8100a27f113480b513d959a02ec55a4acb81de032a559cab301762b2a89dc461165d31f624b8b5a98eb31d4249849918f131d663a849518f943f624b86ce8baf0eec2eb50ada1fa12d2829c227215a1a82737c2451cdd3f9e24b8fad844e43da763c22d077e3b1a369d0530195129e1cd86d31fce1a842538faca273070c75f460580061814354839aa22f03c411683bf03223b1e06590531f4519fe58a89ef172635046828d4303220d3489185e70bd618e433f86e11d8e445c18a51378692401a89ac6411f45))) (q (q (ReplayFast.packedGroup 6 0x46ba595cb2b017a2aea8e7c0450296473c6fb50c1892e070c0248e8096b72c7427e8b208e2b2d6c38a830515d646a424b8dd50dae368c70081ab1e151c5638a8b1f1f26004410b801308be13ec2808b21163a407e11490a88e2b2c7c57583051f26345c2488f93060a070c38a90c1203e421458d837b14d543067c981c308aa0ed41dd90c08e2b077436886cf1cba362c6bd8dbd036a1c540bf50c1842e46a458e824121823a5458b821f238d0486022814b024237da5adcb5b1f2547562ad907f23a7123c8e8c21109ed191678583dd0c893b3e2a68ecea39f183406e51cb973202ec60451c9972a02ec60251b987ba37747b34e35893e38d27c9cad91f2646e41828c6123920dec8e58a7ca39b13ec8e34f939f262b628e5d003207947261de901ea38f156c29251c58026004467083fb19b9470e2ad85449f273e4c8dc51c18b36148a8dcc497237146fe2e98f66a37b0dec0e951bb8d9e09246bd8f8ca37344ec8d94b3f8a922cfc2a251b785c616ea8d8c5270a4246ae13b8562a223124488851a78b22087c2934f79851a09040ee8f78a33309046d24e5387d60f940604b5b860a345a10bc115042e2d6c5864217822a2d6c729821722d702ec5fe4217822a085c8b54bffa33202ec05e8bfea3332d0405f8b88a2d72d6c5c34e53822a394c5ad8cca9ca72d6c08a8e531a49444e1158c54a1cf197c3628ee89ca7453c08a8c4b16b72d6c57d8e5316b6085c4c24e538092439c72950e187d63922729d0e122250d3e1de834f1ca61a12372c1890dc9439e1de90e6a2272d6c10b8b7296f32de405d8beaa1c302f466b8b5b842e2d6c8d49113044e43848b3d03d0cd2086c3208175034e099a8a9c44f07d61522889cb5b042e131a870cb5b042e459a5add1131632444c1468b5b207a19a410d822718bd2d6e10b911316b6089c1468049060a438289dc3052221444e1829112a12f125c1334b27964e02f455b503d877a3d5a564c6cb08e9175e1208ee081af031406b4217a2a6085c2eb8115060a2b2462680bf178a30d46d4c049051a35e6120903c9593085c2eb909722a636a412082170bae0c142ea8667159236a48a983050baa085c2eb849718b646cc3338657051a3d147038d7918ca29f489d8c609b53085c2eb8da9212f01248d94da9a12e085c61c4ac99b522b228adc3050ba5454e10b8c26a297126c6ab45fb82960a342fd512389363f6a2fdc1df093617ea707ce0f0969425e24b8fda9b9f070c0db4c13892e452a10bc2171826448c6e78c1315f51abe0de86ae9b9f01241e183051b9e0f0c1168305000e175400185c51be218fc342860306ce3e8c18b80cb212e06041a080ef01e200ec4cd51238bae05bc609cc13042e0c148534c139826175c891513b87ca3922609c2171646085c8ad80bf04722f525e4c0f101952c8e120864f83863a7210bc21719b62c8c0248bc9060a193c0e183de9793085c643464f9792085e591864f0092090418285d50c96199c8a191532276089c14682168c9f193c6564a6583024662327cb2322d6453c5328049092e193c60951a3a0ca3c827a0c41507960eaa327c10f060a033c893864f13620d9c1b58f41141d46360c89164a2d745ac656517b87ca0cfa8b5c04522a70c142ea86571993125c66446e59b263e5a327ccc903861b943274b238bae45ac591816f22a6466c5634b23a2d6175c0b785d704822c8c11382190cc235ec8a191a2964702fc2eb90c1164545ae8ad80bf17a9456e2eb8ca8a2a7175c8d150e7860a439a8a8d1750439422e84580389e83001c0058f411bfe02b403780970582057c17c81cca19f076c7d24dab9bbe1b022ebd0cf1b56454c2eb9151203e0dec6ab849b0bae099c58c51538bae2a62262c5a3098936ae8678dab22a3175c1de8b1883df12640f750cf8bae045469240418082281a2ebc4970bad3ede217806c8baf175c7db90cea253010c51e4fb7822a099c6654063839201041b5813500c60c626d5c30522511b966d583150dca36f47db514b83863c3a87bc0ad00dd439e0018f56a19f175c57d4ef1860a37c2310c28f043904863108120811b0dcc0464eb79d6e0c6434286090cd2439a739c28d1af12fa62a783dd1ce5175e5f483bb022a175c11590cf21ee199c10c82411de2309a867d0cf1895443e10f8fba97d30c1408a8be9077a443c6258f93203e31841bd8a7d2253400c7abc6a90d0a3d5a887cbe9077a433a87bc3bd21d71a0c6f38f56a19f089c0e191491d7e18fc3038de70196034c1cc50b7931e1b1a7c9c49304cf0ef41828f9304cd175e56c83bb022a175c1e98ef10d060c5c1a0833d16193bc6114863f1de13e4e1a090ce9e9b09046ed4db183b637ea675c30522b533960ee8dfa9993070c8a24be998262b6418284970dae38048a18aea967f0ba42dc4b2f860a456208fc4651ab1045608f811519b5261e1df839a822b045408f8c36850b084c1088038822b0a1408a811f031f2dcc05e8cd6822b063c2328285023e261c5978307022a337a597c11f15f5261e08f898596e602ec5f246c384e21592340c2e102bd0a1608f8307050a2bec0c784652252047c66f4285831e119408f82848cf32fa405f8ce48b8f2fb405f8cea850b0c1c66f816f19922bea0c7c11f031e0a1466143df83123d32142c285023e2dcc05e8cd715f60eec116868087ab) (ReplayFast.packedGroup 6 0x9147364b35877a2c5a0e8c2090586074238cc30516b601246d1864d892e32b230dc2b5053118161228e808ba70d748ea45cb9b1633221ebc14b0ff50bc61bd8e491d960cea11ec4fb208901561788055130a172c02a82f107ae08f41de81f123ea0f641cc86a90cd23e2c7b045cb85e201548d4423d842e004c008823d0b96388a261c4c30201172e02a82f1235212447e0864123ee452426343d798ee0bc402a86c6876f090c3604345971602ec60042f185e20d141de8afa868b0d1402482f1047a085c7ed849b238a3fd41ec9004868b31dc66582f185e201246f98fda85e30bc411383bd060a1812178c30515b2345c58c411b8092174c7a241019b1e35ec7258b3502f5034e08d839c80ab0d141de810101a60bc411e8491203a1a8c6c78ba319b2379c3548e8b00aa30da1a2cafb05e3034c1ed8e29076e0f5c1de91191caa172c80e911b068a1a8c35086a91bca38b43838dbd0cd246e463282451d7a0bc21ebcaeb01a604041ed823d04820f5c1dd861b0c9a2b6230dc01300222c5c58e8ff923f10f5e1208c2d22350ede0088013042e08f408084911c45040606983db18220402178c2450a6e14d410c80dd04c6020c38c85588203034c1ed8e29047a159c1828e391b82112c6d183b70c1a37943469077073a448488a8437070e0d2420986bb0d6a186c2f185d902020bc4041815081eb09043678da31b6a35ec0d5817e81a731dc6658c77189642c407a822701a60d0e31f8667235903d607a8c77189503d685883bd060a089c1a140d3877a089c75b8e2918ee181c3418de70196033418b839901ea0e2c1eb80d3216e3afa02ac7010c8218241de8e29047a159c1828e3f045a41b47b180cd055e165c396862d0276015400150e5832609fa745c01100263a2c66f4e6d9e123d9a66ac5270a42087c2a682191cda14d211eccd5047a4394888cb9f0176303a872c23d19c6439488883bd223640746f286a11b7a46e411e8c66a3730c141138dc1035205d2326c347031219328b5c3410a9a123a888c23d1641439663b823d18b20c1463b823d16260ef411391110687397471c8fbb0c06439211eccd506862614147849d068608f466a8fc10cd2086c7c5c227098d36de5e280bb16a91b1e8b58b86868708f41de834307b63e2c36343439b6e1b1c11e8343077a0f6c7c5c4911c710d0e63b8c4b0d8e124411e83bd19aa089c75b828f04363e2c333865f0cc6102430386831b7a1ac406580cd062e05d48dd83428d8f1b1c11e849d077a36dc1ed8e389b6f31dc66546c7847a0ef436383db093a38e2363c23d077a335463b828f0d8e36dc8dc8d2a9b6f0a3c24e8c77042e004c00883051d0636dc62a46c7877a31dc1138eb704363e2c333865f0812181c3418dbd0196033418b898f02ea0d0e07a838b0d8d08f666a91a915f642c41ed849d19aa0c141478fab08961b4436b8e39047a1a343078de70d62400c1db911520ee0e741a48343081246ec223861b0bc6054408051bb8b7a16fc2bb51a786824452858cc771619335666a8305216245e624b91e8a2b70f641cc4cd5a2b631dc66a8b1318b2089c8788d36a20313ec2ad85208e43125488045799b661c8410d91a70af139fe0248e7ea2b7012424e8fdaa22312746965043881a34b263bc39518ed3dee2cd85889eaf126c24e8d6298ef0ee40798cda985b06c40d78dfa81e703cc8f94b3583023dea319c5e72019099e182917884470a348ad8f6683e32e7405d8c0c81e72cd41de8c2d04ce0c147ab80cf0482030408780f323de31da079c24107ba0e6435186a91c5a35ec383866900063c6406d8f0b02fa14dc7b08f6702ca0b34079808103e216f482182230c653d5e18291e318ee131c81e86691e8931de1dc8c769bbb08bc13b852096b70c146d44b35860a085c1dc8c2d24022d6c8dd8ddd04823eac7ab8f1b16693d5e5908e3516392d6e9008c2d2376090c8fe8217060a004c008911108be0a347d58f5716b546ee1338b1e9e37126c8dd4ddd87ba0eec6ee8f1a985b479c1dc830523c630b271ac013002238d2261c4e1098548061dc8ade9be3010c6f84db1851a36c283ec49b20f9376e1218ddaa3ff364c6ed4db1848636c28fec3b9227947ee24d8d60a3f3126c58d51f7972e02ec6034c1b81e2036a5dacc1b01762ed28facbd501762da2133c26723e70ee46a14f9389f63e4a305c60b0431099e10b80130022099c248845f0a020ee48f451f1848247be11382190cd240f28f6c043140d099e13391e6a3d712746a551e9893a35727abc3bb1b7219a47ab4ce5848233928f3c3b9163133961478ce4a3cb0f0c6a351e3844e40f48b7c6410cd205d48b7821aa133089c1de90989b0b12746c251e1845601de1e18317051e01da7f0cfe1207936161478d84a3bf08ac84c51dd8cd20a3c10d51db973e12645cc51c789362e62859c20b220942b60c09164a12f42b40b846d38da605ca1dcc49722760ee27f3c1dd038601240db43b987720e547f3816e997309041228cb88773425c1dc8cd69f27156c8e387158852148a1dcd09723b61c547c98305044e47741dc8493216632a27dccfb922c9477638a91db1f26425c10b80130022089c0e190a91d7e352c12283fb1a91425e84b8714a3b726147f3c7151f260c147f351d98c82452238acafb1f260c1468b8714a3af08a47dd47158e2a)) (q (ReplayFast.packedGroup 6 0x1eb43e18445059e15b42d485a7197e41f467d415380ba177451f8a3914be1d0445c87eb1b52111416d8d8502a51d16159801f03fe11742298ddd04610af622e801f03fe114c118852104ee0af237bc1c3051e289a34bc1c3146519ce41b836b1a22330c8548c448bbb297c1478a3e8a330a945e542a7822e0a9c1dd8be6859330740e18bce854f045c60f828f17d9007e1188423085a07fc21882bf0a3a14642cd801f045d0a960e081c31445007e004800d00ea117400883b105ee0bfc12c827304ea09ac14d812f003e210c3ce88e5118e1f44062805d141d007e004800d00ea3254576801f0f661f643d887750f821f0c2e081f7030e062416482a51c760924339401f88a600241968f5f003e02e400e85dd0d2e1bdc4658791054e228408b8e7c8def01741b5877f018a2c6234bc83d00ba23122eeca0f0bba287c45245dd8022002400680c5077a1e2408b8a20803f2bb464a8009006a007c3a8875d0ec21d143a682ad00ba061c37b401f88a600241968f5f15da32542ac8a0f0bba22943cb8817022e007c4cc45dd818a0ef43bd8187133d156602b8059106d1476118851d085a10c42ac451d857607fc22e84531bb908fe356869683ff14740ff8053039e08fa0ffc5dd0856109c0ff85598ab2073a3d3c5670ade3254576818710191c4621b838521c51776215842714a61566004800d00de42cc03a451d879e08c211fc1ff047e317c1da821f1a1205d431f863d0c0e1a0c6d98317046210a40ff8cdb195a10ac11f87b3109a0ac41da821f0a0e14742cc8b1910921ca406584031ec2177481141ff885608fc3d98429084e20dc004800d00ea107c10f8011046214740ff855906d62c146618c45026a41c45fa8281025d1566515845d08b228f4854907114b20a042c6423f847e08c2123c1c118bd08fe22c8429084e0024006842b00ea107c1da821f00220f2c2ac823f05663aec097824714a6017446381c11929091e0068011025e1f443ed87c3192a15bc59c8a5f20aa307211fc5590a3a141c214842b045e0964139827504d61c443ed87d90f621dd43e085bf055e16640fb81690e521cbc75985dd212a091c11f8c8c8e2308bc13985590c2614742838429084e0024006842b00ea107c15687a714a6017446388cb0e222044233846b09f223223d3c8cf00ba294a2acc6130a3a141c214842700120034215807524420ab491188cf12220174257890d09f2119c91282b3045e0bdc12c827505321e9c0878405027639342ac5225883e10a4482842b001a004409788b5143f045c50f5223884e10a42159221055a184c1e5851d0a0e1164004800d00ea107c00884b1095a231c46588c909f2119c38882b31d7604bc4508c950ade045c0e48a248e2308bc17b825904ea1e4420287110ace15bc14d88a0a4431f6c25887c683ff11740048453079e0cb42168520815307fc054520f81ce483c076521f82aa039a15bc12d056e0a6a90ec3e721b9486e0218a36a43305fc70480dc9f6312647d84edb8cc21a8c76d429787b2045400386610cce363c6f38296a42f271c4f989cf13ee08e44ec521589fe0f347654be7982a0a3c5f35213883e0eba7d9c51b211e159412680e89e333c647d98f0a9e4b3c942c74e75802e39d2908c1551d46039c907c26f021948361ad910aa4170f94794514b8a0a0eaa779c49722950c8e00383228747001c1d1832c9b5f076c6d78ef2a4130c1400147ed82961fb27a3c04303823d1c83c4f0383823c0a14bc2971eb5481e0628784a40b061c0b95203860e364e6c9817a9c0f421c32546c18d82381a7dcc2271f7138561838e1486470c8c1d85201830e36828fec4d103d538ae1ac8e2aa3f3151c2648488a3ef153c7f546c19afa1b028fac1db1f4147a610a817ea3cf090c74e4f8b8a023e2a8f1c1db02f513062d284c0a3bf118c2475001869a11dc80083348dbf1b6436f51bb8b42108c85851b9841e02e25e1c293051e2f0a4abc2e701d20572153c2ad054e255a88cc5490b6d440613a8108a0872ff48218d20a1c719dc35b841286f30cc41bc478d840a13723c4c7890f1a005274bc2c11d2d1fbe3f587ef002942de0348e9a9ca339442ac42bd857a08ba858c3cb20d913ae37a81dd09d5095e14682572289421e18485d49deb1c1c6bd8d8f07b2090c77a8f5aa0ef0efc8ef4e0f9c1e06da6f8c36b1be138160c38e0502e5418e831839a9ebf2fd465bcd05081a344264acbc718ce103462d4aed995232d42068bd495d32bb464a8c9b077e2ba2576ccb71ebe2bb265bc3c3077a32da39cc15f012d19be151825f0cdd197632e8738a07717940c3903b004d41b627f83b0a08b13f48d8501d821a0392802cffd07f6386c13884630ac93f9e27f83cd075d3e2e24f90e29ec70b8414d4f4184220652787c26b04e2148a77fc23305360b840964eed856608ba765c32d08420ec2732ceff06550c5673283149cc339842a34ec183863e820d6c03f23fd03d612081ad185a03d275bc5051e811c7e184871e8ba711842e94e8b892e3f9a740c3070ba91a9618486a489df170c2774333860e0cca73fc4971d811bee2df86fa847b118411e4e6d893a39fa714c4612201366623290868ddb13fc3764c77802e3bb2380c70120d91a260ee849b0d1130460ed804723312e8e24d8f0e835b368c6bc81ad23312e2e1868d9896b7) (ReplayFast.packedGroup 6 0x7c09c8e7b0c5a1e0c1798ff305b61f9211dc1850306059c15885bf04760bcc31690a7027107fe0e5801f08ba114c293822d11161ef443a8509018a0efc1e188870f063fbc847908d04fa3c342b08ff71a25072e06a801f039607fc40487b10192205a0ffc01f030606140ff82c91116032447842c982ce007c2df82b10b321cbc75981d90592089c11d82871b990b2622e84530a4e33e215ec20103d507fe00f845d08a6149c3de822719f1072e00f845d08a6149c59b40fb904e1ec407d86fb021e0a3402981c1101a200c15a829905f2072a09ec2b5025d035600f8af1027a08b444587bd057a0ed420f81ff10fe043c82a811701aa21aa15ec507003e21d428480c5110e1e0c8468fef04fa423c2b08f0d1fee2ba20ffc01f11161174008800d08b2109c20f887f057a07fc20f8427003e1ef4008800d056a073c02980d5025a0abc7b142bd8012003403a882d038228e2157c01f10de222c15885671f9e1a54416872d039e18b4029813a827b2bc409e82af044e3232157c01f11161ef415885990e5a18b409d80530382073c41641ff8b1a21ac097856f17bd054e00f845d08a6149c004832d0866105c574413d95e2007c22e8453021e3234113828d0f7a21ac09a80d50a4e32f206ac23308ba00240068459084e107c2c282e305320ad403a8a38803f1174229845903fe007c118852104ee054c2d480d481f7209c2ab87b081ab03ec09e829302a6108415e80d5001a00442ca812f06a209960298264827b03ec15e815308420d442ca80d500a60034008812f08ba0a7c3e1813d04cb071428c413d9156103409a8b1481f70d442d380d5801a004415e815308421654097835108ba0a7c00f81ff08a608c429080d50fb623c445a8905055a045c09d8be701f6189420483970ae618c447f89170a7a0fc42db9093019e0b1c0a787fe81ab0af40a984210b2a07fc09e80d5114a239408b856f01f504f60068011057a054c2108595025e0d4422e829f0f861f442b780fb192a0a340e18cfa81f7003400882bd02a610842ca812f05920d4206ac351055e054c210845d003e07fc22982310a4209dc20780fb045e0bd409e856f0ada1fe448482cd022216dc09d853d0a7e189447b88990c62110406a814e827b117400f81ff08a608c42908277081e03ec11782f506a20abc15e81530842165445587eb0ad610ec08988b9027616dc31285290a7a14fc35388a911220e5c06a83f707c503ee2078351055e003400882bd02a610842ca812f08ba0a7c00f81ff08a608c429082770a3a0024309822f05ea05840af80cf088a03ec339819504ca1854709813b027a0a4c34b42658d6a15bc3ce826510391ad60088009001a22ac3c4880d0f4e1b6a07dc2af0022002400686b50c5203ec30b801d032a091c3c4880d04cb0314200826501f91ad60088009001a04f41238697818a1e2207dc011001200343148617048e1e24062840101f511160068011057a054c2108595025e117400f81ff08a608c42908277045e0bd40b083510a3a0434339844508ba103c0068011057a054c2108595025e0a7c12388ab081a293a207c351055e003400882bd02a610842ca812f08ba007c0ff84530462148413b85070a3a4104391872d0d6a18b409d813d018a08bc17a840f11561e74088810d0ff2058434b8673801200348a3440f80220024006811702261e243f7908d01c222a421a8397081d0d460a9842108ba004414f82bd0462141c00f851d03fe21343d98843107a0ac433983510b2a20cc08b856f02763a148204595802200342ca4673803e054c22e81ff08a608c4290827708b216a6776907a86a3087c008800d06a220cc2cac2b31dfd0d4642187b30e7600440068281022e15bc097904117e22f7c60a87230e5a0a1c1cb80430c6218b442085d71d222d3c062877f01c21f8c21d814e82a70af400f851d03fe087c0048453065a10cc3a28153106e20cc1a885950ce6165466d828f1ab9165620c859519b60a34603459586d6330c1468bf486a3147400f8153109a0af43d982b10e8a20cc0ff883d106e11642298009001a01d422e82310a4209dc28385950ace161c82087290e5a1a44316813b027a04442d480c50fc612ac309877f108e13e427b908d021a038424084cd003a210441a883b06620d422cac2b10d2e043c09d862d0e5a16541478a3c8d2f091c522828d1449091e149828f1439054e3a2851d003e002400682bd00ea07fc21981530fb6233c45a805d048e12b60e18a2a888b0a9450d42478bba16a420c851882a71d1428e8009001a0af403a82471142054c25685dd088a0a3c0e08c38895b054c3a28247057a0024006851d00ea071445086f70d2d054e3a2824711420af43e3821f03fe007c11885070012003428e80750866101c0a984190eba12b4464861309ee133c3a6475d8a3204443f8901b0b5215643ae808f0e9b067c42c45a9851a28fa123c51d0012003415e80750962091c5294153855e117422c858702a605242d484b10b321cb431687310e9a1f7c45c805d0bb91d3625882af0ada1f0c02e813b147e086c02491748e63111452f805d0f8516a645088d30ada11140e28696888b11142ee45a7838a11160e08c7882a70044006812b02a61f1c45088d30fe215b408882c882a70044006812b055e12c428c85990e461cc431881530fbe)))) (q (q (q (ReplayFast.packedGroup 6 0x149c44580d5105a0704153829f055635ac52e8b37077a3b5468c42ab90ea00242298509110e389c195840907860efc68942a78012114c006832d00ea292452e83c314210a1e09b80fb003e0764004800d084e107c151828705e50a8e43f888b08ba0044006845910d6163409781170ade3072143c45d08b20ad4164858505c60aba131c87f08ba0044006845910d6163409782a71ebd097e1138b1883b3076458c423b84f20024006807500de0824016819483b3089c66d41cb8396089c1168cf283972cc41148afe826f035400f87bd039604dc3ed823b08ce120c24287d90f8a100c0ec423b81aa072c0ffc21109f1076613185ff0a1639420e5c01f0f7a04dc3ed82ab0faa03540ec84270f8e072c1c682f505fa0bec0cb846705b6139c33d84b903d61eda0ecc45d08a6149c1a841cb8faa1f1c1c6801f0f7a04dc3ed82ab01aa11740048453001a11641a885070a4e148c2cc841f04f61cac0e5858d0b0a0b8c804830100ea1ecc10181c10f6e13ac51c41cb883e0b240ff8b18826f007c3de845d00220024229800d084610a421683b10fa21f3419683e306a2167c164812f1ebe2c6411383bd19cd035600f845d0022003406a842308520ec407d87bd0f621f441f1816d04be1ecc16182c9025e1f0c57682a3031204dc0e587d509de44343a441cb858608340e64137850e08ea07dc453001210a4216832d003e004422e8423076200340ec887510fe03ec17c82fd05fe072c2cd8137053215fc096888f081203143c181091fe60384434887b0a9614bc1cb8d6c88132c248c18b24826f108c00f887f085221d42298009085a0cb4008800d025e21ac08b81368397108c00f887f085221d42298009085a0cb4008800d08ba0ec4164812f10d63d7c08b81ca83b3108c1f181d905720b220ecc01107c6108c006812f03b10f8e2cd835186a2089c8c94351960208a459b41d988520762163cb0304522cea14ec29d1156103458a41d99632089c0648cfb17d60a4c45240fb88a60024214842d065a007c008800d084611741d8887510fe03ec097886b022e04dc7af81cb97ce0ef456641378b3630645fb83c3159903ee00f842910ea0024008845d08460ec4216800d05720b242cd81cd00ea20b40e08a1114ba0efc52d40d5803e002400680d50396109c20f813701f6222c3de88090562059c0c1818503120b1c0ec82c9056a0bce03a882d0382294a0ecc01f111616fc22e84590ace16142cb82e30e561cbc37a8eb303b2214c0f584b9099e13a444142c7803e1ef417c82fd05920abe14c810f055d03ee09b81cb083e109c06a80fb030606140c4816d057a21343d98837108616fc155816705e60b8c16382fd05920a642b3810f0b2e1cb4397862d1d6604ec0ec8059105608143a842f39086213422e845910a216142b5823319f6043c11382290aad0b1e15585bf05c60b1c25c82f3108e133c266882b1076076c0ec8437070a3acc34f837685e712e415584e905b71bcc39285990452336a163c4f703d6211c415838d03ba384215ec009001a0ad40e7910d00dd03ee22e8459104e1ec415580fb057a0b1c15a82c90ace16142cb82e30e5a0a64316810f02750b26008800d1dfd0b1e004800d00ea28fa15ec0530382073c40141378396107c06a801f08ba004400684590b1a04bc09b8809104e1ec4406881d022e15bc5f880fb844e08a407d4137801a004420f812f08b211742c68427003e00240c18185026e01d415e816d109a1ecc419884305b6045c2b7822717e10af6435882d0382177209bc1850306107c00f82bd026e222c3de886b05620b2414382c6826f0af4213841f0306061409b800d002204bc16d88b50f8622ac45082ab05e608a456087c302ce22d42df874100220024006804902261fbc0b0835110ae07643388da30e4a127434a435180120034047806f039d0bce0b385bf0022002400685990df6155c397805300b2044c759875b0fde076474d808f10ad0b6e0068011083e04bc22c845d0b1a0a8c163828d051e2b3a163c00d002204bc22c845d0b1a08ec16385bf05921f442b7859713123dca164c5bf02ce19c43928e130d2a0a4c09c42c78fb624140b381171d2225ec71042bd883e060c0c28137001a0044097845908ba163400f82bd11161f6c45a8905044e045c5f242bd830a060c0068011083e04bc213801f0b7e07fc0b382b1057a21ac43f81170ade1a545f8872f050e3aca15ec5bf031206140c18227045a1664391872b0e5e1a6437a8eb303b208ec45588a110ae0af42768201097201e427488af23fa228c145c43705130e141bb423b85120a2c5f841ff883e007c3de87c30fa2089c2b78ce2826f116422e858d003e0b1c0e78053026e07fc2df823b0f7a1f0c3e882ab044e08b42b789891ee6166211dc5bf003e059c15886710e4a384c2cc8695027608b4149886a83ff0034008812f003e222c3ed88b5120a0aa41138167022e25ec710813a826f0034008812f08b211742c6801f03fe222c3ed88b5120a0aa408b813713020a3c4bd41ff801a0044097801f0b7e1b9c3de87c30fa20aac2b785970e5e3acc4c4828d12fd072e00f81cb03fe08ec43a8229160108ee0ff8b0103fe072c00f845d08a6149c06a822911161cf43de88090b7e0ac42848183030a061c443823b10d215047a5853f10f6223c1fb90a702ce) (ReplayFast.packedGroup 6 0x45c4a48925006202e405b804b00ea001c0978ac68063007401886db126901ce4988945005e01cc48e8059141d00be152810d1efe00740178935123a01641c781fb01550b2609d813900b20a9448e814f805e0432088c941022217040b382a112920ffc33b84471c26178c09c814f05490b062b98412829f2504166811105f6053c0678108857b0e2c33b8e130276014c02c80b512390a961528925018a2522152c0c90186249a131c2a504c50abe2268e6882c70b840b142ab9c8e395a153c017009637fc160806e854710f41bc429d8a7a0a72054c39301510a76839856284cb138c2498f21096a1b5436e42598322468c7694247860e398c7ad423b9cde3d9a0eccb9b16ae08a45b9419595a2063456e4153831226aa09bcb6716de0f645b540d5830e480a035c1c11c0501760ba8e4f062d007e4ab8160801b054c00f800d079e01ac62f805d01aa007c213806b038a20dc1b58c44801b007c213805d01aa0024006842b00ea01ac515405d80ba004400f841f2162054a06ac01f0856109c15e405d88b2003400f842b0852107c035845d002204bc2c680d5032a22aa00fc06b08ba00440048453003e10b4211832d076208ec105805d107a07640e7405d803e10b4035845300120cb4008843108ba108c1d8823b041623143e6800d037a017403a813684771174008801f08460ec4006842d086201ac2cd859f03b20b240e7812f192a1f4446388431156017425682470e6104de518813700d6282c1158a26803f117400f84530a4e054e09b806b186e318c1158ad8826f04dc035801f08ba00440048453001a10b4211842908620cb443f83b110ea082c2cd859f192a0b24097413780d6007c22e80110012114c09b852710ea054c2178425065a0ec41054153803e04dc43a845d08a6149c035800902a608ec12c8e33082a082a12cc13702a608ec2b3801f001200443de887508ba114c293888b00d6003443f83b10866082c1b7832b039e20b414380c50f06096409687e50226098e1328a1a84b301ac00f8ff304c621a412c827d110e14241ff86ff1862090c61e428795be0714505426380d6007c084810d01c200bc43d8757072e015c516423b803e004443a845d08a6149c445806b001a08cc11d887f07620b24096820b05ea0bec1318ae518fe0efc6374263803e1ef443a806b08ba15ac44782630f060314571859315bd098e084810d1fe603847868565223108ee035800908a638cc20b820a82a7007c004813710ea1174229852700d621ac0a98e330416105420b819597860652105cec9188e31b41e18ada832b31041468bce82a7007c43587bd111601ac22e8011001a116443f812f0b1a045c2b78bce826f01ac00f845d0022003422c841f085604dc435823b025e1634146828f179d04de00f888b003e10ac3de842710de01ac004800d057a20b403a84b100ba28ba06ac45d0022003422c812f0b1a3252035c01f08ba0044004800d08b2035409b8195050e070c41681cf00d6107c213842b00de082c0e682b510d604bc2c6828d051e303a035c0d5032a007c14381c3105a073c029888b08ba0044229852710ea3b540a9886f08420a7c217806b15d21ef43ab82b104c60ad40e682f90402083414c88531106043c0ed80a682a7114c06a8195003e0a1c0e1882d039e3b5443a845d0a4e014c445813706ce12ac441820d09f2073423382a105820ad43de886b051a0a3c09d86290c5a1a4439690410a12221c71e8481101221b418983fd07160d5c0c3815317a10a1e0ca80d5003e10b41514195826e089c114801f08ba114c0ca842d084e0a1a0cac19503b204dc113822908ba00240068459054e107c215807500de082c0e682b50b1a03ec00680110856107c09783cb158e0a7459042a7832a076409b82270452007c22e8453050f149c58e419581aa070c09b82270452007c22e800908a6073c82f8287109a12ac4238195065a149c509836b161506560e7842b0f66417c50785590ea2084c7f684f91cce0652143c0d50012114c214832d032b283c1b58b04826f03541438137085a10a421881d9039e2bec0e18194850f035400f845d08a60a1c21684270a4e21d40e1882d039e0dbc6618afb0786337a143c0d5003e0a1c151c1d9039e070c4164287803e21bc06a800908a6003444584ab09621294441882d041a073c0e682fb05820ad43de806f0476107c719887515f6007c41681cf0e7a03143c1810d015a00bc436831319064214540423b90d61ef4445845d0022003422c887f025e163408b856f17e10766004800d086201d403782c32219065641e80c90f6504de57d822d003e11742298137084e065209bcafb045a007c22e80110012114c0068459026e076403780750416073415a823b0a4e0f2c20f8cd70b1a04bc6718be5081a0a4c455423b845a337a0ecc01f08ba114c21581958a4e337a09bcafb045a035400f845d08a6337c29383cf198628f40e1836b20bd03ee58e822719bd035606a845d0856114c00f84310a4e0d4406a842f084a117421580110762114c004832d003e10c4293887501f610248c1913081f7344c68c83bf1611035600f800908a6003406a813701f607641438875054e08240e781cd1daa0bec15a819505461084437806f047600c43c1886d018a0c4c58442a7803e0764143887500221174229813701f6)) (q (ReplayFast.packedGroup 6 0x1245ea46b587de152a353c0f116091a7e0058f768d3b35ec71680db004605f213fc23104fd1a5e11785248d2b077453f4691851a363213fc19904fd03fe120824301fd0a2621b82888a4718b46688e8f186909a6834852281fb09a407e467b838628b2143c2870ce707040e18a108cdf016c25642898d3a0a2232ec24316e504de09b865d07ba0f84650465d8cba3522336c3db1a5519761ed8ca68c632e9c1218b748c5f0ed471c462d8c5a089c1148b108c5b444c56b462b84922dca30cc0490e39161e17682df0b0d1766104819c8337091466a4195951a015454a415382a617640ca40fd8336101430c80fc8c533b5c10d46279d0e36e2312cf270a75185e00b8b8a8663385434283308b2f165c1158229141515ee2be857a8c2b001c732461389c60d0427988231fad0ece28183b28c233f8c71f4601809602b439c410584f204122ffcf911afa0f8a2f6c0471b9d178e1ac84ea8bc3026488e809a8bbf002c00285dd88ca48522ecc18703222bba2decaad0b7a2aea1ddc3bb15722e041de8ba487770eec55883c316fd17465af8b5104562aa21ddc3bf07762aaa075c0eb01d202ec0b045bd87b22ac22d5c30d01220dfa2d4c881115a085444d45a7844e08b45bd42118422065a0a9c9b302a626a22cfc5bd1c5d166656d8b2904522bf22cbca3122fa290a256c4ad14a516562de82cf1fa619ba2b7c42d1c5115b61168ee9031244d43814565831245722acc55b089a41fc7a0848e8aaf078471845418a0613a229fc3cd20d914ee183844a8a730f241d8451d9f523ba228cc44d08aa149228bc3cf065513b61848ea689d7118c73244e9817a4872273c465079a13fc1928323065503662e48e2d01b1132618689e88963184438744a59c5a450216ec2dd05ce04aa23cc249243111763758f531d451166282830f1c31111e00382608553140c130c3e521b904e606182a904c2189c09c444588c63c342138e8888830d641f2833c887b0c3422f44398ba20e62209c22b21ce3d82207c219230e2f22206c2f505fa07a2204c6a11bce36f43804403885e04b2049c09314d90ffe11481c11d290f8e0ee8f9a80ff01fc0bd40b1841e02c21cbc2431e750e3e2a785110dbe11da1c6c0a11cfd009e2f68026870f0d8401d43798312090c8ae4163825a058c097436ba0ca11da1abc24323ed0d567b48c6686630f4c7b58316862b0d240c3831486270f9c16442f39f52144a16dc2cd173a0f9c69542cd87ca0fa45c3407f80fe0092164c44f21b90b16177815e857b0ce41b241e39c2e19740f140b5840a02d2152c46509fe3cca150c2ed0b6d05461e4814f06820444006830b0672054476a832d1e66001400c84550a0a140c1f9837d06fe0a8415e81e7054a0aac6c0814305350af619c83f306fa0dfc15e8fed01721364160c2f90b6d0af604b8155054b2b1c5e38be5181e453460342a187a60a84151c30721de0cd2150cc9f19962c3462589e91a5607f60c381fb848637120a8c3c90222053c19c844f08c611941d880bd022a02fc0a881f5194630946428239194907d60fa8aad16222b5c57c9177161d07d666581f5171a2e3c11c8b5483eb312c8cd8d2282a32b145a08bc518022f8c8cd8bd2829f0c9c19280070277113c1d8411187560eb42278f2a8213118c6f1848d04f61582055c32d1d560c92054d02f0c0202a2039c00f1d6100c606180c510f100be109878c805b0b1416182bf12620ae44a082fb05420bd40178943029e01cc4a780ab006225542ce84290b3e108c2dc8565129a12e44a88469021200b44a340ab81560b0c15f811112aa00c60a782c3057e00bc4a182c512620ae44a082a105fa10b42148423128a25244a683fd0061044617a859d0b7102ae21180ab08ce0b0c15f894d021312e416182bf005e250c039894f0722053c16289310572250417d82a105fa10b4214894512920c4c1fe803112aa135449e81f50df218b43368e9106ae0a9400e810c815712e423382c3057e00bc4a18073129e053c162893105722504150894708462534214802d92920ff41c88167022e10dc2f084470df218bc0fe902f1d2204ec49a891d054a014c01691b880e7053c16182bf005e250c162893102ce0ae44a082fb05fa01cc4a8840302a2255405584b9099e133449e8947070e10a427c846703f6252c211894d086e044422389330c5e3a4415280e1021107ee1c38331087a1afc2ec86910d320d54151801d00f201fc74c891c80630e2c0b381170ae61c4421c82bd128e111c03c862f0bc600c409d893300b2024448e415185860ae415f8941059e00bc4a1807312a2100c0a782c51262059c17e842d0846251427b894d071612e42b984390e6d02ae17e84f680e70bf405582c3057e20b4418807312aa07ec22f84f70972132c4a382c10b3e0542160c44305860ae415f8941059e0b1449885290b56108c39a894d0d6e045c16041fb85860afc418882d00e625540178943058a24c40b382b91282145c0a885290a76252c216842307f225144a6838b0e11054617d8560829f0afc161882d1062170c2de85c1129e25540398950815711e427c407385f60bd42ce859f0b7216dc2b284c90a7211e422f4031859a0542017c2c505860afc49882b912820bec15082fd085a10a42118945129a045c16486290c56185c2ef802f00e6053c4a08931129a) (ReplayFast.packedGroup 6 0x5dc60b80bb175a2cc40e58241043219847dc8e2d0302061c4fe90610d920f4c8a0417781ee119423181cb21e103062fa80f708ca0304338919b181602ec5cd40c18312047c07b846508c603040bb84a303720d0418e835b064206642e582311572041c1139165125e24dc31c84310d9624ec25584748b9703dc23280bd229e2ca2251c0f708ca045469780bd171d06e607b8465067a06e425182432181128e6b780bd177906e61f290b9174905de08f91430b96191a060c395021e03041848189023e03dc232811502ee430411b824303722c4469d867f0926125469c8e1b1a7906e608f818902ee03dc23282310612118c830833d03320d0418e8671044e19fc8b289370c72128c564417782ee090c7dc867082ef0f4c18480f708ca0454227844d02ee18b45888d3b0cfe459424984950c7e18f469c8d3d1bce36cc2d6839d0e36086a0bbc0f708ca0fac6b2411f823e1c0c39686dd0bea08a48bb818902d608dc12181b90e5e05dc399821b1b7619846bd873583463e92399c28d22791cbe8bb818902d608dc12181b9227a18f46d9909c8e27113c2268713073506e6114844f077e459431f863d1bce1b640a38f1d0a2606e45da470381ee118c2fa8d4d0e061cba398c35b21711cbe07b846508c6085c397472d81ee11942318217061217d4396872f9ae2467405e8b3723362eca396c3090dba1c0e8bb8189156a2d1c8b28dbf22e11b7607b84631a991a4e442887710e21e1425580c5111a10c43df46718d2603da332c0010dae06c60d881a9208d047e08f80f68c9f0efc78e851307a643122facaeb01ee119411885f5195a03dc2318cab044e18447a18fac8c2303dc2318caf09e6138c44245f5844e03dc2328463195a32ac658864f0e0617d465483bf0c223ba4659464fa3b232b2308c3bf0d521c0c4c38515080e16442c98f8b196917d66568227017e43c45ea448987a63c7223fc5ed1a110ff6121816a850706241414353877e386c72f83d30a9a3f9478e434b892e3422141cd9f22c9082e7038fa483730f4c84f40f781ee06e20cfc30921e903de0cf80f7091107de739866522e103de10b80f703ee2fd207bc2170176330c5828b7d01ee324c8cd8488822f125c08b41f7842e07dc68280bd16fa03dc8cd8c9283ef085c1848d171a1106e610b8cc2822f0efc1168049038638fc308863f0c76181c6c580cd022e06e20e3c243031205ae6e38efa829b090c8af41478c7a36cc31f8607077e049683180cc81ef04942308217022a051c05f848901ee33fc680823917e503e660d8b0481ef085c0a38125091203dc1ae844f08fa004c008844d08fe03e4067810708c208c405f8461042e05340b589e5161603c40c3892282d7085c11490db030e27141148461042e436c0c3816a829b118410b8c9917a208e464d40f9846e09041228e0b193903de09281470912118405f8217067a0f4c1f2820b050603dc1228bf90472346a07bc125028e122410b8461067a0f4c1f2820b050608a41d08231017e0e5477d86611c5a0d4c1a589ad158625e44bb80db01ba3a7486d80f701f2008c0a681f7038e19c44b586ab078d0d4e77d86611c5a118410b8c1b02d62712141c9e51a3e2c2c0788245044e1cca105c147067a0e841f28125091211841188395019e085c12a84a50506007410b8115045225944af820b07fa0f1c2fa8352894b090436e420b867a0f4c77d820b1f71122610b8c44828f051c12082171925067e10b8b04828f04942308217028e067c689864f1a29067e0a38125042e04540cf428388c2085c08a8d01161642ec1138fb907a60864105c1810cc21294883419f88c2067c105864f22722c2a105c28306a2278c58483bf081d067e0cf828319fe2c247ea90ba833f0c2424b81c31d7e475c583416b93ca08e44f1416584523ef20a3c12508c2085c6238147139a312456a820b0456103a0a3c21708c2312408a8c4321760f4c75e8ad4824b085c6834123808e37ba05acb05044e3112047c18d1f2d01a68e9848880cf08a416c406582ca05ac0b389211236247c0478067024a01940a382f502c1019e0b5891b011e019c05a89290e5a24b40cf8e9b1249019e0b3891f02d6246c0b289210f061e1c03480670e5e048c00a472f924a1cb4496808f02ca24847c0819f12511cb60478167123e0594490812705c20582047c16b1236059c48f808f124a01a474b408f82d6246c0b28921011e24a4396819f12591cb639681651242059c48f81270d011cb60b5891b02ca248404789290f0a05540cf897d02ce05940248dd2840b080410280708e57036c704817e8e530a3c2c9862886c7156c2308363091d1c96210853e8e4700641ad8e6485b306440b941e385b2078a035c04300d51c4622691f884b7125c707424b84b6092a387c30b20091c260238ba28e030c245f44413877e104a37fc0bb24211bee23091d48bdb125c2f64611877e18422ecc2730bb11be627d91c2854b0f3415246f788c23e4a37ac0bb243d15a623091cc897702f47a8447386f60cea223c503088d0c4e05e8312872313f48e042d5860e3aa4774854f08e61444298847707220b541fe83371cba12ec22185690e6d1bce2ad84fb08c2148415f91cc804f0d340c680271dd51b9e1828df088730c2421c46df800e178a36ec24519391a766c7869d06691b6e0248c048d7f))) (q (q (ReplayFast.packedGroup 6 0x1b2c2a7853108e2168c27084d688eb063423a46c1844e467a34fc1dd1afe0f8a33cc35908e519c605682a68b87403407883411eaa036a0b3c1671f1d16fe2e185bf0b8225b232ac14b03b64862327c3091a09191e06f80968c67125c0e185ce8adb0f0c2b642d985b23ab4775462d83224002308c17f06e6075c3754433802210ca2fac3412171172e0c485c7849245722bbc42b025d14ce28190dc8a170f4c751443987b20efc21c44ed893a090c14786c088f3052c23c44b38836420a253c3db01b9124e182916e87f700341fd443387ca0b221ead1650c8240f21a9c1c11f89057e070815e868b0c3471b429d85de0a7213fc2750219085e027809e83ef42f40334177808e175a042c04703b6364a041c0431b4502061838081243203747ff860d010a37da040c30701021a3c19b808701063692040ce011fea02040bf416b8a9e14ca08bc30521e5045684980f78256109409840c19db6036a008c0f708c6030462e80c1186e03dc13f816b0182119408a84b302ee004463681f71851004608b811502ee138c24980c102d603dc259827f08ca08c4231801109e6085c05e85d1094e221479e4177802205ac0608c6b017a2d7208ac011022e04542498176822b09fc06080f708ca04541158c62822b09fc08b80c1068a0c246e08db304360a0436c8de5077e3ba41a985150e26164c6404011822e125c08a801101ee03040b58b55017a31346db827f08ca315461a907718b218b42318c4f184a0c242098fd90a16315a008c0c101ee118c62e80c1186e09fc0b58117018203dc232801116ae131c6318c27017a316c38f841318ce31941f5870e84ff030456c416b82d6030461b41f5831a3e4206cc14b008a03c406c416b822a05ac07b80c103ea31342328c5508c6313c08b827f18a6124c27687011bca1b6462b8ad706a70c24227822b077e3f648508f1c84ff04540b580f7018207d4626846518aa118c6278117092e1c0462b827f15ae08ac1df83530e52316213fc11701ee030408a8465046e315456b862d077e3b6439486670cbe31646f386c50c9d07d6060811502d63094060811502d603dc05f8bc508ca118c06781f482d7033c07b846508c61134005816b0aee39241bd8473202e0c741ad832107aa02fc1d383e5058a041c12a855f013e1a7c13f81e703ca0a84180859d028a10ca2bbc0cf07aa02fc0ae80f708ca08c41ca80c118c646cc53e8ad9045601140a587e70bae309a1eac0c101ee11941ea8c2718c62b64120822b077e3af420783d320c2273a285c23706a50f560608c5a868b030407b846518c505ae07b8463018211940b58345185e2b8463d8c71179a090476c80bf0cc231ac6bd8ebd1e760f4c83089d0868b045c24980c101ee11946138c63236609041848fd915b105ae024816a82ef0304630416b8182318408b84931ef203dc232823108c6030408b8c3115a230ac11586111b45045e0608c5e81d70a4c73686550aed030607581150182332a082c6330c7103ae06080f708ca118c08280eb19de33e45f58b0116f202fc673811f222e277a075c105018203dc232846301d6045c57f8cf30cf2277408fc16b20c1045e0608afb01d6125c0e18105018203dc23281770b8e08b471f863f1b7a19041a289db06b6047c8798ce908e6045c2ea434581ee11941188463017e270c8308e5317de157c2a788891cb905de060817706122d4a0b5c3d302d503ae0608afb0386041406080f708ca118c0758cf307aa19e40e58e3f077e18fc3038bc881d7041406080f708ca06440b7898501d6337a08bc047150504161a2810f01ee119490b80c115f604142858049018203dc23284630612045c8938cf2820b142c07b846504620d1402480c108c6336466f8cd7031e064411680bd01e2449c3c281051015142e0608cda8947128c28589590a1e2572285c50d0a16256a251c95312a214244a443458182336c08780f720c2394c2328231068a030423181c3092e128c5428a8714ce2a242a786370abe2222251c497038603dc232823106b60304231847309e62bec66c8cdf19ba08b427188850c6d0d160608cdb01ee03042318cd9038647d4643417781ee119466f416b877e08b478e81470d4206043018acb0d91051e7d18ec31e39047e1848cd681d703c476340c181d605dc2fa80c122ee08a408f81150386125c11c863706122ffa075c5f5018205dc114818902d6090c8bb811f01ee119423180eb09e6051c3208ef30dae08c4442880b09c606646b087311731051e0bb85f5031242d406040eb8bea03040bb818922ee03ac0a39165155d051e0bb80c10bea45dc114818902d6090c0758b9d01ee047c23186390c7a35ec6d98fa51b720a340ed90a914ea44441bd901481d717d40608177045206240b58243046e047c07b846508c602f405d80eb181a352458f8345028e4592075c44f07d6454c870854b211e16cc07544898322184a204c36f064d05de2fa80c1023e08e40bb4345877e0c242044177818208a407b846508c604540bb834515662e841df823109463c741e9833d20c20c840cc8489127202ec0c389c8894703dc2318ab320a6047a244c0f708ca118c0bb8ab3046203045d083bf022a0d1411481991376061c8b289390c7e0c846f38489067906e6830810682ef0304591811e8183047c07b846508c604540608cbb1a66) (ReplayFast.packedGroup 6 0x350c6a58d470b262e4c6a083050c9e0c1c69082ff05f609e42d087a9122613e4487846911820d6c4f7816581e22c5205ac3050c9e006c00c872e811f0c140b3864f016a0c246a38239195211b46a4808f088a27bc66b824302ca316a047c30902ce11b46a48239011e350c05a8d470abe0c246a0854f19520c14327844918b60624412819906b611cc54a81c31b5d11b611c808f093e059c1848ca9060a193c6a1800d0a0216b477e90171a820dec62d8a9508d7076c760408f8612059c6a28ca9060a193c6a1823908d60e0454a8f13067635041a0835b09c627bc236808e88d7059c1848ca9060a193c6a18239001a11ac6a086df088a19644f78a4f18b6061c0e285fe88d7059c184846b1952350c7608c5a88db3e7c23a446b86120774654438d871a242c45f846d10490e361c6880f08d2208a1c6c46f08d622f20b3c303001a059c24f85050472117c00883e507ce0c141e984151e9e14e42148d0f16fa16142c685a3050208ec6614167860a059c684838d038631121c6c38d060a059c582823907ce2df41f28d0f016a3434006844907a6330c122822b0c16095c72d8bf4871b0c140b3823907ce2df41f28d0f016a34345238cc3060a09141ff8c4482cf141420a823907ca0f9c05a8567000211241e485391efa002c00380110dbe13d41968ed51e2a157c279833906ce10b421785e1020e02cc0ae8167071a16ec302876300fa1fd2302c39300fa16fe3b785090ee116ee54c8a9f14f229d45038a83038a18121c9c7fd0a1220021c6cd591abe29544fb8a9d03be0e320b3c5bf0fe6236446f88d50f9623743ca88e10ebe10ec202850905620e4c0b3459b9a9a354462e8b17045a1a4a287c4a30a1e166c2a78d5b18ca072452b459b9a9a31740e48a508a1f23b4444850f122501a61ac846300d1162e050876e8b130a042c5455586120c1c690454388420cb227ac00700220caa17cc3c91ef90abe1e48f4e853b04d43d74239860a0c241838d2119fa0f2418383091a423df45fe80b51a52349462582391995096e45388b70a1222ca05ac305060e02d412d829d19fa0f3427a857d093e0abc29e82f889eb0a7418383050e8233f217cc307053a150c691825b060a33f41e68f7d17fa349405a8d270b7646dc27182f909ea332c14688b08a870a74183825b060a33f405a84fd001a3bf41e6857d0b0238a429f851f817a0fca14ec25b016a168c27e800d060a0f4c1f383e5053a118422c843d0b02147c298c35909cd0a7605a825b07ca141c0068305053a341c2aa83cd0cea15f4822429d816a096c1f283e70b46003418283d3053a16ec7918d0f1a122df462284010a6e1c146de8cc322922c1214ec4fd016a096c1f283e70b460034182830307a60bdc2d88563053a117c2be82af079a147e6878b7d1926342c0ee8530853b0c142328c451a1e2df464981890d89096e05a87490a860c24182864f08ca0c1c69084fd001a0c0c22f857d079e119478a82af20b614f414e856307e21b7c80e40b584b613f42cd844d016a3df420d851f0b0902d6182858917ea141c2cd8c450aaa004412d902107ca343c1f38b7d016a00341e984010e5a2a3430b89e103221d6e5828fb919851cb60a580dd0c1a19246eb8c928b371624182825b20420f9468783e716fa02d400683d3160a166c66182450c16396a2cdc589060a2c142cd83050b122fd412d902107ca343c1f38b7d07a61d6c546814b0e5a330a3adc3050b12096c05a84fd001a330c182902107ca343c1f38b7d07a6066c12283a10c162e2a3abc14b0e59182e182801713c2311460d82270c15162605a825b04ef11941e68ed4816b096c27e80b508ca0f342cd85270a4209dc3ab8eed0b111d5e20a825a850f098c2568135050d02d612d83051a1240841f383e51a1e2df45238305188a07246618245016a3a5212dc25b0e9300341828f230c9d096e184830704b634822f0c5e101723dd417c8f648e8b138c3d146558492195212dc30904b61d246a2874508423dea3a2c3091a8611941e78e89061227bc192834106b21d123a4c3050c9d096e3a4836705020c1400083090892350c3278d451952316c0ee81c30b9e096c7d0818109c212346a04751831207ea3a4c3050612350c3278d4508ca1d2419c83cf06491d360e7872f0ea51d2618483050c9e119474489ef06763c4c1a087459a82096462d4741801a19d239dc5a50f55122e2d284670a9e157c48a4401860a0914661436d817246e47f682ff091508fe08383050612157c1b58b1d163e2c5c2a788df119a23b43d2838508020db411f83c686d70c942af8107065a006c1a0836b0e6e1cec0c88d51172a08b439ec0f104621e1239bc9cf13f227dc4f8822d0a9e08c4444436b8e6e273c4fc89f706d627c239bc7370e77318c62e8b5718ca1ce62a780f10f491cde39b817117362e541b5c36b1f4505c6078900d0f261df42f391b90c721d1c0b88fa300b6295239bc30705b63594881900c8e672c5c09a8c048e6303c43a340598e62015c02c88388e631f2402d87b48e5f0c2452789ef01422a52396c28d16b50dae2a7836a8e3f1ea42b587aa848f38e477c82468e37424435a42c189f20b0480b47139c1a39740d08d888e1f3f3475c84748e072fec380c293051e2f8236ec28f1c8914c612485311e151b161248f6f0a633d7429b44718e0e)) (q (ReplayFast.packedGroup 6 0x2f413b813a806709e4086802d21120fa4143838f0032169401984871e1a13021c7c3e721110a1e13c80ef00d200b4047830507a6408468883e707ca2df40858d0f006611cc6858401210212c406d4069805a01a4810830504c70f9468783e716fa0604200875b188901a601683c900d100863d480211181096e04789fb13e6164c4fc855f078e27c2050ca9d13ee295433a80a10e8d02c62df876280d302c403483590c09067608c836b162e2c7c50789b114d62c742a7858a8233119427f91b1085a108c1524069805a02c428f84f50b220c94392819d016200b4034851f071e16441928367000a13d41f38181011e112433b810908421384241842d085e08c40b1815d0d26073c11984a304b60a1c13187d302321eba349cd5914aa318c0e490968cef02c4302c02d0a3e06622c8c463033111a62c885ff0c0a1e943c784690f45181633a8605117e1dbc466890b004212ac4f946058a12181233acb9b13ee03c458e460591d211a445d45ff9aaa35342c98d508b231ea448987711182243c010846913e10e3e27a838f0655147e00c835b1e2a13d41c7c327089e0a7a058c19d005a06041838d2b0b4a02c400c8f0d1a4611b42438d290982157c2a78341006623b43d2838f018e2c32243c46509fe147c765446d860e34940478d2d0b22164c694846509fe46c2058c5a5060e01a45268a911a4a023c696819d005a27a405880a10ec617fc3b885931a52119427f85270a422c348d58fef090e1d1c23683248bff1d8c18384310e962c3406480c50eb21d1c139810c8bc302843b845a5879200b214ec3071a5234ac1af855f0b49067601683c9060e01a401683e5149a34940478d2d0a06067400c8f0d053a34a486a85930bb200441d88c4b0846072448988f3109e143410481d505770aec44645d9860e2934281832d1d962c3405f842d085e2ff409a87dc853b0c1c1f28a4d15220b341f4850308ca3cdc7658b0d017e10bc5fe815d02960a720cec30700d200b41f28a4d15220b341f489e9016202840ce8b0c8b770c1c6928d2d1a52164c3b88423085a0ec40088f3280d300b4182830700d20f9467e846f0aeb02dc272846306c913ae1838305079233f2237c307005a0f94047830519fa0f241838d251a5a0c1467e82771a52164c281818108923c3486a80b700220ec46258407084623cc489850d02e618ec35885750b46151c11b90db199501a6016830700d211bc00b84eb0a56312c2a880bd0bba04ee1838d2b1a4a023c6968d290b260f2409d8f0d0abe108c2d2c3c71a4504ee1e4813b016d15461838d2b03022e1c1838b0d199609147dc452b86b61392275c02d03020c148108d0f1a1231141f38b7d192609240e18f8888df0c1418389e913c211bc0cc44e580360f24204406980d200740cc44c1860e348c6958d25060a33f40478d2d0abe34a42c9854f1226108c214842d029d0f1e2a7891280d300b4182830700d233f423180b682cb164c07cc0f10f5102de1e48ed480d30c14016846f07ce2df4687818107a6324c1248f6f0c96183c07c402d811e0c1418483071a9634843278165088a27bc05b8d45005a35242da85a500d20f1c237c01b0bc50f1e39780b10ee501a61ac88c30e86111436f865923721dcc03480211fde1eaa016c0b706120c1432783071a42059422289ef06b2350c0478d4b07d62e4c7808a4f162a422407886fb1a8e01a462d8593045a15740e487a9005a08d43c240b786120c1432783071a42059422289ef06b211cc05b83eb1e021cbc05883c6816f0c24182864f060e34840b2835906760c143278307061234840b2835908e6111405b8e99090635240c084eb099a02d458a877318b61dbc2958fb919ad02de18483050c9e0c1c690816506b211cc22284630e2e3fbc13d8561162a13ac1e780b7016a0c943a3876308db10bc062874a82cb0c241838d2102ca0c14327835b0331059618481651a923504182864f1a86023c6a5846d1a8e157c2c9854f122610a42d082fb0b7511b60c083091a8205942368d49060a193c6a183071a42023c6a5833b041e0dcc00d8a4f2372316c0e490510c721ba42378d4506f61d32237c44909c61302236c30508de193a0b2c3050c9e0c1c1848d2102ca11b41ad846f8032083a236c307061234841f58165172635046a1818113de11b40828473162a42246a284f301e21d12082c3050c9e119418483071a420fac5c98d4306820f3c76a8a4f18b62c54082905088db0c244f783050c9e119405b846d0e5e0f3c76a420f88ca399205bc20f016d11b618383091a420fac1e3c30917262c540ced0890e6105960478307061234841f590d508da084418490d51a86023c6a58d470b2605944858913085a168446682c3095e212a0b2c30706123484182864f011e0fac86a846d1a86352c6a38593172635044c989910aa211bc2f0833906b6042c4f7819d076a05920cec3c7033a16821e3c3050612243c47988e1111a1ea427285d901e2213c1e384af0d56234433b8421086e241a2f0c309060a193c6a1808f1a96351c2c98d410302316c0b9863d0db214541da85bb121e11a446045bb885a1684833819d85fa0672237c3091a86023c6a585930a1a11bc2dd8469121e10a447445bb918210a445d446f860e0c2469083eb17260c14327835b021627bc0b2c1650f3210a43d4446d8612) (ReplayFast.packedGroup 6 0x9143058e5b17ea0574148814b04760a7430e4033860a0c1c0198057033633f41bd8303011e008419c83e507ce0dc46888c770b6a10845be842d13c2041c353846e8607015c18180bd0982015a181c05709820c140cd805700660c1c67e8cc316fa324c1bd8d0b017e12d20cdc4270335083e05e920e83370e8402b8303060e083c04784211a4a34b4006842d085e332c0b2819b21620aac25b420f841e0e841be803287430e841d4c35900c23c121d0c05701f20ea421383a1063e10842b5800d06de10b421784871c8229442ff87330fb90ea607c83a9041f0c1c7248057084e10842b58487075a34b469480bd09ea083c28f43a98752109c019837d00ae03e41d0835b0842121c1d683ab085a02f428184f3020e157c487890b11d20f1c3d143a981f2015c284831b07520d6c210856b090e0eb41d5842d017a140c08385b50946138c2458d5889472e644fa8d6309462c6a245c4e31ab6122c6ae43a9860e0ea2284c0f900ae0ffe21383a08753349c2718d24874313d41d44057860a0c241838d210c9e015c030833c84cb03443fe4057861200cc1838d2106f63514182864f06ce0d6c1ac89ef1a820dbc2178d4309e6293c27187d704c6138c1a0861304ca46e402b876c80670c141848307006634843278f1301f20cfa019c30700660e842848511199614ac1da831b079a2c34694822b07fe34942ba86530b171ca46964575860e34a4586822b170e44b44f481070e790ffe1838ccb079a34a45c38a4d060e0ffc1208c9e87ff0c1c1ff8c4a8a5714241838511170e332c1d080330a5613d46cc83af1a52312c2278503065634ac00d824507fe2932295c3070a220e84019852b0ad634b41af85090842147e1838d2513d22e1c2438d29161a041c2c980f10a3d15ae20a914a8a5700cc1838511074214ac2a8cd290842121a295c511074200cc1b28421041f0c1c69285070756452c2818d2d0b26083a28fc42d0f5114461d0833e8a130e84275c0bd0983108421383ac897b0c6c1d4c42107590e860198303060e023c0b283a907420f9c6928d2d00c2108418f853f001a10b472b84b79a522ff42c98291046622da1d4c033060e0ea466543a180660e841d4cf1301f10e8601984eb07410e9e078877c874305940cdc4210762140c1f94165811e0c1c1d383a1017a13d405f80f906b20d7c6658bfd13d234b45868b87020e0a44078879f0f1610bc3bb81130d021de2019c30506060c1c67e8cc322f6343c25b83d307ce0dc45be804b048a066c0198015074210b40b2419b860a182c5824165860a0c1c67e83e716fa023c6888d0907a645ec6878011075202fc0cd8b05223e34344f0810702c912de1828307067e33f225acf7917e912c600c8e40894703c42374487879a13fc1d5446f8e3e1e7a207c241081d11b648a88fd0a5e2272034c069121d0a762b5880081f3018407c83650636108418e831f011e0c241838d211a5a349414e8503016e0a7c586842f085a29342ec80bf0b262ff469481350a421f4c29e856b0fc10a76183831b061234842368119041f10b414e40f980c20c6c18e8021011e3c5410783e507ce10b408c855f020e114c23789f10bfe2e5407c8b1688df041c047848708de096a243c9f708df06441c74453903220a4412877d078f142433a42638322316a107c36f0042083a030c42700c1083e1848c5b1a8635046548a4f031207240eac1cf100901860ea83670042000418483070892316c6908d4304c611941078f15162a006c52781c9078e05d431f863b0be61b5403084b50e5e1384239848d1a8a138c6a043c786120e4e1138cd684c707541848d43011e352c62d8d470b260d9c184844906de293c0e490ff045a2c520eac4f5011e0c1c2728421085e10b414f90b1089e140c7328019046207541f38107071e09dc33982631ab2072452a438f98ce2d5c4e78c6315b203c43d4859318bd09de13b867501f61e1213bc263155e2c7c79a8afa84c708b43df920710ed07566258d25149a34a46658d2b039204ee8f38c9e80d3246425e88e080b3016452d81c118d101660e2867a8067095439f402d885e058a010c021060a00b41319020804304ec0198069005a01641e4802107ca075405b827708e613d419291d1053e10b427f81d10212157c14342bb87261fd2143c231039e143a13bc02106b204ec0cc41d582761642010c02d0792016409d80330302023c1838d2d1a4a27a45c383f30aea140c8dc8a4d1896414431c85e703aa00442328463076234a42dd83650846164c01041d58a060f241838b0d201a0d0427a829f0649074633a8d65011e359c2da873b1abd016601683c9060e04ec01683e713d2023c69680cf05b60fa405e8575161a0164694846509fe046429f829f084638941924059860e34940c08a4d1896414431e86d90c761b5431c85e7039211242c9822d096e14441b38d2308c60c941a0802500b208240ea82c30575016602c8431109d04ee0168307027609dc06783e707d20b6c6928a4d0b4a3c3408c846d038a348c86a8d290982153c14e81d1109509de01683c9005a147c13b830702762934692808f1a5a0064034802d0302312c82881c90c7e18ec2f98d8b050e34a42c985d908a639047368bfc850f140c000830708ca3cdc7658367161a02fc6cd8bfc84ef0c1c2a88c4a827700b4237852b07e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c23283af1a4a34a404780211a5a108c2c9882880f7064418483071a420ed41e68b0d1a5208b47d1863f0c7a181c36c8bc91dd2144c69582db0a9a140c2a482370aca327a02fc307004a312c1848d2108c60c94194810b161a0ed41e6801b1a5a34a45268d25045a164c855918a80b7015c18383091a42009402f846300f61bb469480eb1e5a0cb46258ccb04623a3c281801b10e234ac1b68a4d0eb2016c09d410b801a1162075c057060e0c241e48d2080f70c1c4f483091a420f241838d250042118c012832d1896006c5268c9f0392061c0ea405f86ca015e03d805706123514724805e80af00cc03d819b00ae009401080eb020b3a241ad86c908ca423c1c640eb83ae0084047803300f6066c02b802506121124082810b067235146a18d4b195227bc26e818d0b46208c409881f102a076c25584af051610dc075869b0d6e1042085c021011e00cc0cd80250612350c65489ef031a208c40984ab095e20a4402842905860c9423285a0820b0084019819b004a0c2408a8105071a14f46a284d9083e11341924105822a0fac019819b0216107c76a8107068200941848ca913de316c58a8b93031a04140b84115811e00cc0cd8309033a0ce4085841f0a8600140038d45083a13742c18114833b0084012838d0abe119420f832483370c246a0410b889a0c2419c84db1a8901ee02b81d7006601ec1ad810b089a113c008846506420c4c1d783b11e9e00841f283390846157c26d80b31a9d042e019807b06b6066401281d7006601ec1a0835b0162059402b810b1956353c72481db152d0596376855f088e044e1e4832c82170d041ad83c9004a00cc05886ed0ad604441968f2d0746111c22a84230166483c84984d904763582059c107071e114c0a981910e6d02c6012844900420f941f383c902320dac2af8b17163e2c740a9854f1f0d01ee012807b01170f24192408980420cf203dc05703ae0c4c2328011089e1134019833d0866023c010855f071a2e546558d4f1aa617fc26c82490a723fc4211889e80af015c019802500f60224239837b1c920d6c8bd8e43011e00841e484f923020b0408c8213089a02dc1b5815300c101ee02b803300f613ca044c03309e501ee045835b1d32022401283c901661bb419f856b0222133420b8423016201ec05e80d7a41e058400f82f7021901ee203815d00f502c62238433065901ee2af8255060601ec6058d671aca337c148816480f702c403d82ba81670f24045835b1d320094047833907ca0f9c08c82c10abe1134050ced50339022e012833d07ca0f9c1e484f923020464833814f05fa0bfc10984e50abe108c08582350a1e0282044ca9701160cf453e83d307ca0f9c1e48a9f14ea04640448a7e81172a5c012835b134a022c15e86ed0792054454e856b082e29f45418aa114f20a440fb408b952e0cfc72183d307ca0f2453a8a9f023229fc53e8089a19a2a72030c02510261d3c337880480af00cc1848d450612015c02fca9503b632a202bc3091a8211cc724835b004227bc8c08d4304c6316c0e18804806700942318e6706b20c94194801b1e263c14010848d1fda0f241848d4513de316c654837b030e1cbc3a7402586120c1c06b8d21004a0ea402b402580c20c2406b83071a42015c830802506de015a012c30901ae27bc6a0803301661cbc02f81ff0049017e18480d70335009601980b300c2035c397876700ae099418d876307ee0c7c18e83410eda0c2452789ef1a822a544c98991060e34841b383050002060401285ef0bd217ac0fc85f11c3a1b8402f8477055a0cfc1b98e330112022c3b5843b05ae044c20886bb0d723acc35685530789099606b830900c20c1c19e8d2080c30c2418380d700c234820cdc2630e9d035e06b80610335035e06b80f9817e1302030c05701f20d64030419b860e332c183819b011e34b4692805701ae02fc210853f1a520c1c80f8c4a83370c1c692830700ae035c05f84210a7e34a46658b0d04560eb41da8f290b150596000814b048a454206bc3070336059402b8b0d0aa20c1c0cd816500ae0a7418d8ccb17fa0d5c696829100662a44000822b04ca086c33086670cc638b431186b106e2101c1d683ab017a140c5c38d2b0296091406b811c86e30c1c3908d2486af015c14e831b02ca15aa14ec16507fe015a132c22b060e0a4431485931a49059602b8061060e066c0478d2d1a4a00cc5488057084203e41af816513d214fc694859306de10b452680b30bc1066e02b819b04ca0d6407c426580ae01840cdc057033610840dcc50321060eac008831b0c29066e02b8f0500ae066c0dc8057033609948308421090e157c14e426580ae41841324303973a0dc423642658066015c0cd833d06820c7418d831f1c660eb40ae84870abe0e8433a8265173a2e544dc8b7306ae2da2132c3c704ca153c181426584ca23f21e3c9f101e22c5a1d0c3090f4a1de41b8814b181a46d42a78c0a86e32e745ca854f17350c0e4fc80f1163d0a760198a6b134a2a5c54f8a750e722a7211dcd4f13ea33746af8357195d066e05e83e7097a0cf202bc3050612341402b819b09d62df20cdc305019e015c0198a8d0612341421384c10ad602fc6888bf502ba1c0411987ec80af0c145828305061234141838cfd07ce2df41f28d0f011e34441b883d300662a34006842d1986) (ReplayFast.packedGroup 6 0x301a082c461087903ae1f38e48819300046c140c7882a42c2062c3730e1d02e62a58581076502d62d6805a8167077c0008122816305f432585eb0c1e170a050cdd102f9024e121824117390246805808fa1221512045c2b7026102260008e0c80d3070434f406183ba358202bc1c3038228fa00fc01f01cd00ce1ee800b1b1e38b46bd833706e63c62012c49b004300046d140098dd63c5c7e14001860a008466183050042324c02b844900020c1401080091c3e090c1208d0f004a2df2004c30500420024146828f17ea34440b38f28804b002418283070042150467e402180120c1c2248021004a0ed41e68d290066349403485150b2634b411c8f2917fa018412b8cca80c3008418380611a4901a601083071a4a015c00084490dfa362c0db80618386312a019c021060e002401283cd0a45009601980210012009411c8505075e0044796403380420c1c6928ccb189600cc18380211a5208a48548d2c806700841838025189600cc69580091e6e006c6928b0d149a072475f8243193d00ce010800900ae0c1c019808f059a34b464f8e9f199500ce0048021004a0c1c3768d29161a00cc05e8b871996327c02b824102fe372476c405b8a8a1b0c2a540338012140c1e483ae80430024010850307ca00cc0089213210500ce0048021088e00940894021804a002405c813b004200cc02d8061079201a41928359023208fc1b58b1b13622b642448b1680d3009400480610792008404785b500b602e409d8033020e113c008846508c614e40e8855f09e6108c12d8453071e06446a785ff00d1018619f805b8042016c78284f301720094004805b0dda00cc09d810702a2108c1e48f050abe114c03d80b70462109420a838f0b3609dc0c887370ce5016e0128009079202e409d8033020e008419c832508ca118c2af84f3071a05c2019c0210012009405c813b00b6390c1f386ed1e0a015c1e4838102a202542128231100e217442a87b90192054a010c025001202e409d83c9004239241bd8f13011e0f9c08c855f020e05c405985a108460bd42db9017227e11547994021804a00241e484b9017204ec0108151082a105c21184250066024c2688f81091a016402d817100c21bb40cc406181721234012800902a2108c20a83c902760ce408c855f08d1016e1f3820e80b30434083826f00b500ce0128009017204ec02b8033100e21743dc81530192031442a827f0f0100860128009079212e405c813b00ae390c08380210066201c3c0885d02a6031406387b910aa1094152823080430cfc04782a10012390c1e4802502763c4c08c913f0abe29b405040098612016400483050c9e0c241838d21004a0d6479c8e670112006c7f6848c80130c24010800900b335046a1805718b63b04654400986120c1432783071a42009479c8009003601846f6808a80430c24182864f060e34840128a9500421af44f78d430122350479c801b016a073c02c875281230c2402b809080430c241838d21060a193c0108f051a8241844f78a9500ae350c048cc5b0bda37b4769408986120c1c0448d2081170c241838d21060a193c01283590dbe118c1928659162a316c1e78a4f1a86462c6a3406180ae0004184844900b206da02fc2910435015e0488061060e312c045805f004a332c058805704621bb479b801b149a072474a8c9f0482090c16d40b180c20c1c625809b844e2c3202bc0610136015c25c8885097e0df4439409180c20c1c692408b8aaa018602f8025020a053c045805f01d6026c246805700c207746554061804a017c0a78105013603ac2468341027602c40b286ed00ae12e40cd85030a0a06741968111000e006c211833f0702105c059920f0122073c143921700c20634658419d820a0f2402f419b804a017c0a78105013603ac2468341027602c41e48f2c829f009402f80eb020a04ec04d848d089e00442328313020e05c40a783210a720ebc7a783e5084606662af80b282e332ac58b8c5d13e22e540c383a6829f009402f80eb020a04ec189810708ca0044227809b091a015c25c8539079210542118327075e0e3c22381d10abe096c1c68453030e32aa09dc01906b60f24193410580be026c075848d004a0c2409d81051a8104ee02f809b01d6123402b8309027635044f78263104504ee1848d4109c6350a08ac1df0d2903ae02f80b98042418478281988137017c05c8005003600647f6809b00be045402b84b901d5045605c8115041a0bfc17e805f0036015c25c8025061213cc231832507920f3c62d8d471a86293c58a8235045a0724417411580ae12e427b409b80ae12e40eb8307193e0784548837d013502e602f802501720ca402b84b908c613ca05cc05f00ae12e405c80eb86b213ca05cc057060e077464f405f860a015c0ee8c9280af075c18280571a16017c54681db192501ee00882c880bf0c141838cfd061234141bd8e4922f6390c1e9808f1a1e2df4688840100be137403d814901ba38b43308621198501ee04f809d0096084c05c81d309f1017e1829019212616dc10b82e30e06224a02dc0bd1bf9015e02b805b060e0c2469083c9060e0c24690802500323cdc6948e671a460cb4625844f002234941d883af082a008469684230b26327c0c4882880b7015c1838d270612348401289e900b6312c02f8d23032201ec0a784f5064a)) (q (ReplayFast.packedGroup 6 0x16be24d81dd0999169602281668b43062404241ad848606b22cdc3c3231d164e24d85918092008228bc1870a2e3e5a13fc49b038209fc0ba458b892e070c21b4583848608a42464581817a0b522bec349226640ec343457b84ee195a2bac24309c915a60ee845e819307040644565803200522afc0111cb1156612282cc8aaf2d345a284b71695155600b80148aa70a3c245455184ee199a2a7ce7106051536122848c8a370ebc28d8ffc88930c2c232844889f735ec6c785ad093e05f40bd823703ae386c7a984de879f0c2c27d8465058237642be83cf0a41150e0ee80d480cf019c29ec641063906e61f2833f082a06e40a8453983860c742ed916c8a6b09dc8b9453383860322298c44506b2083a28eca7b0a3a272a296c5010ab60f343798e290ad208bc255826b0a8d14ae2ad84fb0a5613ec0828f5907d6134c37c452b87d62cfa28fc227043114761d38a248a2f09dc325451585760c0a289c3091b7a3f2a258c1dd095100060008712801b0034258451180021472287c0010d81142600085f889ef000436640838002020a279c0011f89036600080d885070004141408580020212275c0011b4105ae000816a89cf00042ab44e5800236aa271c0010cfd13360008ef6898700046ef435380020d4a0bbc00102ed130600090fc897b000487644b7800239da25ac0010d2112be0068616895700342bd44a9800237ba251c00d1e45125600091be891f00047d8406b800201aa155c00d055512360008ee0891700046c64489801a39d2237c001214911b60008fe88237000408d4469801a2e2a090c0010241117e000919888b300042eb4453801a388a0d6c0010359113e0008c10889b0004879444b800235e2224c00d1d0510f60008da88877000478d443780024212208c0010dc910060008d1687ff00046c243f78002473a1efc0010b990f2e0008708878f00047ec43c580020f7a1dfc00118250ece0008d9c876300048cf43ad8002429a1d5c00120dd0ea6006908a874f003475243a1800241721c7c00d1ff10e360068d9486e3000480141ef800207ba1b7c00d1cb50db60068e4086d700047714357801a3bf219cc00d1cf10cb60068e56865300042e4432780021712190c0011b590c7e0008df6863b000436b431380023702184c0011cb90c1e00086d0860b0004225430380021b3a001c00100050bce006872685b3000431b42d7801a3a3216ac00d0cb100560068014859b00046da42c980023752160c00d08bd0af61f480bd0a650aee37484c2856f0034230830f1c46156c28084bb07ca1be42a485af0afa3c3c12842ad817a3f9a07fc40501fd0a761e6829d09cd0a861ac8463079a14c414ec42106490a2e3258f0a850f0004900427f9bda378208cc11902e109de00085d484cb00046dd413b87ce04ea131c243036d096e1a08c7684af06240fb4247830e07da11fc001051e011c852423b87b2091a0ffc00122b104460008be517aa2f1c0888c0503122b1c113867f22ca18fc0d885d4822307fc088823988c60d7c00c8e64846b118c1af80190a2d03d600080f4842f0f6c013421384524582107c00d061613ec2ad8e8d0ab2477c17b826d04e6151c388823d0af616e20ffc00117ca2f1c5638227138e2f540c3867f1b4206bc70241f986b242e20e4c1730c7218f46de8d8f0d961c1c36c82d483330efc1168fa3028e457431e852d21b1044e1ee8249183638247b7411197aa07e45fa8bc703fe2ff408881130a0e13ec5f28ac7044e0ef40cc81c9046e30148d0855b0a920f4c772839906821a84532848e83ff2fd4089805517ca2b1c11383bd23e247bc81e8b43046e1824565901283f32f1c0fc8bf5181a2f545f2824302262ff41ec81ff158d0666000819883ff089c1de8e6a83f32fd45e38c0d17aa2f94121811323de2b1a0cec54d033907de0008ea0820b003408241d5800219f489b41139806044c05e8b4303aa2f520e4d0a317a9044e60181130a6607220eac00101ea2f920e4cc0d178e2f545f2824300022b1c113819984323b843308d7b02fe086432f8dbd034205d20a7c62d1d9e0b62091c0011f75044e5ea8113180a053c5f28bc70312048a0a7c1c917a9009e078802682272f540cc8bf517ca00340008113181607242318c03180e06dc6048459181e12540a741c9980607245f241d183ba38120e4c243048230341f48b42836f0004344419d9b1e35ec19a904902f9066e00082f283332f545e381130223044460541919d9a3ab490241139806044c60683e916862f94120800d08c2300c27f830f08be12441e58001221e15a2089c00d0002118460184ff061e117c248811317fa0f4c5f282430dae37043678e010e16363c0be8535066a06048b54171890e1084376411987ca0f3408c4167800247fa0b2c0011f5504ee27f80bd242618d2089cbe5178e044c6028c0317aa04ec000800d03120c3c0b28c0b045245dc0b98b430c7236f4189833d0d9639741a0849108ee117c2a78503181905960c484ff158e07ec8cd8c0d16863fdc20f8fbe82272f940898bc6829f3f6456341139806044c09dc3e717aa000407a8b428227300c85d89c7022608a409d8c0d0a822d0c8b08bd48277044c85d89c7045205345ea41239b8a2b1a089cc031816044c5fa86df1fcd044e6018c0b09fe43741dc8c0682232b1c1e1822d0952) (ReplayFast.packedGroup 6 0xfe607a8a7487372a34535838b844e459a10ac3190c7d01fe046804102220fe403f81db008e09dc32b847e8367035490181891a822e544f8830f071901fe0d981db008e000c13b83270d1e192c32b85e5076e17b410a8d2500fe117c6a1830f0d2a0e345cb42159a86482c6ad41b3808e09dc33386570c9618fc0ed841123c605fc8d6816d042a06ca18cc6831bce0c6418b839907160e6a205c9b10cde2c321fcc08d0816089c023861704ee18fc2568174871710d41fc838b21c51046023871c8817283c30b808c87fb0c2c2b24125809a19ba046ca830b16336a020c041011a04920e9c01100262c6c58b83fb03122c7c71a83fd163904960088013024a074c54b818908162a6c1fd8a9f1c6a0ff454e440b952e062425c8a6b1546138a0e9c0110026011434385a107f61762092c5ef150502360208125011a02f4008810b03a6004408580bd0a0a0e540098f950cae102c26284608817063c7578cdc811b02f4008808d0216074e5418a751ef22a6a046c011021602f42828395008a09dc190864b0cae387404684ef0ce6145c7a68b870d360b6c85d408d808a332c2ca818f011a3372092c041024a17540ca8a950022004c5418a6b044e060c54f8453092218620c1c2971ec10496092804082ef12442294125800e04140928a8d0bc62a42092c1050022004c0038045024a00740c3851704ee192c0bb85e31996349c7b883fb1a5505de00880130d22330c1fd8f711a1d04960828567008a001c13b8003064e199c354860302ee178c69089e919963c341da8125161905de02282770e1a199c3258d0513c233f44c58cc321760f4c352841108162df40c183eb1a1d02360e9814b03c20232082c05523e63482020c177008219fa05cc3490006385434283d31ed64342020c17714d601040c381770c6e14140828a8d1506371411b8241048629d454f83e901720d5a082c041020a0d242fc404182ee01045358a751506089c024845889d33db4777404182ee18dc1878a6b134a2a0c274803d0aaa0102274c2270bd20af454f410582ee18dc27481048d3f29ac53a8a9723362a0a06bc3e701ad05860b0810c89d32a4428284e914d629d48b18a82820b05dc08289a48bbf090c2e5c28d059904160bb86370a0a0c3c5488261153e041400c8445241a005454b8a750bbe299c2e5410582ee18dc2828261153e29ac5468a83044e090c86d81230312124454b8105153245a454e469b93d213a44dc46958b9227ca349c9f322d227da2cac59513b11a464f085171a1513be1948d7b0a52376c27745a78a0a13a45578b9d13720adc2d382868d0f01142da46359b1639ca2f5cb992286353a2ecc3291af617640c48f7105062c7a2eccb170bd6354a230c045063e36cc2308eaf0bb23f24277838f1ac913be6b085eb16351236113848c88c32abc2f58b9c82ef1a1c31b8691008a0ca40bb81670b42118427d84ef03122e540ed845e89df0c3c1fd83e91fee3ecc7fe4461808a0ca46bd81db1b623e946a94177808a0c846c58505061e18d434984ef044e05dc230838f098b13143394177875a05dc5cd46938a0a0fa486e4635808a0c7c6d981671b6218d41c78d608d231a1c31b850521ba36c421e82da8d1307042564687808a0c846c585c919b511ae5ca846b172d198e19483211af6362c33144ef808a0c846c584ee8bdf011413b85ee838f2e540e38b9a8cfb34944f984451a1118de31b867c8cff2a5c5418049050629aa33eca8308022a62224c4490cfa386c11b8219044e2c5a33ecd0707a62cd41cc45a18b42353a31bc5d50c6d13862318324898b3e54377804506520dd40f085a51b2e040411b83d309c213142a5443999c2337c21c8afa8bab3e543338657008a17240428cdb0baa0a340b6821a8cf70dd40f082ba8c6f19ec31b8a948cf718dc33d45ef83b6192c32b85ee8cf7162c6a14677a1920082289ca9703122a6486485128c6f18dc54c90c90092070c8438657228a2a0a31bc637008a421c32b864b0cc717248678d4c8c6f198c31b467599b6113c5cb46738b92355a337c30d0aa9198e1868045210e195c2e48cdb1ce60eb432ccd57071e3562327c1db091518de02290870cae172469246359e8a0eb46b245958a2e33720c1c2431bb63dc46e18f610a6e060c2ca460b99ae143c58a45f7a0ae283a277c5c916310496113812480830114020441184820fda1efc37307bd0b4e1ed8241010106fe0e18497000213ca0c2c1a102f5059e24d843706ea070c24d81dd008e10dc3058371010a0ca42088167037e0b4c37881850bee41d42778fb48c5b125c18e42d9892e0b62314c24107b63642311c497048d187605d85648c2f010c0e0846d03b6192c32b817f036608541d9461383820f2a305c04703b6455c1904475869a11d2304d07d16c11816621871916a917fe0c685cc8bf340ec024832682c30bdc0b045f1868206f47628c768bdf3e942f68cee84170f6c6cb9125041517ae11385e984861232035c1dd00d5175614685d489cf0dd427345e7a2b63be47ad45e186ea078449f423b893608ea03fc18722660d2403f45d987c219522ebc28d20f207042eac21d02f206ca2e6c049210e192c7c8406b893601aa2e4c1db0bd9171611482868113077424d80888b87125c01043c583820f122dfc4970a2516ee1b8844c8b7301242dac28d0961))) (q (q (ReplayFast.packedGroup 6 0x13c1fe8311034e014c0ce41a793b2035451e4147837e10e206ac04306a5000e00180d5028e0616682818513de2c544c98991044e053418a8d42830b27bc0208187162a34841139165061a053431c8d491af63e440c28d44828f335c06ac00301aa051a0c2c37b08e60fec23d904c828f018c02089e1160a061c66181671b8a08dc120824316fa343c0aa8ea301ca0f4c0a3810d1a1a09e41b14167844e061c0fd8fb922c2343c11b8b7d07d63a8a06ac00300c6059c0878567030a069c0df80d50e3906fe0c38001035e06a479841a7936225c44b78342830b2bec1de89d9030e0d2481d8f490c86061419341678006018c087856702ce069c1c589b11632061c0df421593622c7c58c82430c45069e4f48b0d131e26340c383bd042a45920b3c0411996276457d8187077a336c0e18f111e9218e41a08d7b08e63e4466e408d89920052039c0f51725000e0208063000603340398d05162a293c66b822702660232080c181006a09d4895408d962a089c05680171a0a13ac0d085e902ce06041e18d4906e600d46a386f71f864402039c0630082000c066808d148e2c146618489044e1144056804f01ea2df40aa8073012e0dcc0eb816703620c0c15d810109a2342a0b3c4eb04b60cca046c0630082000c066808d077a069c10f8227045a28f466f84890dee059c67041a784fe04cc7ed82770766069c8b9427f877a28f424480ad04fe0d0472a8f8316e60dcc039427f9e5e31dc07781810da506861d986af1de10236066804f141e2bec0468489015a03d4557815500e6025c1b981d71f4e2c7c099821f04521bdc58e413389261992066c60b019a2c142878cc2819b010c046850f077a02e63738cda811b072438e40038ace0074027827f00ba023411380031a4212bc527408d947a12bc665405d8816283a001c01d011a013c08780b9019a017400140cd877a0334257898f170e332c4c6824106323b7a066ca4d147a47c450c405d877a013c0aa81a102ea017431f83410c0e379c06680cb026603bc0968f2f080e17da0d0c10f034a06841d684af131e332c4c6821b0632199a1d6c0cf003a293451e830d06ba42e46e583f880070ef41d980031de206f41b38dff207a293213fc3b100d609fc1138ccb237a337213fcb0d237a2c6a0b9c1731fbe18fc1a0860715963cba05cc01d08162c3450791bd008609fc58d406381720abc031436982222c34665914f1a490bc64f78d450092150a05cc0b900c60bc4088804100920c3c13b8369074e278406a853a86d3012413b86670cae18fc1878a4703820f8c685838f075a330a05cc06305e204440208459009202e218ac1870afa089c6e2831521360644120836907821aca05cc505017209dc4ec8657199227ca22cc30f074e012418782770c7e195c3338459071e0eb42e18cda875b0eb40fc8a5488b33bcc7d74453875e0f4c766443981aa008212dc18104b5018e08880630092335c13b86571992350a1dbc57b22890bc617883b7022210e41868049075a09dc32b8e731992196221cc9e9030e012414686331a490ede17881110082012413b86571ce6332469291bd1aad0bc666180410222018c1db82f08823392416d8b9321c235221dbcccb08e60d04186838f00920eac2e18685062e0ed47a791e516310bc608880491de63f6a12fc3ad1a51018e031811100920a3420090870cce097c10d40d589e6068c06a41f98092175a0d9c2290c4d018e088804103f2018c231830b0092067c66e84a307f610e2031c0491fea1a1457d8cc3077a43444ec81b300c628f20fcc11100820bc4665844506b2276423981f919b90bc657d8cc319960ef41db82f119b90ede1db81f913b10ede24d83bd217e42ea1cdc469148d0a9e58282d5141d07e60c385cc8393125c58c41b3877a48248438ef10d0a18fc1b383170be237fa0ceccc305aa28f20cad16919bd018e0318cda82cf02b46fa83d90682361c7ce8c7706ce0dcc8188dff054e0732020c041022201fc05d81670d3e059c020811100fe02fc54a81670082044403f80bf000e2a0c0ca85e3033a2a42092c4970cf9023667e8a47024a278203fc08d0082044403f8167036607e41cd897312ea2a5454b841b1e52062429f83d30d3e299c54e81c907d22a7a1cdca970312022454d8213153e13ec2608a988427090c77a81f7185a0ca20fcc1b302ce01fc046819d08c60c2c54a810b15462a6c2d78faf134a00f42b2419d80820444231830b033a2a7c1fd8a9b153204540e185c301ea3cc401e8a750c3a26920cec463048619dc61683d904860c0c0ce854e8367059c289807f02ce02340d98a91088a2a7c4d281f90a6229d41098a9c8367059c03f808d0366111412189a5030e371453541b39522059e03f808d008204441cd841102ce011c0ed845f0c2e02140d9818914a1059e231804703b6117c185861702ce3a0406a864b0cae0edc2e483f907f6355a208c04703b6117c18584110c2e021474080d50922062432583b707f214041ab89f1172a0e3452843f9973a295c1c689f8873701fc046839b008e198a1cdc04704ee192c32b83b70b9234946ad81f90ce901fe0208111011a01fc546839b1522116454a830f1e520f4c2298a0714d6089c0c889a5071a0fe222cc97512e6159c5358343844e0ef4249831906863f02229c50f14d50e6e1cd8a950976) (ReplayFast.packedGroup 6 0x3ec02e808900c606242df817301aa27ca031c30b00820ff41d3803d0506018a044c05d0006010469182d514a2010c064405d81f603d40ca80fb008205dc0c4807300ba291c0cf8125042602241948d0f09f6342a0cfc01713c22c14113828680bb01cc0c4805d0e3a480c13b8f9880e7062400081a9035e3e8202ec0fb031216fc001804100ba3494039834f0112176455790e1163501ce4dc89b1044e0ef40fd8fdf0bea01ca0b9c5bf14a5017607d804100ba12bc50c8a0f0312089c1de81fb1fbe17d452b405d803a0624526804b00ba089c1de817282ef065407d80030082159c6838a51132e26545ca819f1a46051c0c8817700920d0c58b417788ae000c691814713e2010413b8329063e3f6c31f86670742363c6f291ad1a9e05dc1148d53089235420cfc30d03222c5c0c38227077a07ec7ef85f51aa506560c2800301f6143c58b419194a20e9c4f8418580860f120c1c017015a44aa0bbc3d91eb60cdc1a083731e5e31dc0819031032d059e0248110824b0e6c67e40fb800633640c485bf19b5033602783fc8193035406489f11a9e0d6c23940b9a1d618fa046c18909ed01ce69589f9095e295a031c189141e072427b40618022004c59583fb164d00ce7798020800701840018011002600cc03180b9024a01cc04681110176059a046c01100260a3402484b101f501ce0318033000601cc00180130022018c05c812500660184066808c824b042c082c3fb1a910336146801100260a8c07d80bd09363de41328b9a811b043c03080b900c600cc0018011020a097c05e810b011a394c85d828d0092112c2d340b980c600cc001811b00e7044405f80bb00e5018e019806100060044009805500c602e436f8125022202ec066816707f635940f8904b163d059e11c81a6824b004c008828d0092067c07d83fb020311bc6b240fb9abe35840bb8264817334341148d0903860b62031c03300c2000c03186df0172033414b8183219603ea066c0f50d8d02e636f805501720a5c7a240b99a520a3402482650b8a0492031c24300aa3434114834b024500ce0018011002600cc03183fb19c1018e031806104720642031c06100060044020821502de2bec66b810b19be330c024822d078606440d080b88067000c008852902021b7c01980cd199500ce00181010dbe14a40308041072a332c0318f0d076a456c35186a900660eac4c241018a52000c00881990476033613f810b19ad01a666d83b91985018603081d10006004c1c78195019a01a411a8101017a02fc088852d01190406009838f1a8a0bc44f781dd02ce46ba034c06103a2000c1218069023604448d780bf1b8a061c4f7406983a2090c066819500c2000c009838f000e002c0208f0d06be083c1e681111a8a0ea403480ad149d03360ca806103a2000c14580cd0556044405f8184819b000c0e88061032a0a2c0038041055604448d780bf0176089c6a48b93019a0904527915d015a040437b42ab80260e3c15180bd011a0b5c24891a48547351424d91a48517046c08891af017e089c1558d04841f3d140248e810ccd06560308003032a1b7c69080bf06d1065603081d10006004c1c78105017a02fc0888195056e3bcc2ef808c832b349c7bc8b86811b35847bc8b9c80c3000c0e8819500260e3c27e8011000e0a2c151808d00c20b5c2ad820f06820f3c1e98ee7066a0c6c34585191c5236cc10f84ab1cc101864fc91fb00c21332046c2a3000607440ca828b052e3d1408880bb028e0232151c00303a208d4145c05500260e3c685849b1a120c1c18483031b1636f46bd8e8b22923e3412091a8832b0154009838f05160a8c36f81948547342c2d789e085170154009838f051608d42e98cfc8517004c1c7828b0dbe3c346938d2b076a077483e86450d8d0a2e02a839500260e3c67e8d0b1a1e42ec83e811101760fc20e8c00303a205bc009838f19ba01242998cda84ff05bc66e8049031e33840ee8e81051508ee6618ccb0772336a082c1051a0907460018013071e074410a827f0476043c4c28afb19ba27641ed81871f22044c3258ce10d1a3b44107423b822209fc10a81d10006004c1c7823b0ab6083c1a083cf07a60a8a11dc1470022001c4fa823b13f109fe11c821483a3000c0e882158332000a0e8c6df1995066602a8cc282cf089c702406399ae2bec4ec8cdf19c2061c0cc400380c6000c7be841b061e0104027816708c60ff429f810b033a069e0c881a7011a061c6e282410b5e2e620d3c9b10b5e2c6a0cac9e90b5e349a0c8cafb13b2337c66e822d03a1059e031800300823ca47be83b507a6106c187827f032a059c10a8227032227840c38dc5033a09045be4191865e0f4c0c882ab13f20fa44dc89f3048241ac8ae81a713ed0aae09985e8842b2c1486389b082cf08541558cfd02ce2782155c2271e5214141559161018e1a4a155c69b029a0b6a10acb0d096608520caccc315f6031c0ca8cda84ff3df41da841b061e0e9c0ce80b901ea2abc2878a188173330c05c8a3c834f06041b1419d88560aaa046c0f51371000e0ce804100c6013c00183fd011a051c4d8850f05aa2672046c063008202340c380d5034e03d40448b870cf22e620d3c2d5034e2932046c04f07fa26c4046822700360ec44ce41a786b20c2c02781550832100c155842b09c10676001804100c6)) (q (ReplayFast.packedGroup 6 0x2a8424c8123044e29aa107c047047106b602282910895063e10d80619b660c4a02cc28f008e1252026c04d072a018405f80bd022206b40c78c8719c63374541821700b233820d6c1ad14ea476c6758b7c835b08940d68c61184e083c63341ad808a0ca418f8d7b1b6606b4148844b03c3086410d41ad996a3d346b1406180c207846308c37145629f461382a9035a31920f0c04d03c201841108a7f153601ac503422180c201341108235195e0aa42768d60846b0aa411a848f02d6024a11ac499146e00fc11c4221996a358c52c82a9035a35a20f7c021007a0052030c04d00c207866438ce319ba2a0c0f082a919c207bc10b83731c862dca10bc249091d01860268221042e29fc53a8aa115360bcc24c82a902220c7454f829100c1085e1548217046908e665781150aa508d665a8d631ad22e7c12182f30b4a0442110c04d0442089653f8aa119ca2a6a110c04d042908661138aea842b085410bc49d03fd085607a8cb4841f090424741f984ee199c2a68f67044e0a4459040b3851e02ca0e9caa5004101360e9804d061a083c0fc83e71e52014400a420f841e318461b82139456309c0218568841f07ec03f8caf0c2628da026c04d03a702fc05e811103e207ec0e983e5067e0f7c0c541d383f602f40e981f08417000c6598c8702e62baa0fdca7f000629f20f8cb5700062da20e9c32f017a02fc08881f104760cfc0c583730bf5062e68583b91aad04865be83b9172d0136026920b022215040fc81fb2106101c090818b051a30da026c505009a10547df41a380fe32cc6578cab1962126c0d1404d83f601340e9418b83f601fc657818b195907ee53f807f14f9074e08881f903a60f4c32941f996ae01fc5b441f187a6074c16d8b731b622da20e9c3f703a632cc1228c8683a7000c6308c6516ae078423c41d196d211ac5ab41c98526193a0dbc22b1861067e568822915e5016e28183e5061a11040b882a900220cfc160819f00b506be14882c883530a3c16441618542046205ac10b002214141f2851b0169044e25082c0821304241ab835909960cea07cc3e503521be202cc3e50225007e72180bd07ce483407c801f02c201620d4c50307ca0c3421982c1033e0cfa0d3c3c91c55068e11485108343042c00882ae833f134c1c040d787ce02f49068f2901ad06761c282888333004430a40b58a0202d20cac4650539064636f82ae82d300441d1406582d201920c5c047077d03fe12e80fe830b012425a41778af20c7a0b9c2450919044e1c0833e81f30f9c07c811282d70e04721411b817e046a0a8c227058d00b620b80bf0bc60544002802c8237105c8584113882e0542082c3811e2503ee05f846306b2178c1e48005064a105c016404d809a02fc0a0841702c503ae186832d07d642e437a802b0dfd034e1218123059a12dc0b581f7044a0884167843f0316167a058c241036d01760018c5b00aa31140088ad9018202c426380d3189603ec001805d0bfe318202ec0110026000c1fd805d18ca104c63140d3800602c426380490006004c0088c5b00aa311406080b1098e034c63283fb0b6a3182069cef504860f6414b86a30652034c10e40b18006316c0608ad900aa3114008824101d6312c05880fb8e46273a058c18d016103ae12080cf00062b6402a8c4505a60f6c10b8a7d0082273c88a834109ea44b41da8a2b0086446a060c003186d01863348dc280831a2c6c7860d0181009e1da8aca8007009c00180611a820c3c07d8041162e03ac20d8f7d017e04140ce8b94820b09046e281870a1e0642075c0fb044e018400181110db609dc8aa406182e605dc08d8505061e0414030804101d6062402483ab1f5e480c0c2868f0346044c1534173820a05cc557417782e60184082811b155e010428280fb161a3efc1f382610836392458f811120fa2c6a08dc177020b05cc0208003004e03ec0c4875122ca18e408d8195020a35ec6c78dc505063e9411b804903ae044422e82db1e5106566bd8b9d0bd613ec2088b86820b2e4c6a481051a89046e320844c820b13ec8708d2080c305cc0c480fb004e041455381950936046c0304195954e0a3402485cf03862ad2082c173031203ec11391650c7618f46c58db3020a02fc8748110820b03ec0138b93017604447a28e73020905de0138b1482e703d407d41058022004c0828d44824b28ec1d389d6822706241a384e91e9103ae064811081ab0e9c4ec40c9883606747be408999ae2dcc66580eb19b901760088e34804f009c02e8003011203d40c480110026032411381fb09c6459431e8db30436126c14681f107f6472a064d1a903a601cc2da4089804e0174001808904822c5c11382190cbe36f48a48d4c8113472458b8049051a018e1138534804f018c0c4805d00822bec04480c907b6009c0c289d9147a01cc10540c980aa00440038cc3130a0eac2e6868f0d52179c8e2408980ba018c0c48afb0022004c04481990192044c67083fb0c2a336c66e834104b1032602e80630332010404480cf199627640c2835b225a28f2044c0550022330c4c28ccb0092022413b84f30c961cd418240898e462762031c00319b10176031805d031201cc13b92031f32008202ec06300ba03ec0018089028e27c2044c30b0006010400e83fd032200f40278277022218fc32b866703f1018e02e804105aa) (ReplayFast.packedGroup 6 0x2d418980b11b662d345de9171157502d624b8b968163090c164828d0aad01ee00f81a108e60d045b4807b009e3df407c83b5050232cc7b386670d060c5c649407b803e068465986bf093e39241e9847306820dec03d8c9704462f5a03dccb1022211c414686611ecd019e006810b0022031a006c30d00f6003403380bf06720be408c8f5706060c746bd8641016202d46788a41232e30ea05ac0b5022e2dda05ac43b021233d2058cc8f146a2b9c8c88c2280cf003405a8cdc801b01ec00f80b101e2003417c81191eae036407a8bb7175626f40338b5c81b3077406c830301f62ebc4df8d7b1f9903ee121803e81b3339406c8c6681e302c40788d61020a10f408840f181620774078816101f62d341468049095103c600180f082c341f408840f182223de430440b180f603c405f833916d202c490d802481e303c4657414d848a126c03b812317b608ac55f40f18d7e009203dc07b01e22dca08bc44d1c0207d44db8489142e01ac5a840f180f6337403d80f1093610ec67a84c30213434c61f40f1990e01ee03d80f116da2ee45d58ab70ea22d72082cb49051a471c16440f180f62e7413180f081f302fc20d85771ef903c65b4807b80f602c607a8cae80f702c407a8cb3003e013c08280bf1e52106c1e982450936113416683130cd20a04385812f086201ea058c0f1016203e46608bdd193a045c334917115e903e621d80f881e3046c07841058876016e122805a81f73de46728c2081f31afc07c912317a103c60788cb31ef20442078c49b01e103e624d807681e309142e5811081af010c50c40d39f462bda05ac593022101ee1228f670b1214da03bc28d0ab1016e0b28cb4809b2e7c2a08d68807f2e6c1e38aae805b359c1e38b20803f00b40268a7d007e11042228161003e2a7c4d28a9d14ea29ac1168a7f030e171a01fc02d14fa013454b81fb14fe016c0c48a9f003e03e453a402d805a013405a802d00f6013403b8445003e273c5ab8ad9049203c40d38f0500360f4c515803f06d501de016807b186e01dc2768c6680ef01ec0168c3718ba260c026856701ae07c408c8c6300ee12e46f980d280ef10ec630402d80f6013402d802d19c2016c03b8445003e27e4049822080ef016c6a9801f02c22e748bb8d64805b01ec02680fb003e058478283d31e2600b40888077008a19540ec85e881f701ec026801f02c203ec0e38b7281f70584124816b01b3000c6aa8ce322ee359a05ac05b18c901ee613807b009a0cbc05a805b020a11141ac8f0513f2442c1e982db163e03ec06c8110820b013402d8d6919c2046411f8d64816b01340c88c87195632cc1f280b5023241846568cb113aa3d0c0334101893206b203dc04d00f602fc05e8111008a040408281a1190e07e45b4410599ba2c6c0b98b98820301ec05f803280f714a4026807b02020d6408281612216069c0848f05000a0e941cf8163085e1382080c14d009a007c08c8101190e32d4658828f093a09920a6c04d0972041425c807b0a5201340a681a30932083c64341a387960ce40e08a58829b013420d8f7d0a7e0ed40d18c8680f7044403d814c835b0a44132414d806632d402680d70203064428290dd023206841e98ef31abe33746a784bd173100ce25c8111008a00ca07cc249154a07da03dc045093a0082026c04d198630dc03d813b19be2bec8b48cda80f7013403b80bf00f60aa4670407b809a2dcc61b8c870006338c10a8a8280ef2dcc61b8c870006338c541830d0222011403b8ce10a0610cc1608491039101de02282770c9619541248f6f07a6375c0c38cd921762762026c04d151a29f40fd8aa100f60f9c19e813b06822a745358a6700ed01ee53f8a7500b309040b2404d809a01645ab8c4507ce0cf425d813b0682319c63191e115b1016607c80bf0552013403d805902020ffc659410182020f9c19e834101f202fc09d804d00f601641478047042d040602680f9017e01ec02c83ff16d1016665a8b9f00b20f9c11482a91ad20de40a68d55217627ea07cc04d0222011407c8291035a0f9c05e833d02760aa41a08101042f085c10d8cb11b72199c341900715d5086e2a88dc2842f34342c18c92835b09dc333821b044e2aba07cc04d0222011403d8b9f00b232d405e8229055217a46b4407b897607c202ccb9f0276359a026c04d00f603e422381ad044a319402c8c66835b111c0d686dd042d06b62278447035a32d2112c505093e106c7be920b18ca011c24a82810852163207cc44f01f108860c38fb9163d03e603d80bf009a03e4154821780b232ca07cc0bf055203e41b7820b94b245e404140f999663ca41e9841b017e03e20d6c047041503e6122849f0a0a0c3400a803d04ee125438682811e4901ee08880f9184e01ec0d68c6680f7013407c807b022107866d88c6480f7042c03d843307a61d5c63240f9822207840d68003008a09dc325866722863f246aa8d6701f207e46b441e18222011410b829104ee199c0f04217809a085c008810b1a220ee46ae4217809a0aa410b804504ee199c1fb8efb07a601ec86e810b09fe359a10bc245196501360268a83009a16ec66e4215849205ae24e84e4809b085c54d821718c2085c026816b173101fe3a88b1a809b085c0268007195e01fc10a42178b7629f42dd821702d629d210bc5bb009a111c54f824503f6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee0428c2700320c2c1978c5f00f60e341968a2b039e29f41c181ed038a178203dc07b0221021661389cf18be02145ab824107b61a74260408583ba01a424d830b010a29f42738c5d08c619ec2604085865a0444146808480d3006c0348a2a810b0cb404240b1808628aa042c167091501a6021806880d7477418e4041848244541ed804080d315ec7c2405186ea011c199404f868e0ef46fa403f869a03147254029877a43e2008c00d007e335c008804f007e30dc0148111061a12240288a3c8023004402a87231985014601f8003016207040358cdd011a33648de84371505013e643803f807e0d6c0288069033200640148111061a122400a8a2b009e021453e406980a200fc00c835b000645e40cc830d03dd0146613803f00a21c8c23280fa807f01a46228029022200fc063800d01e60c342448a2b15b20ef43738c5e810b076c23686571f0a317a034c029022200fc063800d061a01a407984890172036404280dd01d642ec1f580f1093a0a3c07c82271fc103e60418a0e81e3000c59091f1173d03ae58b850f14a1037652b8a9f1aa601ac8de8d60810b0364001818900e603d404280dd01d60f5455740dd94ae35a424e84f681b3000c121816523de2c8205cc0030c2e0ffc52c40858006062404281d280d300fc00180290222031c68880691a1e0ffc546804f017101a601f8029022201a4063c00d061a341462d80f3000612246a591eb149e0a3c7a3806b008606246a2844b1a8246f45c990bb152a0fac2ba8d4881732c1405c8d0721760d741e983eb16fa09047dc8ebd030240fc68640b9960a0c340c4919b1f722df411b90b90176404c015801480d32c14113803f0006344429482431ec2031c330866721761c1c6f383d30a6e0e742b98571059100fe0288029022200341868c93184e03cc2448a3703822bac01f83bd017205d2028c00d195100a60348051005230dc391846519be047c57d40b580ba319a028c0f900d20d6c014805108e61c8c779835b08e600442329061060a0c7416a83d31bce176c81a807f000602d2028c0f9005201a400c844506b6043c18680f10e4642e4830801107a6005402880d9076a0e643518e2d01ba43240e882412309037608780dc81e303e40789179000607840fd40dd80320d6c18680dc81f732c408f8aea81f301a41ad80f908e63bcc2c840f98c9a03c6034802900320d6c087830d0e46037619e801107a60054028862f01b300641ad840880d301a404ec09d0b2101a60348590811337cc001917880ff39cc630407b82ce16d2034cdf300520d2c24b8b19207a089c320866923590136875802f877a2b62016c2c90522352a014c00d005a0034654802919ae316c00680031a960a44164800d065e10f41ff8411152900b624b8d42805300346a2849b001a351466b8ca90c6a0c1a00fc04b0842109487b400d801a00b4088400d805200341f386ff003d00b6014801f001a0f9c724802d005e30dc66e85af13b100be00f800d017a0aa41f38e49011201a4067802f18ca35846b28101009900be0178c75035e319a017cf5704860b24123829113f500b6643808900d2007c00683e71c9232d40178c27035a32c2014c01f001a02f415483e7061a00a4088801f001a02f4154806901120f9c72490bb095e483406380d9005a338461b8cdf19b215b457d402d80f600b463a80dd093201fc6a740dd96421d446aa402d848600b416440d9996a321c0178291007e063a063cd0f1926341c6618c450ea22c12060c75113a500a60aa804f065a1bd475181030052094c1728096811304ec00640698976003600f800d07ca140c7248069011102d66338d671e062962034c00d07ca007c75b82a9088e0db40888e49037201a4090818b1ef215ac6568c27192632c41da906a81130c34219811280f731946b28b1f0b36295a03bc143025d01967e3831c807f0864613402f995e126465a402d852200b2006c00d005e3382006c02f16e600bc006801f00f60194124803f237a45e44ec8247186d00fe032802f007d01960178c86807f10ec66e402f803e0e54197802f007e0194208403f801a007c017867908e60d0401f80651c92090c03b917907a6022408d80d90a9d0226164828f051a2d3a03bc30d071e000c63e85d10245019607a803f99662da4006801f005e39241e991bd08e60dec12a8079061a091401f8cb513aa18843308e2d18362baa01fc4b90a0a042c1c78415002211f4083829f00ce08c44b480651256258c4b389610b8210140ce402f805e01dc5ce402f805e01dc8e382430112046c01f408982c22e6203bc0f5005d016e0b38020805f32cc5b4800d005e016a033c19f044e06da017c245003e3bcc017804f1e523df407c83d308560a047e88f6702923c22017c02f018e0534657402f8322324c1dc807717b1003600f8395065e003425c8067005e0222058c49d19c5027624b8cda805f019c670800d003e019c03d8c8719c612741248e4907a60dec189831d0c1a1c2c70080dd0a6e3c2c0a485a303ae027426e802f09f101ee0608c8680cf0034033807b016202d206cc16502462e145df850d21f102d600f8395065e10441218165173d02c607a807b80ce2da402d8cb280cf007c006847306820684033807b0162013c7be80f9076a0a0407a80b521f20b245c140b180f6007c72483d301ea) (ReplayFast.packedGroup 6 0x9440a082dc8257000c022830f0026116c186800f002e1c6c0d4812b060202bc04580b9801e050405c412b8026003c09f812b025a0ad40d6c42100e906a6187845b061a1c6c0228013001e03dc17186b4808b01fc0d381830089069e187845b061a003c0568601012e066c16286b4808b062c187841d02220114119810b851a06a44564065861a003c0d380ad00c90116185804502162a0a0d4c089061e0c2c7ed8cb680ff01fc0d3c1ed002e069c0f480af040644aa0d3c30f08b60c3417285b30d6901fe0eb830d001e02b40d38065835201940ab807e80cb01940f541a98026003c00b81e503ce007c180813d827e04f40b541a781120c2c18681110316059c14681bb0ca2195c0d380030c0a000c6bd830f08b60c340bf8005046e16b435a41a782220c3c185841d046622b481b8cb683472204410816d10890686056800f0c8e18020cfc26f04da02ca0cec27504e602ca0cdc00f05ca0b9c04b419981123f6a0cac0890605010e021817a83230224182418f9506100407d418b8112006a062c0890386031402d418581123eba0a1c0890285060e00180fa82f7022401041759952000c62d417399ee07f46b9408981121932027c52300ce013a0b7c3d102a30fd4574813711c5030e1188017016600d407d90b700062ba443c879b0f9e019c0618ae6827723ac0548764824b055408ec01f1e3d04160018008820306240c389fe816b0a3c05a40f39886000c6814083893a06a404140d5989e000c69a40d389da020e24e801a809f320c6448ae71922013c6454057810602b4025801700ad020e1be8da680ff0df404c40738412060a032c2ff0406060a02bc20503d60bd4897401b986e006c02d8105030e430a00dc05b0022006c61b807f13ad006e02d8057003630dc2f1802100e6336202bc05b002230dc02b831d0c82020c788899a80b7332c0328c3701aa05d40a8805b0606051c7ed8cd713b2000406980ad011a2dcc0bc8fc306e605ca06ac06502ea30dc1878395063a020c0a383ab147a05bc06a40eb830e0d247888f490c720ed46c78452813b061c1a48ffa80cb07fc5418cc31996027403280eb01e501960328cd681e730dc6618ccb063a3fd401e83fd02f5034e00083030302363c8d38c76811b0c0c0fb8d8f1af606040bf8c7703ae0d047ee406581e601940468cc280ff061c03f408d9fce0f4c08081950682332c8948e1480cb0c3c0328c33198e0c74320808d024a061c069408da32a30ca032c30f186e000c0c28019019a0e9c08e8111147a0704046813b1cce0d9c18280650be60a4c6f48b02830b30dc665817b828e276209dcfaf199d044e23283cd022503fe20383228067363c09d80331d99032e11583c306120f1c0cd90f903aa180c1a380ff019505d65978a8282e735ec6c78e4b04b605ea0b5c04b228d058e0218a4c82c3003467e4151a2523eba08ec16706da04720a6c3cd0bba3cdc19580bd0842121c1b2856f07e5050e1e190fa8277363c6bd86112265028612080a08093011c024413580863fd2090c04314a9047e1208b60807f06341a68eeb007e11dc1e98455213d01de17d8076823b011c8f6401f802e007a07dc0fb14f90466023848a809301245384117844e124a089c55b09fe148437991ba821b08a41d98175036214f2083c49d020d042e53a8719151904261f7854880d712740354107851e14e2082c01113b1040600d85dc81f737cc0ff40f981922852079c0bf00b503c62168f3680ef106414a807681d7044405d8b7301b30f6c1828e390d1a036206ec055188903661da91a709e903268ec862c818f0a3c24e8084818b01241db40b9884201ba042c043010902ce0568017006902160e0806480ff16fc662407b82ca2cb2034c123059a0a3c0a8402b80560432028c44b16a900be00c85dc8013312c002c009000a318461b80bd16ae00bc7bc8c26805f02fc088400998c20014017800916ae014453e8c3706ea02ca028c051186e0c3c03489cf074e084a034c505069201a4088816707560cc2034cf2907a601a419a4051986e319c6728c26801330dc0048a7d03be0dd424d8005030a0212004cc37001204442dc8c268013001424d802518ce309c0ee8008804b0c3c0644009830a04441478dfb1b9608dc63283e91d4500166308c5b00a200240028c45093600945a883db15a638e2012c025007a011c0218b5707b6309c53e8a2b03ba090490c80ad0c52052481c405180a2059c00291231889014601780090936448c01e8047008629f45158155015a157c04c809706e6075c2848c5d0a2a309a017c00518890026630800918b604440b390870cae309c03f8c36801300146228c5b139e0d240288a7d00122d5c0178dea8013001462289cf0692316c00489cf069201ea004c3d307b23a8c6328c27046e093c0ee8df906e6002203dc3350d163794017839880d31a341d04029869200a2019c2370a1500166308c3700f60e54613800516ae09046728f791f1a319c08891b30c92106c6d98ad90a7e3b646314005865e01ec613800514fa00cc53e837500d100160ee849b030a04441b6837d000902ce2fd8085822201a602380b306aa365a002c0bd05aa28ac021800515b20c8430f808503ae01a462f408580861bac04f811102920a3409a811c80f7316c61381dd00f62d5c1ed82410e563e346bd8edb15b1)) (q (ReplayFast.packedGroup 6 0x4ec233804e8173028c03780e10172041400f830d061e0fb404a800f015a025c0ac81a100f2006c25c80050616115c00b84d901c603440698ae90186217c471876511ea225421a81f30a5e078a071ce930ac50386051806f012a0414002845b001e115c81280ad012e056407484d901c2057c07180b31e5e151c241902881d3044418785ad083a08cc57688ad051a321a070c00f015a025c185845b061a115c00b84d90a96151406f8e9306c23cba051c06f012a028c0d39024814701bc0888095020a12e4002830f061a014c00e83f504aa04dc43080e100f202b405140e1861a0c3c09b83f516d229fc0a5815d0fed006e037809505ee006c300902480370bdc03782fb053202540828005061e005c00e80cf020602e4294824d0126006c20e8aed1206218c456889b0f421014165824a8173047c812406f861a04740378095020a12e4002830f08b60c340078053003a409403c80971dba055c070825101461ad42d680b881470c3c18683f5026e1da444b81f301460b4432d85fc81c3116c228819d00fe020c070871501d1029e01c8279006d01be009806f001e029c09640e1833a01fc04180e0814f007c812406f81120014140806f015a046453f406f812a005c0828115021e0c34007845700a616ac1708129024e1d54036806f0f760ad414d837f00f2049426c88650afe029c1588866824b116c22b902d085a161208ac30d001e025c1bf4095822a0c3404a837e822b0c3408a811d815a0dfa08ac30d06fe0454009811c822b041426a830d001e005c102837f1e7e007c002830f08b6114422b8017085e109c216816b220a149c2c2810b95da030a082c105061a0df2082c005061a045453f81ed020a042c42d4115801e005c0568da701320bac10281ea821704546574105993e0dd4657408d861e107457681a281172bb404540678432321a022c045061e0c2c1868ae904620f4443c808d00ce072c2918c83191e050c57340e9861e0c2c186816e81c30c3c185845b061a1144292815081870c3c1858ae907a2239a045ca7f16d2056c1eb4057861e0c2c228805707220f4202bc005061e0c2c22d84510a4a2ba40618879103605b441f402d87da03a200dc45b049a024c86b40058112006c016808b000a0c3c009830b003e04940888233051a22b465b8089227500b6016808b000a004c092402d811200b411b81110116005c0b3828d1d6a06f402b402d800600b404580ad000a0c3400780170216041409e810301c2025c0f38205003e0c042ce8f8a827b02cc797830b08b60c342d6904f0a8d042e70d8008805b022c0568005061e0c3408f8103021604e40aa83ed005a000c0ba8c4b18ca0f641218896805b02241878111027a00b46a4413d827a04440cd8b1f1ad24264632419b861e10741868243112e226c1ec9042827b0c3c185830d188a33f46828d0f00060f6420e8f5f11f104e61878013061a04ae1f680ec823f02b400980b3204e03a4048810b8336094a069c45b08a2020434b40d1861e0c2c22d8451001e0f442158427085209a403a40918026040c13680e8811f0224312408d849a040c04990e4811703ec044831d00360c2c0ff8a8d022e29aa034c08900d1020622d84510a4a0afc2904073811207da024c30b061a005c05783610071011617f845b08a209cc38a902a800b005c00282f705f60114041818301260204046826b04de09b4048803b068a0124814830f0616107420f810f02821bdc1dd87cf10f2238c09c879a8093060c009800f01160a6c088804900e5020600b8005008a024c187845b061a0424187830d07de0c2c002826f002e09b401d830d06c201140418093012209ac11b808f01a203ec18786f714ce02041ed83930b31024622d8090811f005c00280450126020c22d8345011e005c046826f04da00ec135830b061a0d841a286f70a46034643e87e901a21e1a046c08d01270c2c186827b04fa15741c3408d861e116c186810881070c3c22d830d00fe067c084407f84f609f40594045861e0c341fa8255008a01fc022830f04aa02345ac800301062ea2046c089061e0c341fa810b16e22d5412188970246089c2de4045973a0c3c12a830d07ea011408f8cd30482024c44b4045861e3522002c089061e0c3402283f504aa00140698b9d025634c46768241011904ae1868d2b023f02241ed88970482006a069c30f008a095418683f500fe034c5c3810b87b2197444b40d3811200141878045061a2e24318808c80ff0c3c1868249112e0f841ee80f5199900161878045000a095418683f500fe225c18680930216034c1ec8b8681a70c3c53b80d31751042e187830d07c20f746904093861e2e746a4830d0cd901fe049862b19c101ce085818a800b02240228183000601cc08880050c02075c0c58167051a387c783811e800b01cc088800303060c2c186818b00fe0014302407f815a116c007845703ce16c404b8681003e163a039c183015a000c186800f00e6055c04b81e7001101ce0398013001e0bf403b4073830601fc039830080ff005c02bcdff085e05aa022c30f08b60c34007807f008a04ac07d80ad012e055c12886b5017216b402b40b9815a004c0078017017104ae022807f0026003c00b8003025602b404b8157017302e409e8017015a02e4009800f053604b60a0812e82570114009800f0256) (ReplayFast.packedGroup 6 0x108c08d90590a4e04440b3802b043e08bc17a825301ca052401f805f052245d202bc3cd054a015c2118e2880af11941e6800d015500fe0c5801a8013006c006803f0006128c004403f8316003401f8c5916260f3402b80d51e1a27b403e81fd1a7d015e0068c590ea2466c69f8ff7172100fe1e6803f18ce015c6b489fb16423c346aa875119c5015e633803f079a015c4fd8f0d1aaa2c848cd8ce280af0f347fb8b9e807f319c01f807d164235a40fe8ce2807f062c0c3801d09fe11941e680571fee01fc1138dc5046e09045d88077069a463434786e31c9611d47028639097e35ec01f8bba80ff2ccc55e834d04823fac767915e80af01fc59e8b330486015a03fc3cd08ca007403f868f030e07f46e2817304823bac5e083d3055901fe03f8b331ae631cc0fe89fe80ff380427f8077017a0ebc1e9807f136a0304502407f872e053c640407d879a38a4089800701e101de03b89b513a6466c4e040779c02190479d8241157a46345b1407583163212038c427085a149a02dc08900b501be04480ca80db02240bb406781120212032c08901b10186044918880af022412b40538112091a000c0890001013e04484e28093022429d40458112048a01cc0891c7100de04481b4806b022416440218112099418480211b7a069471f4005800a0e32018c08900c100a60448028805b022418e401f82ce05ea00dccad184e2bac0648c86802f00141d34013802e001400a400f808e05ea002c45b08ae0014082801b005a01e400f84df09ae103410381e90cd60bdc17582df045e003c2c784230b0d003e1878013001e00c4819841c80630c3c009800f02622bb42d48c86803f007c08285b3006e02bc00b8031008a0c0401a85ad005a01e400d8005061e004c007814500720124097901b15da236c43180870ff501260a2807901f60c3c185845b08a2003c15a82b30572014c03a403980f203ec187830b08b611440078421083e108c01c804e808b0c3c22d830d0206024c13781088063041400f85ad0b6600b403c80050026003c01882fb05360114126909101ee0c3c088841d0115011600f81050b5a16cc01882fb0536005c0498037015e00b403c830f0026116c186800f0a920fbc072901b039a05040d6812e8063007c08285b3006e02bc1808017006200ec185830d001e01141188039084e1bcc1b04045803e04142d98037015e0c0400b80310076115c00d803509b616b4016807901f60014187830b001e011402b8075058613e4240823d01a2012202bc07901f60c3c185845b08a210b4029c427009f149c024cae900ce21e2022c13f216e023201cd069202100c600f81050b6600dc057803903260c0422b801b006a136c24184670a52001400b8145008a00c41284045803e04142d98037015e00e40c98301028a115c00d803509b6120c2338529000a116c00b8549068a00c6067830f061603440698ae904621f3c477879b006203f201cc10508ae006c01a84db003e16cc016807901f6001422d8017042209b413d8549008a0d1201bc049020a115c00d803509b6007c2d685b3000a0c3c009800f002e0a1405380390602065c86f842d028a109c210806d1c52402401b4049820a115c00d803509b6007c2d6800506160c34007801706c23a4c2788f3f061e004c22d8451001e10b42108427085e148403681cd056a00de097810a806b041400f85b3005a01e4007801703d208040578070805b007c00d8105000a29fc056802d1f8603a401681050036369c0f2800f015a026422b801709ae00dc0cf80df016600d40cb403788ae041400d84d7015a00b47e18da703ce003c04c801f08b6005c2a5854702be01fc7498211016500b6082801b1b4e079c00780ad0132007c187845b061a020c12886b500ca0b1200fc01b020a12e4002830f06160c34029801d005a01e40568da7003e2da41fa8255026e235c44b8769071202942fe8699006e240426788fb015201246428245194d01260448c87197242bc252403788860dda00fc105003600b46d381e703ca02b4002830f0616116c22b80171f86047c08183010ce200dc26b80e3085a03440408ae9003e239c2c28aec806f00b4082801b1b4e079c0f2811f02060c04338800f015a02647e180790972001422b8017003a133c849804f0ac2051483d861b02d500b61878013061a01bc03e802d05de0ba4095402d80de01f40168049002e0c3c185830d07da00dc1b08091020600ea024c01b020a003c22b8017015e012426d9109041a3eda024c203009100b600d8105001e115c00b802d09e2081426d402d80fa01bc1878013061a00b408183ed006e0bbc17480ec806f0c3c18683ed0026003c129830101da406c03b9092805b01f41878013061a0254016806f2126004c03e803701f6094c138826b2016024402b4095802601bc03e803701f60394073825304e209ac7f8819300ad00de17782e901c900d601b8485006901f60378005061e29fc00d830d07ea04dc84888d70fee021c03e88610ed20bb405781e880df001400d810508ae137c26b840d040e19ac0f482f7061e03ec186822f00de0fd409b806710f901be175813880374094051806f01c2006c04a8105097200140078457002e007403c80ad012e056400f80b9205a16dc02785611d76186c8078298809f0c3c185830d01a2034c574823110f2))) (q (q (ReplayFast.packedGroup 5 0x315469d81fd13d5005602b801700960c3c00a80530236017a029c18b00a6000c0ca8069013a090c5004059808e062a02bc2bd008e00fa02ac02d06e22a62029c19501f6011c0c280b102ce005c01989ce80a300b40cc8e01092606ac8f440478036008c02380511372006c0a38b5680a300345c34049800205ea023c00d170e011c00481f103b201ac5cf40478036012407d8183008e2e140088a728093005c01680d71fe9011e0cc80470266089c5314045851e297a020c00d00e900e612180388027099c0244007800e004a01dc00701d500c600380cc805f001c1fe4027800e147200bc007002d00560038014804703d40c5401f830629ba00cc003020100461ff818a80170b54003c01b003200bc01f800b2336001c008801f072a017402c8c58801700fc00c8007001600440228c4e8023006401380310046004400589f0804f008c0058c5c8047004400c803f005e466c011818d139d008e017803f003e028400c919b072a02d200cc019007e00bc12080728033001c0058153003206240088b0e8033001c0088ad6800f006c02b80068017006c00c8027003e01545824007807e00bc120804102fe05f40c8818103ae00bc00f83db007e090402a800700161a3430783352242129c06d834106e6052404380ef0046027c01d89a2808335ec0ca4027803200fc01782410072009a018c03f044e4584017402781ba007a00cc027007e00bc0288018804f001c2f1803f003e009c01780190082312a00cc027000e178c018801915ad00c600f802f07b6023a00cc019076a3c3401780070bc600fc1208053135d006600385e3006200bc00c8063007e09043104027868200bc27a83b50032001c2f1803f04822c34625851f044e199c32f840f0c0e36f44f490ad004d00660178019003d018e56b80031625015e0178065003f007c02b405f82ce061200fc0bf003d015e00d818b00ae006c017824102ea01ea02bc02f0036090401c802f003605d402c8c6e80a3090401c4027800e0d7c786802700750116113802f04820112017c02f0176007a017cb9716d200bc5ab8003173e45345574039844e0112017c18b16c900ae121804480330f6c01c4009807e00ac0b8800908ca0f3402880191e1a00bc19580bd017e0d04088801b07a6003402b86611b1e35ec19a8b871a46450c625405789fe017c10f807080a3119405b802b09fe014405e829e80a30024147805100ae019c0c2921b143226740c380a080af0024147802b09fe11941e6800d0162053407f806c80a300340b1805700a2309202bc00d00c6019c506402b82e20f342328325054a101c79b8169001213fc006805707e6) (ReplayFast.packedGroup 4 0x2a442c58d248013293400b89e8800b006c01280150026062c01b8005001e008400f4005800a004c0078a9c800b003c27f8009003600940068015031600dc02381c30026060c0c78a8f14f6010c01d8a09000a269a006c0250026006c0c18015001a009c01b8a92804f006c00a858b004b004c02a401581f6004e00a800d008629340158043002600940e1801b0006005403c800d061e00cc27f8037149600ec062811b004d00de0e1818b051e041c0b2862d0002176c01ac179006d00ce0218013004a070c00d800303160054019901f0242041a019c10d14c100ae021801b004a000c0c58013002a00242cb90a901f100960218013002a0034514862d01623fd2009c015001a004c517806118a1004e00d8015031600ac0e08013006608a4012402b802a294a009c02b0036000c00680351a3a34dc009811b022100d6063818a8067062c0018a5d018e35d2015c01b00120d4400a86891ab200960c5800303660ec402240158036015c00680150a0e062c0128523005634aa012c033002a141c01a80570316011c0c28167004a343c622824300d100ce00a801703160654023818500de059c01989b0806b00342c0804700b50056005801502c206140b3811b1a19005600b805900ae003400a80410096046c088800d051a00d4695404b9622)) (q (ReplayFast.packedGroup 3 0x340b2400b800600fc00289a7001626d408b89e68027006c01f8005000605ec0098001002a061c01089b4802b001400d80030002008c0c38019138214ac5014013807e001400d817b00230a3c016800100d605942ed800d82da00d2001c01b0006001600280fb001602c40bd4005801a001462d400d988a0044004800d18bd00460268190801b18b407d81351456005c56c8029139d002600d8009189627a401f8187009e2c32004c01b001a062c07d8009002200b408b8012802303cc0088a8a8027003c534400d807e006c00b8a4d1896000c0638d2c801300740068009006200fc0888c4b013645fa006c0fb0036) (q (ReplayFast.packedGroup 2 0x260048007001d0026004800a800f05ec01e8006801f001400d8049001b00fc002801b008600b42ed866902f6003c0288133001a0872007c03d005e291a005c03f00360014005828f006e019c0bd801b000a06fc4d0400b8006082a004c013001200fc002801b001e00b40bd8001028e176c005828f00d6) (ReplayFast.packedGroup 1 0x2f600fc002801b0022001400d80030002001c0064003800a006c0018009037e26d2004c03f000a000c00480c91aee00fc00280390035)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28746 : (runProg 6 (evenMask 217) (s28746,get4 s28746 0) p28746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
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
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h74 h82 h83 h85 h89 h101 h110 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s28746 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4247,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1229 96),Z6881,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2255 48),Z7455,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3397⟩,⟨⟨Z314,Z4452,Z314,Z314⟩,⟨Z1466,(R Z7118 u89 89),Z1466,Z1466⟩,⟨Z2671,(R Z7566 u82 82),Z2671,Z2671⟩,Z3637⟩,⟨⟨Z591,Z4692,Z591,Z591⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z7243 u74 74) u89 89) u118 118),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u113 Z2930 113),Z7738,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3848⟩,⟨⟨Z989,Z6347,Z989,Z989⟩,⟨(R (R (R Z2027 u101 101) u104 104) u111 111),Z7359,(R (R (R Z2027 u101 101) u104 104) u111 111),(R (R (R Z2027 u101 101) u104 104) u111 111)⟩,Z3145,Z4067⟩⟩,⟨⟨⟨Z159,Z4296,Z159,Z159⟩,⟨Z1311,Z6939,Z1311,Z1311⟩,⟨(R u112 (R u110 Z2376 110) 112),Z7488,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,Z3446⟩,⟨⟨Z354,Z4518,Z354,Z354⟩,⟨Z1519,(R (R Z7151 u37 37) u101 101),Z1519,Z1519⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),(R Z7598 u83 83),(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩,Z3697⟩,⟨⟨(R Z644 u9 9),Z4924,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1752,(R (R (R Z7271 u37 37) u74 74) u101 101),Z1752,Z1752⟩,⟨Z2993,(R (R Z7769 u37 37) u101 101),Z2993,Z2993⟩,Z3870⟩,⟨⟨(R u21 Z1045 21),(R Z6726 u118 118),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z2113,Z7377,Z2113,Z2113⟩,(R (R Z3206 u118 118) u128 128),Z4104⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4346,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1374,(R Z6988 u89 89),Z1374,Z1374⟩,⟨(R u48 Z2408 48),(R (R Z7521 u82 82) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3496⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4583,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1559 96),(R (R Z7191 u74 74) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2808 u51 51),(R Z7630 u83 83),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3759⟩,⟨⟨(R u110 Z706 110),Z5432,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1818,Z7298,Z1818,Z1818⟩,⟨Z3035,(R (R Z7797 u37 37) u101 101),Z3035,Z3035⟩,Z3931⟩,⟨⟨(R u21 Z1101 21),Z6778,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2151,Z7397,Z2151,Z2151⟩,(R u48 (R u32 Z3283 32) 48),Z4142⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4400,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1425 32),Z7035,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u113 Z2550 113),(R (R (R Z7542 u37 37) u82 82) u101 101),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3555⟩,⟨⟨Z545,Z4643,Z545,Z545⟩,⟨(R u96 Z1601 96),(R (R Z7211 u74 74) u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2840,(R (R (R Z7710 u37 37) u89 89) u101 101),Z2840,Z2840⟩,Z3799⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5589,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7318 u82 82),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7813 u37 37) u101 101),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4022⟩,⟨⟨Z1167,(R (R Z6840 u37 37) u101 101),Z1167,Z1167⟩,⟨Z2209,(R Z7434 u89 89),Z2209,Z2209⟩,Z3337,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4262,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1238 96),Z6900,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2307,(R (R Z7464 u37 37) u101 101),Z2307,Z2307⟩,Z3420⟩,⟨⟨(R Z322 u3 3),Z4459,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u21 Z1480 21),(R Z7126 u89 89),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2675 u115 115),(R (R Z7581 u83 83) u89 89),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3644⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4706,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7252 u74 74) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2958,(R (R (R Z7743 u37 37) u101 101) u118 118),Z2958,Z2958⟩,Z3854⟩,⟨⟨Z993,(R Z6529 u89 89),Z993,Z993⟩,⟨(R u48 Z2039 48),Z7363,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3154,Z4078⟩⟩,⟨⟨⟨Z178,Z4307,Z178,Z178⟩,⟨Z1316,(R Z6950 u82 82),Z1316,Z1316⟩,⟨(R u112 (R u110 Z2386 110) 112),(R (R Z7494 u82 82) u83 83),(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,Z3454⟩,⟨⟨Z378,Z4530,Z378,Z378⟩,⟨(R u32 Z1531 32),(R (R Z7174 u74 74) u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2744,(R (R (R Z7605 u37 37) u83 83) u101 101),Z2744,Z2744⟩,Z3706⟩,⟨⟨Z660,Z4966,Z660,Z660⟩,⟨Z1761,(R Z7275 u74 74),Z1761,Z1761⟩,⟨Z2999,(R (R Z7773 u37 37) u101 101),Z2999,Z2999⟩,Z3876⟩,⟨⟨(R u21 Z1052 21),(R (R Z6750 u74 74) u82 82),(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z2125,Z7382,Z2125,Z2125⟩,Z3235,Z4115⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4358,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1380,(R Z6996 u118 118),Z1380,Z1380⟩,⟨(R u49 Z2500 49),(R Z7528 u82 82),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3503⟩,⟨⟨Z478,Z4606,Z478,Z478⟩,⟨(R u32 Z1573 32),(R Z7195 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2815,(R Z7696 u89 89),Z2815,Z2815⟩,Z3763⟩,⟨⟨Z724,Z5436,Z724,Z724⟩,⟨Z1822,Z7303,Z1822,Z1822⟩,⟨(R Z3049 u115 115),(R (R Z7801 u37 37) u101 101),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3978⟩,⟨⟨Z1114,Z6787,Z1114,Z1114⟩,⟨(R u110 Z2167 110),(R Z7404 u82 82),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3319,Z4155⟩⟩,⟨⟨⟨Z287,Z4422,Z287,Z287⟩,⟨(R u32 Z1432 32),(R Z7044 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2645,(R (R Z7547 u82 82) u118 118),Z2645,Z2645⟩,Z3561⟩,⟨⟨(R Z562 u67 67),Z4659,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1605 96),(R (R Z7217 u74 74) u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2862,(R Z7714 u89 89),Z2862,Z2862⟩,Z3820⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5595,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1936,(R (R (R Z7324 u37 37) u83 83) u101 101),Z1936,Z1936⟩,⟨Z3107,(R (R Z7817 u37 37) u101 101),Z3107,Z3107⟩,Z4028⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6848 u37 37) u101 101),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2231,(R Z7438 u89 89),Z2231,Z2231⟩,Z3353,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4278,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1245 96),(R (R Z6912 u74 74) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2317 u37 37) u46 46),Z7468,(R (R Z2317 u37 37) u46 46),(R (R Z2317 u37 37) u46 46)⟩,Z3430⟩,⟨⟨Z335,Z4470,Z335,Z335⟩,⟨Z1485,(R (R Z7137 u37 37) u101 101),Z1485,Z1485⟩,⟨Z2681,(R (R Z7586 u83 83) u89 89),Z2681,Z2681⟩,Z3654⟩,⟨⟨Z621,Z4722,Z621,Z621⟩,⟨Z1712,(R Z7262 u74 74),Z1712,Z1712⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7747 u37 37) u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3859⟩,⟨⟨Z1005,(R (R Z6601 u37 37) u101 101),Z1005,Z1005⟩,⟨(R u48 Z2047 48),Z7369,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3158,Z4086⟩⟩,⟨⟨⟨Z186,Z4320,Z186,Z186⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z6956 u82 82),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 (R u110 Z2390 110) 112),(R (R Z7498 u82 82) u83 83),(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,Z3460⟩,⟨⟨(R Z400 u80 80),Z4539,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u32 Z1535 32),(R Z7181 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2754,(R (R (R Z7609 u37 37) u83 83) u101 101),Z2754,Z2754⟩,Z3716⟩,⟨⟨Z670,Z5089,Z670,Z670⟩,⟨Z1770,(R Z7280 u74 74),Z1770,Z1770⟩,⟨(R (R Z3020 u51 51) u57 57),Z7780,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3880⟩,⟨⟨(R u21 Z1062 21),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z2134,Z7387,Z2134,Z2134⟩,Z3252,Z4126⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4366,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z7010 u37 37) u101 101),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u113 Z2509 113),(R (R Z7534 u82 82) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3519⟩,⟨⟨Z519,Z4615,Z519,Z519⟩,⟨(R u32 Z1577 32),(R (R (R Z7202 u74 74) u82 82) u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2823,(R Z7702 u89 89),Z2823,Z2823⟩,Z3769⟩,⟨⟨Z748,Z5440,Z748,Z748⟩,⟨Z1840,(R (R Z7309 u82 82) u89 89),Z1840,Z1840⟩,⟨Z3066,(R (R Z7805 u37 37) u101 101),Z3066,Z3066⟩,Z3990⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z6802 u82 82),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z7413 u83 83),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3323,Z4170⟩⟩,⟨⟨⟨Z296,Z4435,Z296,Z296⟩,⟨(R u96 Z1446 96),Z7053,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7553 u82 82),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3615⟩,⟨⟨Z567,Z4666,Z567,Z567⟩,⟨(R u32 Z1631 32),(R (R (R Z7222 u74 74) u83 83) u118 118),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2873,(R Z7719 u89 89),Z2873,Z2873⟩,Z3825⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z5999 u37 37) u101 101),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1973 u101 101) u104 104) u118 118),(R Z7344 u89 89),(R (R (R Z1973 u101 101) u104 104) u118 118),(R (R (R Z1973 u101 101) u104 104) u118 118)⟩,⟨Z3119,(R Z7834 u118 118),Z3119,Z3119⟩,Z4043⟩,⟨⟨(R u32 Z1206 32),(R (R Z6857 u37 37) u101 101),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7443 u89 89),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3375,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4287,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6924 u37 37) u101 101),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u110 Z2331 110),(R Z7480 u118 118),(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3437⟩,⟨⟨(R Z348 u67 67),Z4494,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R (R Z7147 u37 37) u101 101) u118 118),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u49 Z2692 49),(R (R Z7592 u83 83) u118 118),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3680⟩,⟨⟨Z634,Z4731,Z634,Z634⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2985,(R Z7760 u118 118),Z2985,Z2985⟩,Z3864⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z6716,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z7373 u37 37) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R Z3184 u46 46),Z4095⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4335,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1363,(R (R Z6966 u83 83) u118 118),Z1363,Z1363⟩,⟨(R u48 Z2404 48),(R (R (R Z7517 u82 82) u89 89) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3489⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4550,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1549 96),(R Z7185 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2787,(R Z7616 u83 83),Z2787,Z2787⟩,Z3737⟩,⟨⟨(R Z694 u46 46),Z5345,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1796,(R (R Z7286 u74 74) u118 118),Z1796,Z1796⟩,⟨Z3026,Z7791,Z3026,Z3026⟩,Z3886⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R (R Z6771 u37 37) u101 101),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z2139,Z7393,Z2139,Z2139⟩,(R (R Z3261 u111 111) u128 128),Z4135⟩⟩,⟨⟨⟨Z262,Z4386,Z262,Z262⟩,⟨Z1413,(R (R Z7015 u37 37) u101 101),Z1413,Z1413⟩,⟨(R u113 Z2517 113),(R Z7538 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3525⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4631,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2835 u115 115),(R (R (R Z7706 u37 37) u89 89) u101 101),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3793⟩,⟨⟨Z767,Z5491,Z767,Z767⟩,⟨Z1847,(R Z7313 u82 82),Z1847,Z1847⟩,⟨Z3078,(R (R (R Z7809 u37 37) u101 101) u118 118),Z3078,Z3078⟩,Z3999⟩,⟨⟨(R u21 Z1159 21),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2203,(R (R Z7418 u83 83) u118 118),Z2203,Z2203⟩,Z3327,Z4178⟩⟩,⟨⟨⟨Z300,Z4444,Z300,Z300⟩,⟨(R u96 Z1456 96),(R (R Z7074 u37 37) u101 101),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2665,(R (R Z7560 u82 82) u118 118),Z2665,Z2665⟩,Z3619⟩,⟨⟨Z574,Z4676,Z574,Z574⟩,⟨(R u96 Z1645 96),(R (R Z7239 u74 74) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R Z2892 u104 104) u118 118) u128 128),(R (R Z7724 u89 89) u118 118),(R (R (R Z2892 u104 104) u118 118) u128 128),(R (R (R Z2892 u104 104) u118 118) u128 128)⟩,Z3831⟩,⟨⟨Z941,(R Z6195 u74 74),Z941,Z941⟩,⟨Z2002,(R (R Z7348 u89 89) u118 118),Z2002,Z2002⟩,(R Z3130 u57 57),Z4055⟩,⟨⟨(R u32 Z1216 32),(R (R Z6861 u37 37) u101 101),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2247 48),Z7451,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3385,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4254,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1232 96),Z6882,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2259 48),(R (R Z7461 u37 37) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3412⟩,⟨⟨Z315,Z4454,Z315,Z315⟩,⟨(R u21 Z1471 21),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2672,(R (R Z7578 u83 83) u89 89),Z2672,Z2672⟩,Z3639⟩,⟨⟨Z599,Z4700,Z599,Z599⟩,⟨Z1659,(R (R Z7247 u74 74) u89 89),Z1659,Z1659⟩,⟨(R u113 Z2933 113),Z7740,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3849⟩,⟨⟨Z990,(R (R (R Z6369 u37 37) u82 82) u101 101),Z990,Z990⟩,⟨(R (R Z2029 u101 101) u111 111),Z7360,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,Z3147,Z4070⟩⟩,⟨⟨⟨Z161,Z4299,Z161,Z161⟩,⟨Z1313,(R Z6941 u118 118),Z1313,Z1313⟩,⟨(R u112 (R u110 Z2377 110) 112),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,Z3447⟩,⟨⟨Z374,Z4522,Z374,Z374⟩,⟨(R u32 Z1520 32),(R Z7163 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2737,(R (R Z7600 u83 83) u118 118),Z2737,Z2737⟩,Z3699⟩,⟨⟨Z645,Z4939,Z645,Z645⟩,⟨Z1756,(R Z7272 u74 74),Z1756,Z1756⟩,⟨Z2994,(R (R Z7770 u37 37) u101 101),Z2994,Z2994⟩,Z3873⟩,⟨⟨(R u21 Z1046 21),Z6738,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2116,(R Z7378 u118 118),Z2116,Z2116⟩,Z3211,Z4107⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4350,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1375,(R Z6989 u89 89),Z1375,Z1375⟩,⟨(R u48 Z2409 48),(R Z7522 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3498⟩,⟨⟨Z471,Z4587,Z471,Z471⟩,⟨(R u96 Z1560 96),(R Z7192 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2810 u51 51),(R (R (R Z7689 u37 37) u89 89) u101 101),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3760⟩,⟨⟨(R u110 Z707 110),Z5433,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1819,(R (R Z7299 u37 37) u101 101),Z1819,Z1819⟩,⟨Z3044,(R (R (R Z7798 u37 37) u101 101) u118 118),Z3044,Z3044⟩,Z3971⟩,⟨⟨(R u21 Z1102 21),(R Z6782 u89 89),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2156,(R (R Z7400 u82 82) u89 89),Z2156,Z2156⟩,(R u48 (R u32 Z3284 32) 48),Z4146⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4404,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1426 32),(R Z7037 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u113 Z2551 113),(R (R (R Z7543 u37 37) u82 82) u101 101),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3557⟩,⟨⟨Z557,Z4652,Z557,Z557⟩,⟨(R u96 Z1602 96),(R (R Z7212 u74 74) u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2841,(R (R (R Z7711 u37 37) u89 89) u101 101),Z2841,Z2841⟩,Z3800⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5590,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7319 u82 82),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7814 u37 37) u101 101),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,Z4023⟩,⟨⟨Z1173,(R Z6843 u118 118),Z1173,Z1173⟩,⟨Z2212,(R Z7435 u89 89),Z2212,Z2212⟩,Z3339,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4263,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1241 96),(R (R Z6903 u74 74) u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2308,(R (R Z7465 u37 37) u101 101),Z2308,Z2308⟩,Z3424⟩,⟨⟨(R Z323 u3 3),Z4462,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u21 Z1481 21),Z7128,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R Z2676 u115 115),(R (R Z7582 u83 83) u89 89),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3647⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4711,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7254 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2959,(R (R Z7744 u37 37) u101 101),Z2959,Z2959⟩,Z3855⟩,⟨⟨Z996,(R (R Z6537 u37 37) u101 101),Z996,Z996⟩,⟨(R u48 Z2041 48),Z7364,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3155,Z4079⟩⟩,⟨⟨⟨Z182,Z4314,Z182,Z182⟩,⟨Z1317,(R (R (R Z6951 u37 37) u82 82) u101 101),Z1317,Z1317⟩,⟨(R u112 (R u110 Z2387 110) 112),(R (R Z7495 u82 82) u83 83),(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,Z3455⟩,⟨⟨Z379,Z4534,Z379,Z379⟩,⟨(R u32 Z1532 32),(R Z7178 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2748,(R (R (R Z7606 u37 37) u83 83) u101 101),Z2748,Z2748⟩,Z3708⟩,⟨⟨Z665,Z4979,Z665,Z665⟩,⟨Z1762,(R Z7276 u74 74),Z1762,Z1762⟩,⟨Z3006,(R (R Z7774 u37 37) u101 101),Z3006,Z3006⟩,Z3877⟩,⟨⟨(R u21 Z1056 21),(R (R Z6751 u74 74) u83 83),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2130,Z7384,Z2130,Z2130⟩,Z3236,Z4119⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4359,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1385,Z7000,Z1385,Z1385⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R Z7531 u37 37) u82 82) u101 101),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3505⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4610,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1574 32),(R Z7196 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2816,(R (R (R Z7697 u37 37) u89 89) u101 101),Z2816,Z2816⟩,Z3764⟩,⟨⟨Z735,Z5437,Z735,Z735⟩,⟨Z1824,Z7304,Z1824,Z1824⟩,⟨(R Z3051 u115 115),(R (R Z7802 u37 37) u101 101),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3979⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z6792,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u110 Z2168 110),(R (R Z7406 u82 82) u118 118),(R u110 Z2168 110),(R u110 Z2168 110)⟩,Z3320,Z4159⟩⟩,⟨⟨⟨Z289,Z4426,Z289,Z289⟩,⟨(R u96 Z1440 96),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2646,(R Z7548 u82 82),Z2646,Z2646⟩,Z3572⟩,⟨⟨(R Z563 u67 67),Z4660,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1606 96),(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2864,(R Z7715 u89 89),Z2864,Z2864⟩,Z3821⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5610,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1943,(R Z7325 u83 83),Z1943,Z1943⟩,⟨Z3108,(R Z7824 u118 118),Z3108,Z3108⟩,Z4031⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z6853,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2235,(R (R Z7439 u89 89) u118 118),Z2235,Z2235⟩,Z3357,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4279,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1247 96),(R Z6914 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2319 u37 37) u46 46),(R Z7469 u118 118),(R (R Z2319 u37 37) u46 46),(R (R Z2319 u37 37) u46 46)⟩,Z3432⟩,⟨⟨Z336,Z4471,Z336,Z336⟩,⟨(R u21 Z1486 21),Z7144,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u49 Z2682 49),(R (R (R Z7589 u37 37) u83 83) u101 101),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3656⟩,⟨⟨Z622,Z4723,Z622,Z622⟩,⟨Z1723,(R Z7264 u74 74),Z1723,Z1723⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7749 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3860⟩,⟨⟨Z1035,(R (R Z6603 u37 37) u101 101),Z1035,Z1035⟩,⟨(R u48 Z2050 48),(R (R Z7370 u37 37) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3163,Z4087⟩⟩,⟨⟨⟨Z187,Z4326,Z187,Z187⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z6958 u82 82),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u110 Z2399 110),(R (R Z7512 u82 82) u89 89),(R u110 Z2399 110),(R u110 Z2399 110)⟩,Z3465⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4543,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 Z1546 96),(R Z7182 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2756 u50 50),(R (R (R Z7610 u37 37) u83 83) u101 101),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3719⟩,⟨⟨Z671,Z5209,Z671,Z671⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z7282 u74 74),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7784,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3881⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z6758 u74 74),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2135,(R Z7389 u118 118),Z2135,Z2135⟩,Z3255,Z4130⟩⟩,⟨⟨⟨Z247,Z4370,Z247,Z247⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R (R Z7011 u37 37) u101 101) u118 118),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u113 Z2510 113),(R Z7535 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3521⟩,⟨⟨Z522,Z4618,Z522,Z522⟩,⟨(R u32 Z1578 32),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2827,(R Z7703 u89 89),Z2827,Z2827⟩,Z3771⟩,⟨⟨Z749,Z5441,Z749,Z749⟩,⟨Z1842,(R Z7310 u82 82),Z1842,Z1842⟩,⟨Z3067,(R (R Z7806 u37 37) u101 101),Z3067,Z3067⟩,Z3991⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z6805 u82 82),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2189,(R Z7414 u83 83),Z2189,Z2189⟩,Z3324,Z4171⟩⟩,⟨⟨⟨Z297,Z4439,Z297,Z297⟩,⟨(R u96 Z1450 96),Z7058,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7556 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3616⟩,⟨⟨Z568,Z4667,Z568,Z568⟩,⟨(R u32 Z1642 32),(R (R Z7224 u74 74) u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R Z2887 u104 104) u118 118) u128 128),(R Z7720 u89 89),(R (R (R Z2887 u104 104) u118 118) u128 128),(R (R (R Z2887 u104 104) u118 118) u128 128)⟩,Z3827⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6137 u37 37) u101 101),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1977,(R (R (R Z7345 u37 37) u89 89) u101 101),Z1977,Z1977⟩,⟨Z3121,Z7842,Z3121,Z3121⟩,Z4047⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z6858 u37 37) u101 101) u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7444,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3378,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4288,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6932 u82 82),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2340,(R Z7481 u118 118),Z2340,Z2340⟩,Z3439⟩,⟨⟨(R Z349 u67 67),Z4496,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7148 u37 37) u101 101),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z7594 u83 83),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3682⟩,⟨⟨Z638,Z4738,Z638,Z638⟩,⟨Z1749,(R (R (R Z7268 u37 37) u74 74) u101 101),Z1749,Z1749⟩,⟨Z2986,(R Z7761 u118 118),Z2986,Z2986⟩,Z3866⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z6720 u89 89),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7374 u37 37) u101 101),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R u110 Z3190 110),Z4096⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4338,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1371,(R Z6982 u89 89),Z1371,Z1371⟩,⟨(R u48 Z2405 48),(R (R Z7518 u82 82) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3491⟩,⟨⟨(R u65 Z443 65),Z4563,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1556 96),(R Z7186 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2790,(R Z7620 u83 83),Z2790,Z2790⟩,Z3741⟩,⟨⟨(R Z695 u46 46),Z5350,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7291 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z3028,Z7794,Z3028,Z3028⟩,Z3915⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z6773,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2144,Z7394,Z2144,Z2144⟩,(R (R Z3262 u111 111) u128 128),Z4136⟩⟩,⟨⟨⟨Z263,Z4392,Z263,Z263⟩,⟨(R u32 Z1419 32),(R Z7017 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u113 Z2518 113),(R (R (R Z7539 u37 37) u82 82) u101 101),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3536⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4632,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z7208 u74 74) u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2836 u115 115),(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3794⟩,⟨⟨(R Z771 u80 80),Z5492,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1848,(R (R Z7315 u82 82) u118 118),Z1848,Z1848⟩,⟨Z3080,(R (R (R Z7810 u37 37) u101 101) u118 118),Z3080,Z3080⟩,Z4006⟩,⟨⟨(R u21 Z1160 21),(R Z6832 u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2204,(R Z7420 u83 83),Z2204,Z2204⟩,Z3328,Z4182⟩⟩,⟨⟨⟨Z308,Z4446,Z308,Z308⟩,⟨(R u96 Z1457 96),Z7081,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2666,(R Z7561 u82 82),Z2666,Z2666⟩,Z3620⟩,⟨⟨Z587,Z4680,Z587,Z587⟩,⟨(R u96 Z1648 96),(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2921 113),(R (R Z7726 u89 89) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3842⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6307 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2022,(R Z7350 u89 89),Z2022,Z2022⟩,Z3132,Z4058⟩,⟨⟨(R u32 Z1218 32),(R (R Z6862 u37 37) u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2249 48),Z7452,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3388,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4255,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1235 96),Z6883,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2261 48),(R (R Z7462 u37 37) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3417⟩,⟨⟨Z316,Z4455,Z316,Z316⟩,⟨(R u21 Z1474 21),(R Z7122 u89 89),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2673,(R (R Z7579 u83 83) u89 89),Z2673,Z2673⟩,Z3641⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4702,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7249 u37 37) u74 74) u101 101),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2936 113),(R (R Z7741 u37 37) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3850⟩,⟨⟨Z991,(R (R (R Z6501 u37 37) u89 89) u101 101),Z991,Z991⟩,⟨(R u48 Z2032 48),Z7361,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3152,Z4071⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4303,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1314,Z6945,Z1314,Z1314⟩,⟨(R u112 (R u110 Z2378 110) 112),(R (R Z7492 u82 82) u83 83),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,Z3451⟩,⟨⟨Z375,Z4526,Z375,Z375⟩,⟨(R u32 Z1521 32),(R Z7166 u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2742,(R Z7602 u83 83),Z2742,Z2742⟩,Z3703⟩,⟨⟨Z646,Z4953,Z646,Z646⟩,⟨Z1759,(R (R Z7273 u74 74) u118 118),Z1759,Z1759⟩,⟨Z2996,(R (R (R Z7771 u37 37) u101 101) u118 118),Z2996,Z2996⟩,Z3874⟩,⟨⟨(R u21 Z1050 21),(R (R Z6740 u37 37) u101 101),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z2121,Z7380,Z2121,Z2121⟩,Z3222,Z4111⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4352,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1376,(R Z6991 u89 89),Z1376,Z1376⟩,⟨(R u48 Z2411 48),(R (R (R Z7523 u37 37) u82 82) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3500⟩,⟨⟨Z472,Z4594,Z472,Z472⟩,⟨(R u96 Z1561 96),(R Z7193 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2812 u51 51),(R (R Z7692 u89 89) u118 118),(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3761⟩,⟨⟨(R u110 Z717 110),Z5434,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1820,Z7301,Z1820,Z1820⟩,⟨(R Z3046 u115 115),(R (R Z7799 u37 37) u101 101),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3974⟩,⟨⟨(R u21 Z1105 21),Z6783,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2157 u46 46),(R Z7402 u82 82),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3317,Z4150⟩⟩,⟨⟨⟨Z275,Z4408,Z275,Z275⟩,⟨(R u32 Z1430 32),(R (R Z7040 u74 74) u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2556 113),(R (R (R Z7544 u37 37) u82 82) u101 101),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3559⟩,⟨⟨(R Z559 u67 67),Z4654,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1603 96),(R (R Z7214 u74 74) u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2852,(R Z7712 u89 89),Z2852,Z2852⟩,Z3810⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5591,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7321 u83 83) u89 89),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7815 u37 37) u101 101),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,Z4024⟩,⟨⟨Z1184,Z6845,Z1184,Z1184⟩,⟨Z2229,(R (R (R Z7436 u37 37) u89 89) u101 101),Z2229,Z2229⟩,Z3351,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4270,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1242 96),(R Z6908 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2314,(R (R Z7466 u37 37) u101 101),Z2314,Z2314⟩,Z3427⟩,⟨⟨(R Z326 u3 3),Z4463,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u21 Z1483 21),(R (R Z7129 u37 37) u101 101),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R Z2677 u115 115),(R (R (R Z7583 u83 83) u89 89) u118 118),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3649⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4714,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7257 u37 37) u74 74) u101 101),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2962,(R (R Z7745 u37 37) u101 101),Z2962,Z2962⟩,Z3856⟩,⟨⟨Z999,(R (R Z6569 u37 37) u101 101),Z999,Z999⟩,⟨(R u48 Z2044 48),(R Z7365 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3156,Z4080⟩⟩,⟨⟨⟨Z184,Z4318,Z184,Z184⟩,⟨Z1327,(R Z6952 u82 82),Z1327,Z1327⟩,⟨(R u112 (R u110 Z2388 110) 112),(R (R (R Z7496 u82 82) u83 83) u118 118),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,Z3456⟩,⟨⟨Z380,Z4536,Z380,Z380⟩,⟨(R u32 Z1533 32),(R Z7179 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2749,(R (R (R (R Z7607 u37 37) u83 83) u101 101) u118 118),Z2749,Z2749⟩,Z3710⟩,⟨⟨Z666,Z4980,Z666,Z666⟩,⟨Z1763,(R Z7277 u74 74),Z1763,Z1763⟩,⟨Z3009,(R (R Z7775 u37 37) u101 101),Z3009,Z3009⟩,Z3878⟩,⟨⟨(R u21 Z1057 21),(R Z6754 u74 74),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2131,Z7385,Z2131,Z2131⟩,Z3248,Z4122⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4362,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1396,(R (R Z7001 u37 37) u101 101),Z1396,Z1396⟩,⟨(R u113 Z2507 113),(R Z7532 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4611,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1575 32),(R (R Z7197 u74 74) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2821,(R Z7698 u89 89),Z2821,Z2821⟩,Z3765⟩,⟨⟨Z736,Z5438,Z736,Z736⟩,⟨Z1828,Z7305,Z1828,Z1828⟩,⟨Z3052,(R (R (R Z7803 u37 37) u101 101) u118 118),Z3052,Z3052⟩,Z3986⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z6796 u82 82),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2170,(R Z7407 u82 82),Z2170,Z2170⟩,Z3321,Z4162⟩⟩,⟨⟨⟨Z294,Z4430,Z294,Z294⟩,⟨(R u96 Z1444 96),(R Z7050 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2647,(R Z7549 u82 82),Z2647,Z2647⟩,Z3613⟩,⟨⟨(R Z564 u67 67),Z4663,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1607 96),(R (R Z7220 u74 74) u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2865,(R Z7716 u89 89),Z2865,Z2865⟩,Z3823⟩,⟨⟨Z894,Z5869,Z894,Z894⟩,⟨(R (R Z1945 u37 37) u46 46),(R Z7328 u83 83),(R (R Z1945 u37 37) u46 46),(R (R Z1945 u37 37) u46 46)⟩,⟨Z3109,(R Z7825 u118 118),Z3109,Z3109⟩,Z4035⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z6855,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7441 u89 89),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3359,Z4211⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4283,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1255,(R Z6916 u74 74),Z1255,Z1255⟩,⟨(R u110 Z2327 110),Z7473,(R u110 Z2327 110),(R u110 Z2327 110)⟩,Z3433⟩,⟨⟨Z346,Z4488,Z346,Z346⟩,⟨Z1502,(R (R Z7145 u37 37) u101 101),Z1502,Z1502⟩,⟨(R u49 Z2686 49),(R Z7590 u83 83),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3658⟩,⟨⟨Z627,Z4727,Z627,Z627⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R (R Z7265 u37 37) u74 74) u101 101),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7751,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3861⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z6605 u37 37) u101 101),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2083,(R (R Z7371 u37 37) u101 101),Z2083,Z2083⟩,(R Z3181 u46 46),Z4091⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4330,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1359 u74 74) u82 82),(R (R Z6960 u83 83) u89 89),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2402 48),(R (R Z7513 u82 82) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3467⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4546,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1547 96),(R (R Z7183 u74 74) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2757 u50 50),(R (R (R Z7611 u37 37) u83 83) u101 101),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3733⟩,⟨⟨Z676,Z5314,Z676,Z676⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7283 u74 74) u118 118),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7786,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3882⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R Z6763 u74 74),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2136,(R Z7390 u118 118),Z2136,Z2136⟩,(R (R Z3258 u111 111) u128 128),Z4131⟩⟩,⟨⟨⟨Z255,Z4371,Z255,Z255⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z7013 u37 37) u101 101),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u113 Z2515 113),(R Z7536 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3522⟩,⟨⟨Z531,Z4623,Z531,Z531⟩,⟨(R u32 Z1579 32),(R (R Z7205 u74 74) u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2833,(R Z7704 u89 89),Z2833,Z2833⟩,Z3773⟩,⟨⟨Z761,Z5442,Z761,Z761⟩,⟨Z1843,(R Z7311 u82 82),Z1843,Z1843⟩,⟨Z3075,(R (R Z7807 u37 37) u101 101),Z3075,Z3075⟩,Z3996⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R (R Z6810 u37 37) u83 83) u101 101),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2198,(R (R (R Z7415 u37 37) u83 83) u101 101),Z2198,Z2198⟩,Z3325,Z4174⟩⟩,⟨⟨⟨Z298,Z4442,Z298,Z298⟩,⟨(R u96 Z1451 96),(R (R Z7060 u37 37) u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7557 u82 82) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3617⟩,⟨⟨Z569,Z4672,Z569,Z569⟩,⟨(R u96 Z1643 96),(R (R Z7225 u74 74) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2888 u118 118) u128 128),(R Z7721 u89 89),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩,Z3829⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6139 u37 37) u101 101),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1996,(R Z7346 u89 89),Z1996,Z1996⟩,⟨(R Z3126 u57 57),(R Z7847 u118 118),(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4050⟩,⟨⟨(R u32 Z1210 32),(R (R Z6859 u37 37) u101 101),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2241 u111 111),(R (R Z7445 u37 37) u101 101),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3380,Z4227⟩⟩⟩,⟨⟨⟨⟨Z141,Z4294,Z141,Z141⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6935 u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2347 u101 101) u111 111),(R Z7482 u118 118),(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,Z3443⟩,⟨⟨(R Z351 u67 67),Z4503,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7149 u37 37) u101 101),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z7595 u83 83),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3684⟩,⟨⟨(R Z639 u9 9),Z4800,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1750,(R (R (R Z7269 u37 37) u74 74) u101 101),Z1750,Z1750⟩,⟨Z2988,(R Z7762 u118 118),Z2988,Z2988⟩,Z3868⟩,⟨⟨(R Z1041 u82 82),(R (R Z6723 u37 37) u101 101),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7375 u37 37) u101 101),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R u110 Z3194 110),Z4102⟩⟩,⟨⟨⟨Z194,Z4342,Z194,Z194⟩,⟨Z1372,(R (R (R Z6984 u37 37) u89 89) u101 101),Z1372,Z1372⟩,⟨(R u48 Z2406 48),(R (R Z7519 u82 82) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3493⟩,⟨⟨(R u65 Z447 65),Z4575,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1557 96),(R Z7187 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2795,(R (R Z7624 u83 83) u118 118),Z2795,Z2795⟩,Z3756⟩,⟨⟨(R Z697 u46 46),Z5418,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7292 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z3031,Z7795,Z3031,Z3031⟩,Z3923⟩,⟨⟨Z1095,Z6775,Z1095,Z1095⟩,⟨Z2145,Z7395,Z2145,Z2145⟩,(R u48 (R u32 Z3274 32) 48),Z4138⟩⟩,⟨⟨⟨Z267,Z4395,Z267,Z267⟩,⟨(R u32 Z1420 32),(R Z7028 u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u113 Z2519 113),(R (R (R Z7540 u37 37) u82 82) u101 101),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3543⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4635,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),(R (R Z7209 u74 74) u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2838 u115 115),(R (R (R Z7708 u37 37) u89 89) u101 101),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3795⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5506,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1854,(R Z7316 u82 82),Z1854,Z1854⟩,⟨Z3087,(R (R (R Z7811 u37 37) u101 101) u118 118),Z3087,Z3087⟩,Z4014⟩,⟨⟨(R u21 Z1161 21),(R Z6833 u89 89),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2205,(R Z7421 u83 83),Z2205,Z2205⟩,Z3333,Z4183⟩⟩,⟨⟨⟨Z309,Z4448,Z309,Z309⟩,⟨(R u96 Z1458 96),(R (R (R Z7087 u37 37) u82 82) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2668,(R Z7563 u82 82),Z2668,Z2668⟩,Z3632⟩,⟨⟨Z588,Z4683,Z588,Z588⟩,⟨(R u96 Z1649 96),(R (R Z7241 u74 74) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2924 113),(R (R Z7733 u37 37) u101 101),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3845⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6317 u37 37) u101 101),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z2024 u101 101) u104 104) u111 111),(R (R Z7354 u37 37) u101 101),(R (R (R Z2024 u101 101) u104 104) u111 111),(R (R (R Z2024 u101 101) u104 104) u111 111)⟩,Z3133,Z4059⟩,⟨⟨(R u32 Z1219 32),Z6871,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2253 48),(R (R Z7453 u37 37) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3392,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4259,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1236 96),(R (R Z6893 u37 37) u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2295,(R (R (R Z7463 u37 37) u101 101) u118 118),Z2295,Z2295⟩,Z3418⟩,⟨⟨Z320,Z4458,Z320,Z320⟩,⟨(R u21 Z1477 21),(R Z7125 u89 89),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2674,(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),Z2674,Z2674⟩,Z3642⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4703,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7251 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2946,(R (R Z7742 u37 37) u101 101),Z2946,Z2946⟩,Z3852⟩,⟨⟨Z992,(R (R (R Z6503 u37 37) u89 89) u101 101),Z992,Z992⟩,⟨(R u48 Z2035 48),(R (R Z7362 u37 37) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3153,Z4072⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4306,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1315,(R (R Z6948 u82 82) u89 89),Z1315,Z1315⟩,⟨(R u112 (R u110 Z2385 110) 112),(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,Z3452⟩,⟨⟨Z377,Z4527,Z377,Z377⟩,⟨(R u32 Z1522 32),(R Z7173 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2743,(R Z7603 u83 83),Z2743,Z2743⟩,Z3704⟩,⟨⟨Z647,Z4959,Z647,Z647⟩,⟨Z1760,(R Z7274 u74 74),Z1760,Z1760⟩,⟨Z2997,(R (R Z7772 u37 37) u101 101),Z2997,Z2997⟩,Z3875⟩,⟨⟨(R u21 Z1051 21),Z6747,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2122,Z7381,Z2122,Z2122⟩,Z3234,Z4114⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4354,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1378,(R (R Z6993 u37 37) u101 101),Z1378,Z1378⟩,⟨(R u48 (R Z2471 u46 46) 48),(R Z7524 u82 82),(R u48 (R Z2471 u46 46) 48),(R u48 (R Z2471 u46 46) 48)⟩,Z3501⟩,⟨⟨Z475,Z4602,Z475,Z475⟩,⟨Z1572,(R (R (R Z7194 u37 37) u74 74) u101 101),Z1572,Z1572⟩,⟨(R Z2813 u51 51),(R Z7694 u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3762⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5435,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1821,(R Z7302 u118 118),Z1821,Z1821⟩,⟨(R Z3047 u115 115),(R (R Z7800 u37 37) u101 101),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3975⟩,⟨⟨Z1113,(R (R Z6785 u37 37) u101 101),Z1113,Z1113⟩,⟨(R Z2158 u46 46),(R (R (R Z7403 u37 37) u82 82) u101 101),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3318,Z4154⟩⟩,⟨⟨⟨Z284,Z4416,Z284,Z284⟩,⟨(R u32 Z1431 32),(R (R Z7042 u74 74) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2628,(R (R (R Z7545 u37 37) u82 82) u101 101),Z2628,Z2628⟩,Z3560⟩,⟨⟨(R Z560 u67 67),Z4656,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1604 96),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2861,(R (R Z7713 u89 89) u118 118),Z2861,Z2861⟩,Z3813⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5593,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1924,(R Z7323 u83 83),Z1924,Z1924⟩,⟨Z3105,(R (R Z7816 u37 37) u101 101),Z3105,Z3105⟩,Z4027⟩,⟨⟨Z1194,Z6847,Z1194,Z1194⟩,⟨Z2230,(R Z7437 u89 89),Z2230,Z2230⟩,Z3352,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4275,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1244 96),(R (R (R Z6909 u37 37) u74 74) u101 101),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2316 u37 37) u46 46),(R (R Z7467 u37 37) u101 101),(R (R Z2316 u37 37) u46 46),(R (R Z2316 u37 37) u46 46)⟩,Z3428⟩,⟨⟨Z334,Z4466,Z334,Z334⟩,⟨(R u21 Z1484 21),Z7136,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R Z2678 u115 115),(R (R Z7585 u83 83) u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3651⟩,⟨⟨Z618,Z4715,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7259 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2965,(R (R Z7746 u37 37) u101 101),Z2965,Z2965⟩,Z3857⟩,⟨⟨Z1002,(R (R Z6571 u37 37) u101 101),Z1002,Z1002⟩,⟨(R u48 Z2045 48),Z7367,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3157,Z4083⟩⟩,⟨⟨⟨Z185,Z4319,Z185,Z185⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z6954 u82 82) u118 118),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 (R u110 Z2389 110) 112),(R (R Z7497 u82 82) u83 83),(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,Z3458⟩,⟨⟨Z391,Z4538,Z391,Z391⟩,⟨(R u32 Z1534 32),(R (R (R Z7180 u37 37) u74 74) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2750,(R (R (R Z7608 u37 37) u83 83) u101 101),Z2750,Z2750⟩,Z3712⟩,⟨⟨Z669,Z5075,Z669,Z669⟩,⟨Z1765,(R (R Z7278 u74 74) u118 118),Z1765,Z1765⟩,⟨Z3018,Z7779,Z3018,Z3018⟩,Z3879⟩,⟨⟨(R u21 Z1058 21),(R Z6755 u74 74),(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z2133,Z7386,Z2133,Z2133⟩,Z3250,Z4123⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4363,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1405,(R (R Z7009 u37 37) u101 101),Z1405,Z1405⟩,⟨(R u113 Z2508 113),(R Z7533 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3517⟩,⟨⟨Z512,Z4614,Z512,Z512⟩,⟨(R u32 Z1576 32),(R Z7201 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2822,(R Z7699 u89 89),Z2822,Z2822⟩,Z3767⟩,⟨⟨Z747,Z5439,Z747,Z747⟩,⟨Z1834,Z7306,Z1834,Z1834⟩,⟨Z3054,(R (R Z7804 u37 37) u101 101),Z3054,Z3054⟩,Z3987⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z6798 u37 37) u82 82) u101 101),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u110 Z2179 110),(R Z7410 u82 82),(R u110 Z2179 110),(R u110 Z2179 110)⟩,Z3322,Z4164⟩⟩,⟨⟨⟨Z295,Z4434,Z295,Z295⟩,⟨(R u96 Z1445 96),(R Z7052 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2648,(R Z7551 u82 82),Z2648,Z2648⟩,Z3614⟩,⟨⟨Z565,Z4664,Z565,Z565⟩,⟨(R u96 Z1608 96),(R (R Z7221 u74 74) u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2866,(R (R Z7718 u89 89) u118 118),Z2866,Z2866⟩,Z3824⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z5997 u37 37) u101 101),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u110 Z1968 110),(R Z7330 u83 83),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3115,Z7830,Z3115,Z3115⟩,Z4039⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z6856 u37 37) u101 101),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7442 u89 89),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3373,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4286,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6921 u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u110 Z2328 110),Z7476,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3434⟩,⟨⟨(R Z347 u67 67),Z4492,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1508,(R (R Z7146 u37 37) u101 101),Z1508,Z1508⟩,⟨(R u49 (R u21 Z2688 21) 49),(R Z7591 u83 83),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3674⟩,⟨⟨Z628,Z4730,Z628,Z628⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R (R Z7266 u37 37) u74 74) u101 101),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2973,(R Z7754 u118 118),Z2973,Z2973⟩,Z3863⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R (R Z6607 u37 37) u101 101),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2084,(R (R (R Z7372 u37 37) u101 101) u118 118),Z2084,Z2084⟩,(R Z3182 u46 46),Z4094⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4334,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1360,(R (R (R Z6963 u37 37) u83 83) u101 101),Z1360,Z1360⟩,⟨(R u48 Z2403 48),(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3488⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4547,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1548 96),(R Z7184 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2759 u50 50),(R Z7615 u83 83),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3735⟩,⟨⟨Z692,Z5343,Z692,Z692⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7284 u74 74) u118 118),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7790 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3885⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R Z6768 u89 89),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2138,Z7392,Z2138,Z2138⟩,(R (R Z3260 u111 111) u128 128),Z4134⟩⟩,⟨⟨⟨Z261,Z4378,Z261,Z261⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z7014 u37 37) u101 101),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u113 Z2516 113),(R Z7537 u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3524⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4628,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1580 32),(R (R Z7206 u74 74) u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2834 u115 115),(R (R (R Z7705 u37 37) u89 89) u101 101),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3774⟩,⟨⟨Z764,Z5455,Z764,Z764⟩,⟨Z1844,(R (R (R Z7312 u37 37) u82 82) u101 101),Z1844,Z1844⟩,⟨Z3077,(R (R (R Z7808 u37 37) u101 101) u118 118),Z3077,Z3077⟩,Z3998⟩,⟨⟨Z1148,(R Z6829 u89 89),Z1148,Z1148⟩,⟨Z2202,(R Z7417 u83 83),Z2202,Z2202⟩,Z3326,Z4175⟩⟩,⟨⟨⟨Z299,Z4443,Z299,Z299⟩,⟨(R u96 Z1452 96),Z7061,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7559 u82 82) u118 118),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3618⟩,⟨⟨Z573,Z4674,Z573,Z573⟩,⟨(R u96 Z1644 96),(R (R Z7238 u74 74) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2890 u104 104) u118 118) u128 128),(R Z7722 u89 89),(R (R (R Z2890 u104 104) u118 118) u128 128),(R (R (R Z2890 u104 104) u118 118) u128 128)⟩,Z3830⟩,⟨⟨(R (R Z909 u2 2) u50 50),(R Z6193 u74 74),(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R Z2001 u37 37),(R Z7347 u89 89),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨(R Z3127 u57 57),(R Z7848 u118 118),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4051⟩,⟨⟨(R u32 Z1212 32),(R (R Z6860 u37 37) u101 101),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2243 48),(R Z7448 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3384,Z4232⟩⟩⟩,⟨⟨⟨⟨Z158,Z4295,Z158,Z158⟩,⟨Z1307,(R (R Z6938 u37 37) u101 101),Z1307,Z1307⟩,⟨(R u112 (R u110 Z2375 110) 112),Z7487,(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,Z3445⟩,⟨⟨(R Z352 u67 67),Z4507,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7150 u37 37) u101 101),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u113 Z2718 113),(R (R (R Z7597 u37 37) u83 83) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3688⟩,⟨⟨(R Z640 u9 9),Z4908,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1751,(R (R (R Z7270 u37 37) u74 74) u101 101),Z1751,Z1751⟩,⟨Z2989,Z7766,Z2989,Z2989⟩,Z3869⟩,⟨⟨(R u21 Z1044 21),Z6724,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2112,(R (R Z7376 u37 37) u101 101),Z2112,Z2112⟩,(R u110 Z3203 110),Z4103⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4344,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1373,(R (R Z6987 u89 89) u118 118),Z1373,Z1373⟩,⟨(R u48 Z2407 48),(R (R Z7520 u82 82) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3495⟩,⟨⟨(R u65 Z450 65),Z4579,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1558 96),(R (R Z7189 u74 74) u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2797,(R (R Z7626 u83 83) u118 118),Z2797,Z2797⟩,Z3758⟩,⟨⟨Z705,Z5423,Z705,Z705⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7293 u82 82),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z3032,Z7796,Z3032,Z3032⟩,Z3927⟩,⟨⟨(R u21 Z1100 21),Z6777,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2146,Z7396,Z2146,Z2146⟩,(R u48 (R u32 Z3280 32) 48),Z4139⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4396,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1424 32),(R Z7030 u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R (R (R Z7541 u37 37) u82 82) u101 101) u118 118),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3553⟩,⟨⟨Z544,Z4639,Z544,Z544⟩,⟨(R u96 Z1600 96),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2839 u115 115),(R (R (R Z7709 u37 37) u89 89) u101 101),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3797⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5588,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1860,(R Z7317 u82 82),Z1860,Z1860⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7812 u37 37) u101 101),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,Z4019⟩,⟨⟨(R u21 Z1164 21),(R (R Z6834 u89 89) u118 118),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2207,(R Z7422 u83 83),Z2207,Z2207⟩,Z3335,Z4186⟩⟩,⟨⟨⟨Z310,Z4450,Z310,Z310⟩,⟨Z1463,(R (R (R Z7099 u37 37) u83 83) u101 101),Z1463,Z1463⟩,⟨Z2670,(R Z7565 u82 82),Z2670,Z2670⟩,Z3633⟩,⟨⟨Z590,Z4686,Z590,Z590⟩,⟨(R u96 Z1652 96),(R (R Z7242 u74 74) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2927 113),(R Z7736 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3847⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6345,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z2025 u101 101) u104 104) u111 111),Z7355,(R (R (R Z2025 u101 101) u104 104) u111 111),(R (R (R Z2025 u101 101) u104 104) u111 111)⟩,Z3135,Z4062⟩,⟨⟨(R u32 Z1221 32),Z6873,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2254 48),Z7454,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3395,Z4246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28746 ok28746)
