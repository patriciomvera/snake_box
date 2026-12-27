import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s43674 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3293449) (lf 891802890870751252) (lf 2113546)) (node (lf 99517413531813) (lf 9372080975723843518480) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 8043708253324154880046) (lf 1450145) (lf 1450145)) (node (lf 14832853149) (lf 945846087204503585) (lf 14832853149) (lf 14832853149))) (node (node (lf 24740957921293) (lf 3277107) (lf 7305649328194964455450) (lf 24740957921293)) (node (lf 33538124849165) (lf 6346391615862070296604) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560226109437932765320) (lf 8855364999165921312826) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 6051171642093026263048) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190542357) (lf 3342697) (lf 9076689904751377694788) (lf 46731190542357)) (node (lf 4094074901) (lf 8043744272225569259548) (lf 4094074901) (lf 4094074901)) (node (lf 16174948497) (lf 725157614459142152) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161131920359472) (lf 8559928838321111941132) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 102814874558611) (lf 981901280086278228) (lf 102814874558611) (lf 102814874558611)) (node (lf 11585104751533025091610) (lf 9297942731852075089960) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804653068487) (lf 1125988427059118094) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 5682272792713718054926) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 10134560903) (lf 3195157) (lf 945864778902454292) (lf 10134560903)) (node (lf 127005875314855) (lf 8043492068447412797464) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111478853765) (lf 9150485879449511854132) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070927) (lf 945847189870624806) (lf 14967070927) (lf 14967070927))) (node (node (lf 918828892453707908) (lf 3547567) (lf 7748524308352129875994) (lf 918828892453707908)) (node (lf 12684992653) (lf 6862945485923151052828) (lf 12684992653) (lf 12684992653)) (node (lf 1486246156383649802) (lf 9372080998813587701818) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 1621361843598065704) (lf 1125974681820758024) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1252047979033116695) (lf 3342711) (lf 9224480037820018114642) (lf 1252047979033116695)) (node (lf 7986470967) (lf 6862963501421172195358) (lf 7986470967) (lf 7986470967)) (node (lf 8043744303020015894674) (lf 1157540562082611208) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 204517216518196) (lf 7748308127873434304524) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 85835946946058649289785356) (lf 7822122127965194256400) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107381) (lf 7600896320263237877800) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 135250735710228) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663316666) (lf 9224065669270903930894) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1188989885655154697) (lf 3293467) (lf 9076491721079005593622) (lf 1188989885655154697)) (node (lf 57728185999397) (lf 7896017195049270280216) (lf 57728185999397) (lf 57728185999397)) (node (lf 127007486189767) (lf 9372080995515052818484) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056849) (lf 1157562556342026308) (lf 1056849) (lf 1056849))) (node (node (lf 96216999387271) (lf 3162443) (lf 7305793448880598712356) (lf 96216999387271)) (node (lf 105015105872015) (lf 6862999529118679597084) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 9150539935839179931724) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 6125057697579801018376) (lf 1007723) (lf 1007723))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 1107986675685179542) (lf 7600878300367170224158) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510330785989) (lf 882794047046451212) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672183) (lf 8560027917512914272268) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52228882915343) (lf 7379472327789397770256) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 9371900844932887904296) (lf 8523341855) (lf 8523341855)) (node (lf 6376087635) (lf 1044923634303172630) (lf 6376087635) (lf 6376087635)) (node (lf 17114816703) (lf 8560172033800502018062) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 6198790635083801870468) (lf 3162407) (lf 7748515298953851863062) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 8043681219631762702360) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485861384) (lf 8855401025763917086774) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9445732885817342951584) (lf 1126027460996972648) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82209907429036952849072140) (lf 3539287) (lf 7748515307749944885286) (lf 82209907429036952849072140)) (node (lf 11879702673) (lf 7379535384781250838556) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 9372063002007264231514) (lf 7583965263) (lf 7583965263)) (node (lf 16175128751) (lf 8560181037701221892104) (lf 16175128751) (lf 16175128751))) (node (node (lf 972878685320454280) (lf 878304192388087836) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16711622839) (lf 7822338308443889827870) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907479) (lf 725164211931660302) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775456473) (lf 9076689873965052117004) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8191210140627843072142) (lf 8043600150440423374864) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 499761) (lf 7527172396562072010796) (lf 499761) (lf 499761)) (node (lf 1126021967399051418) (lf 945844442769276954) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3195139) (lf 882787994900283412) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1125990074983677972) (lf 1204359)) (node (lf 1026919682631073957) (lf 7379400274593406222360) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1614019) (lf 9371909855430677545006) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 1044925284308811812) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887797112474236461066) (lf 3359035) (lf 9224110711864247484442) (lf 9887797112474236461066)) (node (lf 11879686285) (lf 6862900449926877265948) (lf 11879686285) (lf 11879686285)) (node (lf 6107553869) (lf 8043735281518988918842) (lf 6107553869) (lf 6107553869)) (node (lf 1892551) (lf 7748272096877392019464) (lf 1892551) (lf 1892551))) (node (node (lf 1243039678521868309) (lf 3457393) (lf 9224317900536851087428) (lf 1243039678521868309)) (node (lf 33538661720085) (lf 9371927859933582409756) (lf 33538661720085) (lf 33538661720085)) (node (lf 185823237144659) (lf 725162012505718792) (lf 185823237144659) (lf 185823237144659)) (node (lf 16175145169) (lf 738667307118788620) (lf 16175145169) (lf 16175145169))) (node (node (lf 120409073868947) (lf 6198790635077291409424) (lf 120409073868947) (lf 120409073868947)) (node (lf 16845889723) (lf 7600869298665473605672) (lf 16845889723) (lf 16845889723)) (node (lf 9076798002144061571270) (lf 88521021014036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946306040904549089338) (lf 7305586271203111387150) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 11208351879) (lf 3162391) (lf 1044950569250865172) (lf 11208351879)) (node (lf 1035923583082487942) (lf 7379454317788934766616) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412670172896167502018) (lf 7896161325630509187124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587351) (lf 1107976778603741222) (lf 17114587351) (lf 17114587351))) (node (node (lf 25839664226315) (lf 3260741) (lf 8560235090792355086362) (lf 25839664226315)) (node (lf 1360121175547961382) (lf 9371702679952213475356) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 5436448837) (lf 9150539933640156676168) (lf 5436448837) (lf 5436448837)) (node (lf 136904835899561) (lf 7231799291609604079624) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 118208171548823) (lf 3473785) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 7527055295275178770462) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1157560353292206088) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 6051225687487578062860) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736230924) (lf 6715326490739862650896) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 9297996775047603634216) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 725164212468531222) (lf 16711885015) (lf 16711885015)) (node (lf 8389615709) (lf 7748371179367729233934) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 92918464454791) (lf 3473693) (lf 7305649325995941199894) (lf 92918464454791)) (node (lf 97318121824421) (lf 6863008534118911098904) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 9371783759039157452854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1827025) (lf 1157552660871446598) (lf 1827025) (lf 1827025))) (node (node (lf 113811198828687) (lf 3342667) (lf 9224254832549881741348) (lf 113811198828687)) (node (lf 1450033) (lf 8043591149838238384156) (lf 1450033) (lf 1450033)) (node (lf 6375989263) (lf 9150666037728258162766) (lf 6375989263) (lf 6375989263)) (node (lf 16980517037) (lf 8560027915313891016712) (lf 16980517037) (lf 16980517037))) (node (node (lf 48929945329673) (lf 3359103) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655849) (lf 7379535385880762466334) (lf 3825655849) (lf 3825655849)) (node (lf 118761551708356) (lf 1157540562351046668) (lf 118761551708356) (lf 118761551708356)) (node (lf 140204310192311) (lf 7305658327697637818380) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572614550798358) (lf 8043564121643404345360) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 9298140890235679752232) (lf 17114325179) (lf 17114325179)) (node (lf 6107586587) (lf 1107967980363235350) (lf 6107586587) (lf 6107586587)) (node (lf 9445881521099733975230) (lf 8560181040999756775438) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7379454317793767399558) (lf 3326247) (lf 7748524306153106620438) (lf 7379454317793767399558)) (node (lf 8560081976655523119240) (lf 7896134288639582126104) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 110514274869385) (lf 9298140897932261146678) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876163) (lf 5239505895649074839560) (lf 1876163) (lf 1876163))) (node (node (lf 97316511015053) (lf 3473761) (lf 7748524314949199642662) (lf 97316511015053)) (node (lf 16174686381) (lf 8043618171436002656284) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 9372081028500401651824) (lf 5436448785) (lf 5436448785)) (node (lf 17114652879) (lf 9224317867551502254088) (lf 17114652879) (lf 17114652879))) (node (node (lf 50029859676187) (lf 878304192522305566) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416524441) (lf 8043744273325080887326) (lf 12416524441) (lf 12416524441)) (node (lf 119311441748167) (lf 1157515273717448718) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315055288) (lf 9076842996352382992396) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 270361) (lf 8043618164838932889616) (lf 270361) (lf 270361)) (node (lf 1564861) (lf 8855419034664868462636) (lf 1564861) (lf 1564861)) (node (lf 6241869901) (lf 1107970178647597082) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 1107967979624251412) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 9463472261) (lf 3244303) (lf 1044926379994693652) (lf 9463472261)) (node (lf 1368103) (lf 6198817661073102192664) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 7600878312461798129716) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604059) (lf 1125990077601628196) (lf 8523604059) (lf 8523604059))) (node (node (lf 95118293082253) (lf 3522875) (lf 8560036932408750424090) (lf 95118293082253)) (node (lf 1417381) (lf 7895918118056491204636) (lf 1417381) (lf 1417381)) (node (lf 6107537419) (lf 8855419042361449857082) (lf 6107537419) (lf 6107537419)) (node (lf 15503777959) (lf 675614712372822024) (lf 15503777959) (lf 15503777959))) (node (node (lf 30238650343447) (lf 3178869) (lf 8560235114981610897478) (lf 30238650343447)) (node (lf 12617973941) (lf 6420223629252828135454) (lf 12617973941) (lf 12617973941)) (node (lf 118211795902611) (lf 1157509775756574728) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 945832893064839180) (lf 16846315731) (lf 16846315731))) (node (node (lf 981886983818403986) (lf 7822104113566684741648) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094124077) (lf 9297969753449839362088) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 141298384551956) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067229403) (lf 9224047654872394416142) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 13356032135) (lf 3326231) (lf 1126027458379579412) (lf 13356032135)) (node (lf 26940786663461) (lf 7527046284777389129752) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 9298113875234985246772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587295) (lf 891820489163980868) (lf 17114587295) (lf 17114587295))) (node (node (lf 25840603750411) (lf 3211591) (lf 9224416956638909235226) (lf 25840603750411)) (node (lf 1450159) (lf 7822194192156302082076) (lf 1450159) (lf 1450159)) (node (lf 14027432133) (lf 9371927884122838220872) (lf 14027432133) (lf 14027432133)) (node (lf 132506789159081) (lf 6051225685288554807304) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118209782210711) (lf 3219847) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 7379508364282998194206) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704933445) (lf 88520081440780) (lf 5704933445) (lf 5704933445)) (node (lf 1684415537923153974) (lf 7748326142271943819276) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 990879889489084556) (lf 7895918111459421437968) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341815) (lf 7822320299542938452008) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 747686058896179222) (lf 14564368537) (lf 14564368537)) (node (lf 16980598973) (lf 7231871352502177021966) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 84122371432581) (lf 3440927) (lf 9224110709665224228886) (lf 84122371432581)) (node (lf 97318121824393) (lf 8043600154838469885976) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 9150485880549023481910) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810641) (lf 1157562556476244038) (lf 1810641) (lf 1810641))) (node (node (lf 927837191354318991) (lf 3162451) (lf 9224263839749136498724) (lf 927837191354318991)) (node (lf 7583703087) (lf 6863008536317934354460) (lf 7583703087) (lf 7583703087)) (node (lf 114912858267791) (lf 9372081013107238862932) (lf 114912858267791) (lf 114912858267791)) (node (lf 15369609389) (lf 7305658325498614562824) (lf 15369609389) (lf 15369609389))) (node (node (lf 84628054252200188107194376) (lf 3506559) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3825639449) (lf 7896044219945569435678) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587207) (lf 1157552656979132428) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 9224119711366920847372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 105014032031887) (lf 7822230214356251344912) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 9298275998224501112872) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439131) (lf 747682203089248282) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056889) (lf 9076743918260092289038) (lf 1056889) (lf 1056889)))) (node (node (node (lf 106507) (lf 3457325) (lf 8560235088593331830806) (lf 106507)) (node (lf 12550791341) (lf 8043744270026546003992) (lf 12550791341) (lf 12550791341)) (node (lf 119310502125705) (lf 8043681238323460374586) (lf 119310502125705) (lf 119310502125705)) (node (lf 133056343867586) (lf 6124949611188743929864) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 7674638256168252850316) (lf 3162467) (lf 8560235097389424853030) (lf 7674638256168252850316)) (node (lf 8855234388183685070992) (lf 9371783744745506291740) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448525) (lf 10805583892) (lf 14027448525) (lf 14027448525)) (node (lf 139654084739278) (lf 639588114242846732) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 32437673615371) (lf 1116999922052169780) (lf 32437673615371) (lf 32437673615371)) (node (lf 1531963) (lf 9298140884738121613342) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 1157532865903755278) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827377979499) (lf 738668406630416398) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1319065) (lf 8043681215233716191248) (lf 1319065) (lf 1319065)) (node (lf 2105535) (lf 9372080991117006307372) (lf 2105535) (lf 2105535)) (node (lf 8389369941) (lf 1125988427864424474) (lf 8389369941) (lf 8389369941)) (node (lf 3326211) (lf 882790193923571732) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 13221601413) (lf 3457297) (lf 945863679390810132) (lf 13221601413)) (node (lf 161631833489447) (lf 7379409281792660979736) (lf 161631833489447) (lf 161631833489447)) (node (lf 178126521466949) (lf 9371765743541136310324) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376054815) (lf 891803996489564198) (lf 6376054815) (lf 6376054815))) (node (node (lf 774704907479523460) (lf 3440961) (lf 7748515301152875118618) (lf 774704907479523460)) (node (lf 11879686309) (lf 9297870667660967264284) (lf 11879686309) (lf 11879686309)) (node (lf 7181295627) (lf 9150666026733141884986) (lf 7181295627) (lf 7181295627)) (node (lf 62129453998121) (lf 891787497707831304) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1252030385236410391) (lf 3211639) (lf 9224416980828165046342) (lf 1252030385236410391)) (node (lf 1499191) (lf 7379454321087469649950) (lf 1499191) (lf 1499191)) (node (lf 133605361377491) (lf 1157516372826439688) (lf 133605361377491) (lf 133605361377491)) (node (lf 8120868917) (lf 6051207673089068548108) (lf 8120868917) (lf 8120868917))) (node (node (lf 33537051025429) (lf 6641530507245635469328) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074909) (lf 7896026211044618059816) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 115459526115348) (lf 8120901719) (lf 8120901719)) (node (lf 140204578660539) (lf 7305604285601620901902) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 40133852274697) (lf 3490073) (lf 7231817313704694988822) (lf 40133852274697)) (node (lf 57728185999399) (lf 6715425574329711493144) (lf 57728185999399) (lf 57728185999399)) (node (lf 179225630408775) (lf 9150566944242804670516) (lf 179225630408775) (lf 179225630408775)) (node (lf 761945) (lf 1157552660737228868) (lf 761945) (lf 761945))) (node (node (lf 9961448981879765196810) (lf 3424585) (lf 7748380198661611896868) (lf 9961448981879765196810)) (node (lf 1433767) (lf 6862972507520915324956) (lf 1433767) (lf 1433767)) (node (lf 121509793800333) (lf 9372062992111659581512) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855486620552901755048) (lf 7748326140072920563720) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7896026205551489900690) (lf 3342715) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 8043591150937750011934) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820741) (lf 738667307118895116) (lf 6241820741) (lf 6241820741)) (node (lf 136905775538391) (lf 6125057699778824273932) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 17044242358287) (lf 6862945479326081286160) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309023) (lf 7896134297435675148328) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 1157533965952270358) (lf 1794139) (lf 1794139)) (node (lf 14093889002893577273406) (lf 9076545759876487626766) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 92919001391241) (lf 3195173) (lf 8560036930209727168534) (lf 92919001391241)) (node (lf 128104447402121) (lf 8043618169236979400728) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874311) (lf 8855364996966898057270) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105561) (lf 1157560358258262098) (lf 2105561) (lf 2105561))) (node (node (lf 44531361898509) (lf 3293523) (lf 9076843009546522525732) (lf 44531361898509)) (node (lf 7583703081) (lf 8043600157037493141532) (lf 7583703081) (lf 7583703081)) (node (lf 13893165199) (lf 9372081014206750490710) (lf 13893165199) (lf 13893165199)) (node (lf 131956697825452) (lf 9224119709167897591816) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 828750302635278472) (lf 981891930814890000) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639513) (lf 9297996769550045495326) (lf 8120639513) (lf 8120639513)) (node (lf 65426781003847) (lf 1157562552583929868) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147497) (lf 9076680866765797359628) (lf 8121147497) (lf 8121147497))) (node (node (lf 7010483411371519295630) (lf 6863008529720864587792) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 516157) (lf 6863008545114027376684) (lf 516157) (lf 516157)) (node (lf 138003407855771) (lf 882794047985975322) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105593) (lf 9224480000436622770190) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1155085) (lf 3506479) (lf 9224416954439885979670) (lf 1155085)) (node (lf 1523884) (lf 9298239960631389061144) (lf 1523884) (lf 1523884)) (node (lf 128107668906181) (lf 9371846811632964010042) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876165) (lf 9224002615577585745928) (lf 1876165) (lf 1876165))) (node (node (lf 14161207443) (lf 3309923) (lf 9224416963235979001894) (lf 14161207443)) (node (lf 20535787572) (lf 8043699236229295472668) (lf 20535787572) (lf 20535787572)) (node (lf 14027432137) (lf 141303753916449) (lf 14027432137) (lf 14027432137)) (node (lf 139653413453998) (lf 6124958620587021942796) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 10404224882845128286218) (lf 981891933633462330) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341787) (lf 8043555127638289121320) (lf 4228341787) (lf 4228341787)) (node (lf 122609976631447) (lf 1044923633766301710) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732002875) (lf 945833992576466958) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1315079681447624741) (lf 7896134284241535614992) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105533) (lf 7600896323561772761134) (lf 2105533) (lf 2105533)) (node (lf 8389369885) (lf 882795697723179044) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 1107970178647539732) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 1106053) (lf 3326217) (lf 945846087204503572) (lf 1106053)) (node (lf 125905692598437) (lf 5829873772398985314328) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105521) (lf 9371873826633658515502) (lf 2105521) (lf 2105521)) (node (lf 14832804045) (lf 945846092506480676) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143965709) (lf 3309875) (lf 7748371185964799000602) (lf 42333143965709)) (node (lf 1351112876781576204) (lf 6420178592157042720796) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8560262138234951729288) (lf 9150512904345811009594) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 6124958618387998687240) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801155093) (lf 3285391) (lf 9224263857341322543172) (lf 46732801155093)) (node (lf 3557072917) (lf 8855419025868775440412) (lf 3557072917) (lf 3557072917)) (node (lf 1728595) (lf 1157503178686709768) (lf 1728595) (lf 1728595)) (node (lf 1974505) (lf 9076437672385918910476) (lf 1974505) (lf 1974505))) (node (node (lf 120407060603027) (lf 1080980471888609364) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107355) (lf 9371729708147047514152) (lf 12685107355) (lf 12685107355)) (node (lf 122609976533143) (lf 1157562552718147598) (lf 122609976533143) (lf 122609976533143)) (node (lf 67627146502203) (lf 6051207674188580175886) (lf 67627146502203) (lf 67627146502203)))) (node (node (node (lf 11208302727) (lf 3277077) (lf 1044943972181000212) (lf 11208302727)) (node (lf 100617059360903) (lf 6641584554839210524696) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907571875973) (lf 7822338320538517733428) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587355) (lf 1157540564095877158) (lf 17114587355) (lf 17114587355))) (node (node (lf 7527046286980976582788) (lf 3178821) (lf 8560181047596826542106) (lf 7527046286980976582788)) (node (lf 1433647) (lf 7379454319987958022172) (lf 1433647) (lf 1433647)) (node (lf 1486246157188956170) (lf 8855365006862502707272) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 128108608430249) (lf 5682272789415183171592) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 100615582834835) (lf 3408249) (lf 9224480049914646020200) (lf 100615582834835)) (node (lf 3691307031) (lf 7527046288075924013086) (lf 3691307031) (lf 3691307031)) (node (lf 8929188018558074372242) (lf 1044923633363648520) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 204517484953652) (lf 8559964867118130970636) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 85837127537679366701088780) (lf 8043483056850111528976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107373) (lf 8043618178033072422952) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 141303753916436) (lf 8120901657) (lf 8120901657)) (node (lf 1135045111048782010) (lf 6125057700878335901710) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 1188989886728896521) (lf 3375389) (lf 9224065673668950442006) (lf 1188989886728896521)) (node (lf 57727112224777) (lf 8043591147639215128600) (lf 57727112224777) (lf 57727112224777)) (node (lf 113812943986823) (lf 7896044233139708969014) (lf 113812943986823) (lf 113812943986823)) (node (lf 106390194915959185433296928) (lf 945864784204152902) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 113810124972175) (lf 3195211) (lf 7748515306650433257508) (lf 113810124972175)) (node (lf 12819226791) (lf 7379508363183486566428) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 9372081008709192351820) (lf 5436465223) (lf 5436465223)) (node (lf 16980517093) (lf 7231862342004387381256) (lf 16980517093) (lf 16980517093))) (node (node (lf 13745439023113) (lf 3473789) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 7896026205547059920926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990910679573217476) (lf 1157532865769537548) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775440055) (lf 9076536751577721241612) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 52231030431771) (lf 7822194185559232315408) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325111) (lf 8855401018067335692328) (lf 12819325111) (lf 12819325111)) (node (lf 8255168603) (lf 1157552657650221078) (lf 8255168603) (lf 8255168603)) (node (lf 17114783967) (lf 9076680867865308987406) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 7379382255801213173892) (lf 3211559) (lf 8560172038198548529174) (lf 7379382255801213173892)) (node (lf 128105521160329) (lf 9298059816646293913624) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614661) (lf 9150548930943806783542) (lf 114912455614661) (lf 114912455614661)) (node (lf 2900074) (lf 1157562558757945448) (lf 2900074) (lf 2900074))) (node (node (lf 82209907429036952849072136) (lf 3318163) (lf 8560172046994641551398) (lf 82209907429036952849072136)) (node (lf 16174686383) (lf 7527109337371195686940) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 9372081016405773746266) (lf 5436465169) (lf 5436465169)) (node (lf 17114734799) (lf 9076689871766028861448) (lf 17114734799) (lf 17114734799))) (node (node (lf 1269787) (lf 981891931620196380) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 8043699237328807100446) (lf 12416622761) (lf 12416622761)) (node (lf 65426780905495) (lf 738668406630522894) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775456441) (lf 9224263826554996965388) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1318945) (lf 9150404794865009737744) (lf 1318945) (lf 1318945)) (node (lf 466993) (lf 7822338316140471222316) (lf 466993) (lf 466993)) (node (lf 1126020867820241050) (lf 1157540563290570778) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3219847) (lf 891795194289242132) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 882796790993436692) (lf 1597575)) (node (lf 1026915284316102788) (lf 7526974227183351070744) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1630403) (lf 9150666020136072118318) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 1157552658589745188) (lf 14832738461) (lf 14832738461))) (node (node (lf 9887797121270329483274) (lf 3391803) (lf 7231871359099246788634) (lf 9887797121270329483274)) (node (lf 1450157) (lf 7379409283991684235292) (lf 1450157) (lf 1450157)) (node (lf 7181295693) (lf 8043744288718243676218) (lf 7181295693) (lf 7181295693)) (node (lf 1892519) (lf 8559928836122088685576) (lf 1892519) (lf 1892519))) (node (node (lf 1243039680132481045) (lf 3482023) (lf 9076843027138708570180) (lf 1243039680132481045)) (node (lf 3557072917) (lf 9298239962830412316700) (lf 3557072917) (lf 3557072917)) (node (lf 185823505580115) (lf 693629111620550664) (lf 185823505580115) (lf 185823505580115)) (node (lf 16175145137) (lf 747674506507747340) (lf 16175145137) (lf 16175145137))) (node (node (lf 837756402579759250) (lf 6641512492847125954576) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845856923) (lf 7822230227550390878248) (lf 16845856923) (lf 16845856923)) (node (lf 8191327264458147414166) (lf 90170758299668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204713140467) (lf 7748308128972945932302) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 13355835527) (lf 3211543) (lf 1108000964973576212) (lf 13355835527)) (node (lf 1035927981128999046) (lf 7895963151853741735960) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7822338331541218279556) (lf 8043735278220454035508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038111) (lf 1157560355305472038) (lf 14967038111) (lf 14967038111))) (node (node (lf 25840603766799) (lf 3293509) (lf 9076743924857162055706) (lf 25840603766799)) (node (lf 1360121175547961358) (lf 6715389547731715719196) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 6241755205) (lf 8855401035659521736776) (lf 6241755205) (lf 6241755205)) (node (lf 128108474212521) (lf 8559964864919107715080) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 118208171532435) (lf 3506553) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 8043564129339985739806) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972369477) (lf 1125988426656464904) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440148023) (lf 6125012663782550487052) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 103914386186381) (lf 6862900443329807499280) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091061) (lf 9371783751342576058408) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 1157509776696098838) (lf 14564384921) (lf 14564384921)) (node (lf 8389615677) (lf 8560027918612425900046) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 110510650499207) (lf 3490077) (lf 7748371183765775745046) (lf 110510650499207)) (node (lf 101716168335525) (lf 7379517368183718068248) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 7600959378354602573878) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105567) (lf 1107994370789785670) (lf 2105567) (lf 2105567))) (node (node (lf 783713206245908614) (lf 3457357) (lf 7748524313849688014884) (lf 783713206245908614)) (node (lf 3288719405) (lf 8855247889082935050268) (lf 3288719405) (lf 3288719405)) (node (lf 52232104501263) (lf 9372026966613175435342) (lf 52232104501263) (lf 52232104501263)) (node (lf 16174915757) (lf 9076536749378697986056) (lf 16174915757) (lf 16174915757))) (node (node (lf 84626873552489231146975240) (lf 3383707) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825655833) (lf 7527109338470707314718) (lf 3825655833) (lf 3825655833)) (node (lf 120960574963908) (lf 1044912086343491596) (lf 120960574963908) (lf 120960574963908)) (node (lf 9372063017957968363734) (lf 7748380185467472363532) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 86441664369572614550798350) (lf 6715425569931664982032) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 9371927866530652176424) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694811) (lf 1157560354231730198) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105473) (lf 9076689875064563744782) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7379454317793767399556) (lf 3424553) (lf 8560181045397803286550) (lf 7379454317793767399556)) (node (lf 8560118005452542083208) (lf 8043708241229526974488) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035271) (lf 9150666024534118629430) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990887) (lf 630578715964833800) (lf 1990887) (lf 1990887))) (node (node (lf 114908697059469) (lf 3490145) (lf 8560181054193896308774) (lf 114908697059469)) (node (lf 11879653521) (lf 8855274910680699322396) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 9372081032898448162936) (lf 7583965257) (lf 7583965257)) (node (lf 17114652847) (lf 9076842994153359736840) (lf 17114652847) (lf 17114652847))) (node (node (lf 32437539397643) (lf 878301994975412276) (lf 32437539397643) (lf 32437539397643)) (node (lf 16711622825) (lf 9150548917749667250206) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415315) (lf 747686058359308302) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302006923448) (lf 9224479999337111142412) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270353) (lf 7527172381168909221904) (lf 270353) (lf 270353)) (node (lf 1564857) (lf 9150566939844758159404) (lf 1564857) (lf 1564857)) (node (lf 8389369947) (lf 1107974029354909722) (lf 8389369947) (lf 8389369947)) (node (lf 3285391) (lf 1125982378402168852) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 11074084997) (lf 3293455) (lf 1107976775717404692) (lf 11074084997)) (node (lf 30239724216359) (lf 6641539518842936737816) (lf 30239724216359) (lf 30239724216359)) (node (lf 1459212463857270853) (lf 7822239241346715402292) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 1157562554194542628) (lf 6376087583) (lf 6376087583))) (node (node (lf 112711552868493) (lf 3350935) (lf 9076545766473557393434) (lf 112711552868493)) (node (lf 12684992653) (lf 8043492070646436053020) (lf 12684992653) (lf 12684992653)) (node (lf 7181279243) (lf 9150566947541339553850) (lf 7181279243) (lf 7181279243)) (node (lf 1908841) (lf 693629111150739464) (lf 1908841) (lf 1908841))) (node (node (lf 47830836387863) (lf 3277173) (lf 9076743949046417866822) (lf 47830836387863)) (node (lf 12349513892) (lf 6641584558137745408030) (lf 12349513892) (lf 12349513892)) (node (lf 133605361361107) (lf 738678858701897736) (lf 133605361361107) (lf 133605361361107)) (node (lf 137455464243410) (lf 1044912086343385100) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 981886983952621714) (lf 7895891089861657165840) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094124061) (lf 9371756729744811786280) (lf 4094124061) (lf 4094124061)) (node (lf 9076798001593970114710) (lf 107762944606228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067229371) (lf 6051225688587089690638) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 7305658333200028598407) (lf 3408153) (lf 1126035154961088532) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 7379481339386699038744) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 9371900851529957670964) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 945863684692525124) (lf 778333) (lf 778333))) (node (node (lf 43432789794827) (lf 3260743) (lf 9224480007033692536858) (lf 43432789794827)) (node (lf 11879702695) (lf 8043555121041219354652) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 9298239987019668127816) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835670185) (lf 6125012661583527231496) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 118209782145159) (lf 3244411) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 7600869293167915466782) (lf 135802102669463) (lf 135802102669463)) (node (lf 46734814781461) (lf 141296639574028) (lf 46734814781461) (lf 46734814781461)) (node (lf 1684412239320891446) (lf 8559982881516640485388) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 990895282853224602) (lf 8043492064049366286352) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228341807) (lf 7896107275837910876200) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 1157516373765963798) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606779068) (lf 7305658328797149446158) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 110510650499205) (lf 3473695) (lf 7231871356900223533078) (lf 110510650499205)) (node (lf 128104984289447) (lf 9150404799263056248856) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933166964805) (lf 8043699250522946633782) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105565) (lf 1044950573076250706) (lf 2105565) (lf 2105565))) (node (node (lf 927837191354310790) (lf 3195219) (lf 8560235096289913225252) (lf 927837191354310790)) (node (lf 3288703017) (lf 7379517370382741323804) (lf 3288703017) (lf 3288703017)) (node (lf 14027448463) (lf 9298140915524447191126) (lf 14027448463) (lf 14027448463)) (node (lf 16980222125) (lf 7748380183268449107976) (lf 16980222125) (lf 16980222125))) (node (node (lf 101715094462601) (lf 3539327) (lf 101715094462601) (lf 101715094462601)) (node (lf 8120639541) (lf 8043618172535514284062) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470535) (lf 1107974028415385612) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372063017957162926262) (lf 7305793435686459179020) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 122606218076303) (lf 7896017190651223769104) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 9372062974519473537064) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139035) (lf 747686059164614682) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056881) (lf 9224317870850037137422) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1812062219) (lf 3506477) (lf 9076743922658138800150) (lf 1812062219)) (node (lf 12483674284) (lf 8855419023669752184856) (lf 12483674284) (lf 12483674284)) (node (lf 128106595147913) (lf 8855337977568157040698) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908965) (lf 7231754255613330292744) (lf 1908965) (lf 1908965))) (node (node (lf 7674638256168252850312) (lf 3195235) (lf 9076743931454231822374) (lf 7674638256168252850312)) (node (lf 3959873589) (lf 7527172387765978988572) (lf 3959873589) (lf 3959873589)) (node (lf 14027448521) (lf 88520753422358) (lf 14027448521) (lf 14027448521)) (node (lf 139654084739246) (lf 5534662810227242549260) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 50029859659787) (lf 1135014320561684532) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124059) (lf 9371927861033094037534) (lf 4094124059) (lf 4094124059)) (node (lf 135804250415255) (lf 891801246435426318) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827377979483) (lf 747675606019375118) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319057) (lf 9371846788543219826704) (lf 1319057) (lf 1319057)) (node (lf 1548473) (lf 7379508373079091216430) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 747687708901818404) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 891797393312530452) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 13221798021) (lf 3490065) (lf 1044942872669356052) (lf 13221798021)) (node (lf 161631833538599) (lf 7526983234382605828120) (lf 161631833538599) (lf 161631833538599)) (node (lf 117111747322053) (lf 7822257255745224917044) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 1157533967026012198) (lf 6375989279) (lf 6375989279))) (node (node (lf 918820095555379332) (lf 3473729) (lf 8560172040397571784730) (lf 918820095555379332)) (node (lf 11879686285) (lf 9371657643955939688476) (lf 11879686285) (lf 11879686285)) (node (lf 7181393931) (lf 9298239979323086733370) (lf 7181393931) (lf 7181393931)) (node (lf 66527500509225) (lf 945830694041583624) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1252047977422454807) (lf 3252619) (lf 9224480031222948347974) (lf 1252047977422454807)) (node (lf 3825655847) (lf 7895963155152276619294) (lf 3825655847) (lf 3825655847)) (node (lf 120410953375891) (lf 882794046778015752) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389304373) (lf 6124994649384040972300) (lf 8389304373) (lf 8389304373))) (node (node (lf 51129237069845) (lf 6715317483540607893520) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094009373) (lf 8855256902879259574312) (lf 4094009373) (lf 4094009373)) (node (lf 5973401625) (lf 141301337702420) (lf 5973401625) (lf 5973401625)) (node (lf 138005018534075) (lf 7748326143371455447054) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 40134926016521) (lf 3522841) (lf 7305604289999667413014) (lf 40134926016521)) (node (lf 57727112241161) (lf 7379508360984463310872) (lf 57727112241161) (lf 57727112241161)) (node (lf 179226167279687) (lf 9298239976024551850036) (lf 179226167279687) (lf 179226167279687)) (node (lf 761937) (lf 1107993271278157892) (lf 761937) (lf 761937))) (node (node (lf 9961593097067841052682) (lf 3457353) (lf 8560036937906308562980) (lf 9961593097067841052682)) (node (lf 12819226767) (lf 7379481341585722294300) (lf 12819226767) (lf 12819226767)) (node (lf 13758931085) (lf 9372081006510169096264) (lf 13758931085) (lf 13758931085)) (node (lf 9150634525732254580904) (lf 8559982879317617229832) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7896026202252887867526) (lf 3375485) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855785096552431766) (lf 9150395795362336374814) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6241820693) (lf 738678858970333196) (lf 6241820693) (lf 6241820693)) (node (lf 136905775538359) (lf 7231862344203410636812) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 34636696870935) (lf 7379454313390888255504) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341879) (lf 8855364989270316662824) (lf 8523341879) (lf 8523341879)) (node (lf 6241869907) (lf 945844442500841494) (lf 6241869907) (lf 6241869907)) (node (lf 14093889002893308837950) (lf 9224119712466432475150) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 110511187435657) (lf 3260709) (lf 9076545764274534137878) (lf 110511187435657)) (node (lf 128104984289445) (lf 7527172385566955733016) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259986953) (lf 9150512902146787754038) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777825) (lf 1126015366369067090) (lf 1777825) (lf 1777825))) (node (node (lf 26939175854089) (lf 3342675) (lf 9224416962136467374116) (lf 26939175854089)) (node (lf 7583703057) (lf 8855256896282189807644) (lf 7583703057) (lf 7583703057)) (node (lf 14966972559) (lf 9150666044325327929434) (lf 14966972559) (lf 14966972559)) (node (lf 138554572898476) (lf 8560172030501967134728) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 972865490711134344) (lf 878300893584719896) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12416639157) (lf 9371783745845017919518) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 88520215658510) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147481) (lf 9224254819355742208012) (lf 8121147481) (lf 8121147481))) (node (node (lf 8191075032088930599054) (lf 7379517363785671557136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516153) (lf 8043600165833586163756) (lf 516153) (lf 516153)) (node (lf 1126021967399051474) (lf 1157532866709061658) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105585) (lf 693636807732150292) (lf 2105585) (lf 2105585)))) (node (node (node (lf 15944059559947) (lf 3162419) (lf 9224480004834669281302) (lf 15944059559947)) (node (lf 1523886) (lf 9298275989428408090648) (lf 1523886) (lf 1523886)) (node (lf 128106595131529) (lf 7822338323837052616762) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876133) (lf 639585915219591176) (lf 1876133) (lf 1876133))) (node (node (lf 14161240211) (lf 3342691) (lf 9224480013630762303526) (lf 14161240211)) (node (lf 20535787574) (lf 9150503880653881835548) (lf 20535787574) (lf 20535787574)) (node (lf 14027432081) (lf 137449759055994) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 7231763265011608305676) (lf 1974385) (lf 1974385))) (node (node (lf 10404368998033204142090) (lf 954875284275494988) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8254906427) (lf 9297933724652820332584) (lf 8254906427) (lf 8254906427)) (node (lf 135804116164807) (lf 1157552657113350158) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727731871803) (lf 1044913185855012878) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 160531650773029) (lf 8043708236831480463376) (lf 160531650773029) (lf 160531650773029)) (node (lf 1515697) (lf 8043618181331607306286) (lf 1515697) (lf 1515697)) (node (lf 14832853205) (lf 1157532867380150308) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 1125984577425457172) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1204357) (lf 3178765) (lf 1044925280483049492) (lf 1204357)) (node (lf 99517145063557) (lf 6715317487938654404632) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105505) (lf 8855401021365870575662) (lf 2105505) (lf 2105505)) (node (lf 16980353237) (lf 945846090358997028) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217707533) (lf 3326259) (lf 8560027925209495666714) (lf 42334217707533)) (node (lf 11068316686594672459788) (lf 6641539521041959993372) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8560262142083443769480) (lf 9298086856935755857978) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 7231763262812585050120) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801187861) (lf 3375473) (lf 8560235113882099269700) (lf 46732801187861)) (node (lf 434213) (lf 9150566931048665137180) (lf 434213) (lf 434213)) (node (lf 50033618231379) (lf 88519813005320) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974481) (lf 9224011624975863758860) (lf 1974481) (lf 1974481))) (node (node (lf 102815008776339) (lf 1117009268907638868) (lf 102815008776339) (lf 102815008776339)) (node (lf 16845873339) (lf 6715425583125804515368) (lf 16845873339) (lf 16845873339)) (node (lf 135804653068439) (lf 88520752545812) (lf 135804653068439) (lf 135804653068439)) (node (lf 13946306041455445884986) (lf 6124994650483552600078) (lf 13946306041455445884986) (lf 13946306041455445884986)))) (node (node (node (lf 13355786375) (lf 3293461) (lf 1107994367903711252) (lf 13355786375)) (node (lf 127005875364007) (lf 6715371531134182948888) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 9150503893848021368884) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070879) (lf 1044926383820439590) (lf 14967070879) (lf 14967070879))) (node (node (lf 1171471) (lf 3195205) (lf 9076689881661633511450) (lf 1171471)) (node (lf 26941189316623) (lf 8043537106642709839900) (lf 26941189316623) (lf 26941189316623)) (node (lf 1486246157188972554) (lf 9150512912042392404040) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 132506789388489) (lf 6051207670890045292552) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 118207768879251) (lf 3424633) (lf 118207768879251) (lf 118207768879251)) (node (lf 7986405415) (lf 8043555122140730982430) (lf 7986405415) (lf 7986405415)) (node (lf 8929206032956583854226) (lf 1157552656710696968) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2023543) (lf 9076473701182937939980) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280084) (lf 6198817656675055681552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 8855274917277769089064) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 137449758998548) (lf 14564384981) (lf 14564384981)) (node (lf 1144052310303523002) (lf 7231862345302922264590) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 1188989886728962057) (lf 3391773) (lf 6125057705276382412822) (lf 1188989886728962057)) (node (lf 89464347826477860678582280) (lf 9150395792063801491480) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8486466157489772093634) (lf 8043618185729653817398) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1827037) (lf 1157540566243360838) (lf 1827037) (lf 1827037))) (node (node (lf 113811198713999) (lf 3244363) (lf 8560172045895129923620) (lf 113811198713999)) (node (lf 11745419407) (lf 7600869292068403839004) (lf 11745419407) (lf 11745419407)) (node (lf 6375989319) (lf 9298140911126400680014) (lf 6375989319) (lf 6375989319)) (node (lf 16175112365) (lf 7305649318299359805448) (lf 16175112365) (lf 16175112365))) (node (node (lf 31337759301641) (lf 3506557) (lf 31337759301641) (lf 31337759301641)) (node (lf 1107989974220062870) (lf 8043600158137004769310) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 990910679573217476) (lf 891801246301208588) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775308983) (lf 9224110704167666089996) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 34636696838159) (lf 7379481334988652527632) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325103) (lf 9150548923247225389096) (lf 12819325103) (lf 12819325103)) (node (lf 6376087579) (lf 1107967979624341526) (lf 6376087579) (lf 6376087579)) (node (lf 17114783935) (lf 9224254820455253835790) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 7379454313395251101828) (lf 3260711) (lf 9076680872263355498518) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 7822338305145354944536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119310502125765) (lf 9298122883533751631926) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892581) (lf 1126035157578367094) (lf 1892581) (lf 1892581))) (node (node (lf 82209907429036952849055752) (lf 3375457) (lf 9076680881059448520742) (lf 82209907429036952849055752)) (node (lf 11879686313) (lf 7600896313666168111132) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 9298276037806919712880) (lf 5436448841) (lf 5436448841)) (node (lf 17114734767) (lf 9224263824355973709832) (lf 17114734767) (lf 17114734767))) (node (node (lf 17044376608779) (lf 878300893987373086) (lf 17044376608779) (lf 17044376608779)) (node (lf 12416622745) (lf 8043708244528061857822) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151126) (lf 738678859104550926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775325369) (lf 9076743917160580661260) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 270367) (lf 9371765723749927010320) (lf 270367) (lf 270367)) (node (lf 1056817) (lf 9150503889449974857772) (lf 1056817) (lf 1056817)) (node (lf 1126021967331868826) (lf 1044923634571608090) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227907) (lf 945838390622994452) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 891803990382395412) (lf 1597587)) (node (lf 1026919682362613892) (lf 7895909108658213191704) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1728707) (lf 9372062977818008420398) (lf 1728707) (lf 1728707)) (node (lf 6376087639) (lf 1107975679092113444) (lf 6376087639) (lf 6376087639))) (node (node (lf 9887797121271134789642) (lf 3473723) (lf 7305658335394219212826) (lf 9887797121271134789642)) (node (lf 12684992677) (lf 7526983236581629083676) (lf 12684992677) (lf 12684992677)) (node (lf 5302231051) (lf 9298122885732774887482) (lf 5302231051) (lf 5302231051)) (node (lf 16577781959) (lf 9076437670186895654920) (lf 16577781959) (lf 16577781959))) (node (node (lf 1243039680132513813) (lf 3506545) (lf 9224416979728653418564) (lf 1243039680132513813)) (node (lf 103366442524836) (lf 9298275991627431346204) (lf 103366442524836) (lf 103366442524836)) (node (lf 185823505596499) (lf 725164211529007112) (lf 185823505596499) (lf 185823505596499)) (node (lf 16846348531) (lf 882782497342128140) (lf 16846348531) (lf 16846348531))) (node (node (lf 981871590655615122) (lf 7379382255796850196496) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1126004373065261210) (lf 8043591156435308150824) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9076798002144061571222) (lf 141298250317844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204713140443) (lf 8559964868217642598414) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 11208417415) (lf 3277079) (lf 1126015363751493652) (lf 11208417415)) (node (lf 1035927981531652230) (lf 8043537104443686584344) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412634141899923931268) (lf 8855392017465150701620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587343) (lf 1125991177113255974) (lf 17114587343) (lf 17114587343))) (node (node (lf 43432789811215) (lf 3342661) (lf 9224317877447106904090) (lf 43432789811215)) (node (lf 11879702695) (lf 6862963500321660567580) (lf 11879702695) (lf 11879702695)) (node (lf 5167947789) (lf 9150548940839411433544) (lf 5167947789) (lf 5167947789)) (node (lf 136905372803273) (lf 9076473698983914684424) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 118209782145171) (lf 3539321) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407757334) (lf 6715425577628246376478) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820755) (lf 725157614727577612) (lf 6241820755) (lf 6241820755)) (node (lf 69826975031351) (lf 7231817308207136849932) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 121506572230797) (lf 7379409277394614468624) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 7527172394363048755240) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 738678859641421846) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227422780) (lf 9076536752677232869390) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 92919001325703) (lf 3359007) (lf 8560027923010472411158) (lf 92919001325703)) (node (lf 92919941079177) (lf 7600878297068635340824) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489704943750) (lf 7896107283534492270646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1826977) (lf 1157560357452955718) (lf 1826977) (lf 1826977))) (node (node (lf 927828394321764486) (lf 3490125) (lf 8560181053094384680996) (lf 927828394321764486)) (node (lf 3288719401) (lf 9150395794262824747036) (lf 3288719401) (lf 3288719401)) (node (lf 12322848423588720590862) (lf 9372062995410194464846) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16980418765) (lf 9224110701968642834440) (lf 16980418765) (lf 16980418765))) (node (node (lf 84628054252200188107210772) (lf 3408255) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639543) (lf 7600896314765679738910) (lf 8120639543) (lf 8120639543)) (node (lf 120960776315076) (lf 1044923633632083980) (lf 120960776315076) (lf 120960776315076)) (node (lf 9372063017957968363702) (lf 8560036924712169029644) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 86441664369572614550765582) (lf 7379508356586416799760) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292319) (lf 9298239969427482083368) (lf 12819292319) (lf 12819292319)) (node (lf 8255135771) (lf 1125988427595989014) (lf 8255135771) (lf 8255135771)) (node (lf 1056895) (lf 9224263827654508593166) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1006739467) (lf 3522857) (lf 9076689879462610255894) (lf 1006739467)) (node (lf 8560118009301034123400) (lf 9371873814539030609944) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614601) (lf 9372062982216054931510) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892547) (lf 5534653800828964536328) (lf 1892547) (lf 1892547))) (node (node (lf 97316511015049) (lf 3514795) (lf 9076689888258703278118) (lf 97316511015049)) (node (lf 16174686377) (lf 9150422815860589019164) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 88519813898248) (lf 5436416017) (lf 5436416017)) (node (lf 15503843503) (lf 9224416946743304585224) (lf 15503843503) (lf 15503843503))) (node (node (lf 50029725442059) (lf 954870335466537012) (lf 50029725442059) (lf 50029725442059)) (node (lf 16711622809) (lf 8855419026968287068190) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748119) (lf 1157516373229092878) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058409375531192) (lf 675618010907705358) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1319071) (lf 7822320286348798918672) (lf 1319071) (lf 1319071)) (node (lf 1564849) (lf 9298239971626505338924) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 1107970179386490906) (lf 6241869853) (lf 6241869853)) (node (lf 3293443) (lf 738675003700232212) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 13221568645) (lf 3375377) (lf 1125991174495322132) (lf 13221568645)) (node (lf 1324087980348211239) (lf 6715326495137909162008) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 178125984563269) (lf 7896026217641687826484) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376054863) (lf 882796797234806822) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293049477) (lf 3375425) (lf 9224119719063502241818) (lf 95118293049477)) (node (lf 1548461) (lf 8855148809891132719132) (lf 1548461) (lf 1548461)) (node (lf 7181393999) (lf 9298140900131284402234) (lf 7181393999) (lf 7181393999)) (node (lf 66528037642313) (lf 738665108095533064) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 47832447000599) (lf 3309941) (lf 9224317901636362715206) (lf 47832447000599)) (node (lf 12617949348) (lf 6715371534432717832222) (lf 12617949348) (lf 12617949348)) (node (lf 120410819158163) (lf 1157515273314795528) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389599317) (lf 1107962482066096140) (lf 8389599317) (lf 8389599317))) (node (node (lf 1286173) (lf 8043465042451602014224) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 7379517376979811090472) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 108862456250388) (lf 5973401685) (lf 5973401685)) (node (lf 139105067032763) (lf 6125012664882062114830) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 1122313) (lf 3424537) (lf 6051225692985136201750) (lf 1122313)) (node (lf 57727112241189) (lf 7527055291976643887128) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834058006599) (lf 8043744285419708792884) (lf 47834058006599) (lf 47834058006599)) (node (lf 778329) (lf 1157540566109143108) (lf 778329) (lf 778329))) (node (node (lf 43433863536651) (lf 3293511) (lf 7231871364596804927524) (lf 43433863536651)) (node (lf 12819226791) (lf 9297933718055750565916) (lf 12819226791) (lf 12819226791)) (node (lf 14027432077) (lf 9372026963314640552008) (lf 14027432077) (lf 14027432077)) (node (lf 9150666052579048063176) (lf 7231817306008113594376) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 6715326495144419672198) (lf 3277179) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 7822230222052832739358) (lf 105015642742935) (lf 105015642742935)) (node (lf 5704933397) (lf 725162012774154252) (lf 5704933397) (lf 5704933397)) (node (lf 1684415537855774774) (lf 9076491715581447454732) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 990895282853224588) (lf 6641584550441164013584) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341791) (lf 9298059825442386935848) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 882794047717539862) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 7748380186566983991310) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110511187370117) (lf 3490079) (lf 7305658333195195957270) (lf 110511187370117)) (node (lf 101716168335497) (lf 7379535382582227583000) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 7896134305132256542774) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810593) (lf 1157552661676752978) (lf 1810593) (lf 1810593))) (node (node (lf 1187857) (lf 3227987) (lf 9076743930354720194596) (lf 1187857)) (node (lf 3288702993) (lf 7527091322972686172188) (lf 3288702993) (lf 3288702993)) (node (lf 14966972615) (lf 9371927891819419615318) (lf 14966972615) (lf 14966972615)) (node (lf 138554573095116) (lf 8560036922513145774088) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 119307280507017) (lf 878288798419763216) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825541145) (lf 8855274911780210950174) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907539) (lf 1157560353560641548) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372058511608756486326) (lf 7748515293456293724172) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 105014031999119) (lf 8043591143241168617488) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325151) (lf 9372080988917983051816) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 747682209196195866) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105599) (lf 9076842997451894620174) (lf 2105599) (lf 2105599)))) (node (node (node (lf 122891) (lf 3522861) (lf 9224317875248083648534) (lf 122891)) (node (lf 12483674284) (lf 9150566928849641881624) (lf 12483674284) (lf 12483674284)) (node (lf 128107132035269) (lf 9150485882748046737466) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 7305541231908302716936) (lf 15638241477) (lf 15638241477))) (node (node (lf 7674638256168252833928) (lf 3228003) (lf 9224317884044176670758) (lf 7674638256168252833928)) (node (lf 168229171806260) (lf 8043681221830785957916) (lf 168229171806260) (lf 168229171806260)) (node (lf 16174948559) (lf 88521021857818) (lf 16174948559) (lf 16174948559)) (node (lf 131956832059566) (lf 5682236762817187397644) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 50031738740763) (lf 963877534855512118) (lf 50031738740763) (lf 50031738740763)) (node (lf 8254890043) (lf 9298275992726942973982) (lf 8254890043) (lf 8254890043)) (node (lf 122609976631495) (lf 945844441963970574) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979451) (lf 882783596853755918) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1351717) (lf 7822338300747308433424) (lf 1351717) (lf 1351717)) (node (lf 1548465) (lf 7896026214343152943150) (lf 1548465) (lf 1548465)) (node (lf 8389369933) (lf 1157516374705487908) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 945840589646282772) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 882795696314450053) (lf 3522833) (lf 1107993268392067092) (lf 882795696314450053)) (node (lf 100617059377319) (lf 7822131139562495524888) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 8043618184630142189620) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523603999) (lf 945847186716147745) (lf 8523603999) (lf 8523603999))) (node (node (lf 918828891648401540) (lf 3506497) (lf 9076680874462378754074) (lf 918828891648401540)) (node (lf 12684992677) (lf 6641584557038233780252) (lf 12684992677) (lf 12684992677)) (node (lf 1486246157188972620) (lf 9298276008120105762874) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 1621361844068098088) (lf 1044909887320129544) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1252047979033067543) (lf 3277175) (lf 9076843034835289964626) (lf 1252047979033067543)) (node (lf 7986421815) (lf 8043537107742221467678) (lf 7986421815) (lf 7986421815)) (node (lf 133605092909203) (lf 891801246032773128) (lf 133605092909203) (lf 133605092909203)) (node (lf 204517485248596) (lf 7231799293808627335180) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 33537051025421) (lf 6862891436130552741904) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107757) (lf 9150404808059149271080) (lf 8389107757) (lf 8389107757)) (node (lf 5973385241) (lf 127554154201108) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663513306) (lf 8559982882616152113166) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 7748326147769501958166) (lf 40134926082057)) (node (lf 26940786647049) (lf 7600869289869380583448) (lf 26940786647049) (lf 26940786647049)) (node (lf 179226167328839) (lf 9372026952319524274228) (lf 179226167328839) (lf 179226167328839)) (node (lf 1056861) (lf 1157560357318737988) (lf 1056861) (lf 1056861))) (node (node (lf 9961593105863934074890) (lf 3490121) (lf 9076545771971115532324) (lf 9961593105863934074890)) (node (lf 1564847) (lf 8043564128240474112028) (lf 1564847) (lf 1564847)) (node (lf 14832738445) (lf 8043708269816829296716) (lf 14832738445) (lf 14832738445)) (node (lf 9150666052579047833768) (lf 9076491713382424199176) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7896026205551489900678) (lf 3391869) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1107989974287311014) (lf 6863008537417445982238) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5704818709) (lf 1157515273583230988) (lf 5704818709) (lf 5704818709)) (node (lf 140204444672231) (lf 7305649320498383061004) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 52228882915351) (lf 7895963147455695224848) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228243487) (lf 9150512894450206359592) (lf 4228243487) (lf 4228243487)) (node (lf 51133398278171) (lf 945838393777602582) (lf 51133398278171) (lf 51133398278171)) (node (lf 17114816759) (lf 7305793436785970806798) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 110512261177481) (lf 3309861) (lf 9224119716864478986262) (lf 110512261177481)) (node (lf 101716168319113) (lf 7822320290746845429784) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 9371900852629469298742) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105553) (lf 1157562557281550418) (lf 2105553) (lf 2105553))) (node (node (lf 26939175837705) (lf 3359063) (lf 9224480012531250675748) (lf 26939175837705)) (node (lf 11879702701) (lf 9150404801462079504412) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378695822) (lf 9298239996915272777818) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 138553767592108) (lf 9076680864566774104072) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 972878685320454294) (lf 878288799225069596) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12416639145) (lf 8043681222930297585694) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003799) (lf 141296773791758) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121147449) (lf 7748524300655548481548) (lf 8121147449) (lf 8121147449))) (node (node (lf 8191210140627843104918) (lf 7527091316375616405520) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516145) (lf 9150404810258172526636) (lf 516145) (lf 516145)) (node (lf 999920078253867162) (lf 891801247240732698) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162371) (lf 738672804676943892) (lf 3162371) (lf 3162371)))) (node (node (node (lf 42332338626571) (lf 3195187) (lf 6125057707475405668378) (lf 42332338626571)) (node (lf 1417261) (lf 9372080980121890029592) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 8043699252721969889338) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 5534662808028219293704) (lf 15369543845) (lf 15369543845))) (node (node (lf 115459056910483) (lf 3211625) (lf 7748524331441874059332) (lf 115459056910483)) (node (lf 1482805) (lf 8043708243428550230044) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 725156514947497992) (lf 16174948553) (lf 16174948553)) (node (lf 1657395039200477232) (lf 7305550241306580729868) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 10404369013426366930954) (lf 981896882039767116) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 67624193450011) (lf 8043564134837543878696) (lf 67624193450011) (lf 67624193450011)) (node (lf 118211661586583) (lf 1107974028549603342) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243630683) (lf 1107963581577723918) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 160532187643941) (lf 9371873810140984098832) (lf 160532187643941) (lf 160532187643941)) (node (lf 1515681) (lf 8855337970971087274030) (lf 1515681) (lf 1515681)) (node (lf 14832853197) (lf 891802890870751265) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 747687700647411732) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 1597573) (lf 3244301) (lf 1107975676205760532) (lf 1597573)) (node (lf 125906229502117) (lf 6862891440528599253016) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445588753034933305504) (lf 9150548926545760272430) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832803997) (lf 1157540563961659428) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217805837) (lf 3522871) (lf 9076536759274302636058) (lf 42334217805837)) (node (lf 11879686309) (lf 6715326497336932417564) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443753096) (lf 9371873833230728282170) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2023655) (lf 7305550239107557474312) (lf 2023655) (lf 2023655))) (node (node (lf 1243022086335823893) (lf 3408241) (lf 9076743947946906239044) (lf 1243022086335823893)) (node (lf 434197) (lf 9298140883638609985564) (lf 434197) (lf 434197)) (node (lf 1522266157846528083) (lf 141296371138568) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1974449) (lf 675616911396077580) (lf 1974449) (lf 1974449))) (node (node (lf 120409073901723) (lf 1144052856904466556) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325083) (lf 7379508369780556333096) (lf 12819325083) (lf 12819325083)) (node (lf 135804116066455) (lf 141297310679060) (lf 135804116066455) (lf 135804116066455)) (node (lf 13946297033705294348346) (lf 7231799294908138962958) (lf 13946297033705294348346) (lf 13946297033705294348346)))) (node (node (node (lf 10134610055) (lf 3326229) (lf 1126008766681628692) (lf 10134610055)) (node (lf 1035927981531660455) (lf 6862945483724127797272) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125908377182341) (lf 7822347327737772490804) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967038159) (lf 1157552658723962918) (lf 14967038159) (lf 14967038159))) (node (node (lf 17043571204107) (lf 3227973) (lf 9224263834251578359834) (lf 17043571204107)) (node (lf 34637770711055) (lf 9297915703657241051164) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 9298086864632337252424) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 6124994647185017716744) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 100615985504407) (lf 3449251) (lf 100615985504407) (lf 100615985504407)) (node (lf 7986405399) (lf 6862972508620426952734) (lf 7986405399) (lf 7986405399)) (node (lf 8929206034056095482002) (lf 1107974028146950152) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827109511255) (lf 9224047653772882788364) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736280076) (lf 6346391609265000529936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 9150422822457658785832) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 141304022384660) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 7305649321597894688782) (lf 2072701) (lf 2072701)))) (node (node (node (lf 84122371432583) (lf 3440925) (lf 7231862349700968775702) (lf 84122371432583)) (node (lf 89464347826477860678565896) (lf 9297969744653746339864) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7896134315035445444742) (lf 9297996782744185028662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1827033) (lf 1044943976006484038) (lf 1827033) (lf 1827033))) (node (node (lf 96217938911367) (lf 3293515) (lf 9076680879959936892964) (lf 96217938911367)) (node (lf 12819226767) (lf 7822230220953321111580) (lf 12819226767) (lf 12819226767)) (node (lf 5302181903) (lf 9371927887421373104206) (lf 5302181903) (lf 5302181903)) (node (lf 16980517069) (lf 7748371176069194350600) (lf 16980517069) (lf 16980517069))) (node (node (lf 31337759285257) (lf 3539325) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655861) (lf 9150404802561591132190) (lf 3825655861) (lf 3825655861)) (node (lf 120960776315090) (lf 945844441829752844) (lf 120960776315090) (lf 120960776315090)) (node (lf 140204310421687) (lf 7231871351402665394188) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 52228882882575) (lf 7895990169053459496976) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325087) (lf 9150566937645734903848) (lf 12819325087) (lf 12819325087)) (node (lf 8255135827) (lf 1107974029086474262) (lf 8255135827) (lf 8255135827)) (node (lf 140204310257855) (lf 7748524301755060109326) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 7379454317793297612932) (lf 3309863) (lf 9224254824853300346902) (lf 7379454317793297612932)) (node (lf 8560118009301034123428) (lf 7896125281440327368728) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147973) (lf 9150566945342316298294) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990885) (lf 1157562559697469558) (lf 1990885) (lf 1990885))) (node (node (lf 79724190736521) (lf 3440993) (lf 9224254833649393369126) (lf 79724190736521)) (node (lf 11879686289) (lf 7822257242551085383708) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 9372063014101892137072) (lf 7583965261) (lf 7583965261)) (node (lf 16174932143) (lf 9076743914961557405704) (lf 16174932143) (lf 16174932143))) (node (node (lf 32437673631771) (lf 878301993499017246) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 8043735266125826129950) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215052822) (lf 738668412871671822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315186392) (lf 9224317869750525509644) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 270365) (lf 7600896307069098344464) (lf 270365) (lf 270365)) (node (lf 96718788214909369626001440) (lf 8043708252224643252268) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 1157552657918656538) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 1044917583901540372) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 106662426886276) (lf 3211535) (lf 945847186716147732) (lf 106662426886276)) (node (lf 1026919682631049348) (lf 8043483061248158040088) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1613893) (lf 9372080992216517935150) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 1157560355171254308) (lf 6376087631) (lf 6376087631))) (node (node (lf 95117487743109) (lf 3506491) (lf 7748380193164053757978) (lf 95117487743109)) (node (lf 11611185293) (lf 7600770212876601507868) (lf 11611185293) (lf 11611185293)) (node (lf 7181393997) (lf 9371909862027747311674) (lf 7181393997) (lf 7181393997)) (node (lf 16577781927) (lf 9224011622776840503304) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 3539313) (lf 9224480030123436720196) (lf 1237015)) (node (lf 103366442524836) (lf 9372080982320913285148) (lf 103366442524836) (lf 103366442524836)) (node (lf 120410953392339) (lf 693629118063001608) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 891789696731086860) (lf 16577880275) (lf 16577880275))) (node (node (lf 981886983952629915) (lf 7526956208386795044880) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124085) (lf 9150395800859894513704) (lf 4094124085) (lf 4094124085)) (node (lf 9076770979996205891734) (lf 91270269943828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204713140411) (lf 9076473702282449567758) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 13355901063) (lf 3293463) (lf 1108013059601661972) (lf 13355901063)) (node (lf 1384489) (lf 9297915701458217795608) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 9150539922645040398388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14966972575) (lf 1157562554328760358) (lf 14966972575) (lf 14966972575))) (node (node (lf 43433863553039) (lf 3162439) (lf 9076843004048964386842) (lf 43433863553039)) (node (lf 11879702671) (lf 7379472334386467536924) (lf 11879702671) (lf 11879702671)) (node (lf 12249052440094493409292) (lf 9298140907827865796680) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803241) (lf 9224047651573859532808) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118208171532423) (lf 3187075) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 6862999530218191224862) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995624981) (lf 1157503178955145228) (lf 51132995624981) (lf 51132995624981)) (node (lf 1684415537923154006) (lf 7305604284502109274124) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 846764701413228684) (lf 7526983229984559317008) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16980091053) (lf 7600959370658021179432) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 1157515274254319638) (lf 16711885013) (lf 16711885013)) (node (lf 16980599005) (lf 9224110705267177717774) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 110512261111943) (lf 3408159) (lf 9076536757075279380502) (lf 110512261111943)) (node (lf 128104447402149) (lf 7896026202248525037592) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 8855337975369133785142) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 1126008769299300422) (lf 1810649) (lf 1810649))) (node (node (lf 927837190414786694) (lf 3359055) (lf 9076689887159191650340) (lf 927837190414786694)) (node (lf 3288719377) (lf 9297969746852769595420) (lf 3288719377) (lf 3288719377)) (node (lf 14027448519) (lf 9372081009808703979598) (lf 14027448519) (lf 14027448519)) (node (lf 16980418733) (lf 7231871349203642138632) (lf 16980418733) (lf 16980418733))) (node (node (lf 84628054252200188107210760) (lf 3473791) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825639465) (lf 7822257243650597011486) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 1044912088021794828) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968232630) (lf 9076545758776975998988) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 87421577519247) (lf 7600869285471334072336) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325175) (lf 9372026945722454507560) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139091) (lf 738678859909857306) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 8560235084195285319694) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1812045835) (lf 3391789) (lf 9224263832052555104278) (lf 1812045835)) (node (lf 8560118009301034107016) (lf 8043735262827291246616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906183) (lf 9372080996614564446262) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990851) (lf 6051162634893771505672) (lf 1990851) (lf 1990851))) (node (node (lf 97316510998665) (lf 3539297) (lf 9224263840848648126502) (lf 97316510998665)) (node (lf 16174686353) (lf 9297996768450533867548) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 88520082333708) (lf 7583965201) (lf 7583965201)) (node (lf 17114456239) (lf 9224479997138087886856) (lf 17114456239) (lf 17114456239))) (node (node (lf 50031738724379) (lf 963877534721294388) (lf 50031738724379) (lf 50031738724379)) (node (lf 9150418326558640242840) (lf 9150566932148176764958) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804250415303) (lf 882794047180668942) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 693632409685622798) (lf 2056315) (lf 2056315))) (node (node (lf 1319069) (lf 7896107262643771342864) (lf 1319069) (lf 1319069)) (node (lf 1564833) (lf 9298276000423524368428) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 1157560354500165658) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 747682203089190932) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 11074117765) (lf 3440913) (lf 891820483057057812) (lf 11074117765)) (node (lf 161631296618535) (lf 6862900447727854010392) (lf 161631296618535) (lf 161631296618535)) (node (lf 178126521434181) (lf 9150404814656219037748) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604055) (lf 1157532867514368038) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479093893) (lf 3408193) (lf 7305793443383040573466) (lf 112710479093893)) (node (lf 1417357) (lf 9150296715071022415900) (lf 1417357) (lf 1417357)) (node (lf 6107553803) (lf 9371927876426256826426) (lf 6107553803) (lf 6107553803)) (node (lf 66528037642281) (lf 747672307484491784) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 47832447049751) (lf 3342709) (lf 9076843028238220197958) (lf 47832447049751)) (node (lf 103366442524836) (lf 6862945487022662680606) (lf 103366442524836) (lf 103366442524836)) (node (lf 133604958691475) (lf 747686057956655112) (lf 133604958691475) (lf 133604958691475)) (node (lf 8389599285) (lf 1125976880844013580) (lf 8389599285) (lf 8389599285))) (node (node (lf 15944730714125) (lf 5829873768000938803216) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074925) (lf 7600878305864728363048) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 141300532297748) (lf 5973401673) (lf 5973401673)) (node (lf 140204578857147) (lf 7231817309306648477710) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 22541666230281) (lf 3473689) (lf 6125012669280108625942) (lf 22541666230281)) (node (lf 57727649128487) (lf 8043564126041450856472) (lf 57727649128487) (lf 57727649128487)) (node (lf 1468220762757857351) (lf 8855419039062914973748) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778321) (lf 1044942876494856260) (lf 778321) (lf 778321))) (node (node (lf 43433863667727) (lf 3342663) (lf 7305658340891777351716) (lf 43433863667727)) (node (lf 11745419407) (lf 6641611578635998052380) (lf 11745419407) (lf 11745419407)) (node (lf 14832738501) (lf 9298276015816687157320) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052579048063144) (lf 7305604282303086018568) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7895918115861830975622) (lf 3309947) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322663) (lf 7896017198347805163550) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385285) (lf 725164211797442572) (lf 5973385285) (lf 5973385285)) (node (lf 140204444672243) (lf 9224065668171392303116) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1302559) (lf 6715371526736136437776) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 9371846801737359360040) (lf 8523341883) (lf 8523341883)) (node (lf 16711884953) (lf 891801246972297238) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634616894) (lf 8560036925811680657422) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110512261111941) (lf 3178789) (lf 7748380190965030502422) (lf 110512261111941)) (node (lf 128105521160359) (lf 7600896311467144855576) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 8043708257722201391158) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 1108000967859552338) (lf 1777873) (lf 1777873))) (node (node (lf 9346855575561) (lf 3277139) (lf 9224317882944665042980) (lf 9346855575561)) (node (lf 3288670225) (lf 7896026204447548293148) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 9150666042126304673878) (lf 122609439662223) (lf 122609439662223)) (node (lf 138554573095084) (lf 9076545756577952743432) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 119309428007049) (lf 954870333050617872) (lf 119309428007049) (lf 119309428007049)) (node (lf 8120639529) (lf 9150422816960100646942) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470487) (lf 1125988426924900364) (lf 52232641470487) (lf 52232641470487)) (node (lf 2039929) (lf 8560172032700990390284) (lf 2039929) (lf 2039929))) (node (node (lf 122606218043535) (lf 8855247882485865283600) (lf 122606218043535) (lf 122606218043535)) (node (lf 9371806279240076607646) (lf 7822230229749414133804) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066907) (lf 1157516374034399258) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105597) (lf 9224416950041839468558) (lf 2105597) (lf 2105597)))) (node (node (node (lf 221195) (lf 3457327) (lf 9076843001849941131286) (lf 221195)) (node (lf 1425580) (lf 9371927857734559154200) (lf 1425580) (lf 1425580)) (node (lf 114912455598217) (lf 9298059835337991585850) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 9076428662987640897544) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403111059) (lf 3260771) (lf 9076843010646034153510) (lf 10403111059)) (node (lf 20535754804) (lf 7822338307344378200092) (lf 20535754804) (lf 20535754804)) (node (lf 14027448465) (lf 141302814277665) (lf 14027448465) (lf 14027448465)) (node (lf 139654084542638) (lf 6051171644292049518604) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 50031738707979) (lf 981891933365026870) (lf 50031738707979) (lf 50031738707979)) (node (lf 67624059232283) (lf 9372080983420424912926) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804653068499) (lf 945833995731091470) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732002907) (lf 891790796242714638) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 29140078370853) (lf 9150503874056812068880) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548449) (lf 9150404811357684154414) (lf 1548449) (lf 1548449)) (node (lf 6241755165) (lf 882795691481792545) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 1044919782924828692) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 9597689991) (lf 3178773) (lf 1126007667169984532) (lf 9597689991)) (node (lf 96218610196615) (lf 7895918115857467949080) (lf 96218610196615) (lf 96218610196615)) (node (lf 112713432342661) (lf 7822320306140008218676) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070935) (lf 945847192018108454) (lf 14967070935) (lf 14967070935))) (node (node (lf 918828892453732493) (lf 3522881) (lf 9224254827052323602458) (lf 918828892453732493)) (node (lf 11611185293) (lf 6715371533333206204444) (lf 11611185293) (lf 11611185293)) (node (lf 1486237360290627594) (lf 9372062984415078187066) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 1621357445551554600) (lf 1107960283042840584) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 10256777044239291973655) (lf 3309943) (lf 9224416987425234813010) (lf 10256777044239291973655)) (node (lf 4228309031) (lf 6715389548831227346974) (lf 4228309031) (lf 4228309031)) (node (lf 8929206034056162730178) (lf 945844441561317384) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 204517485248564) (lf 7305586270103599759372) (lf 204517485248564) (lf 204517485248564))) (node (node (lf 51131384569877) (lf 7379400270195359711248) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 7379535391378320605224) (lf 8389107741) (lf 8389107741)) (node (lf 8120901705) (lf 141302814277652) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663513274) (lf 9076491716680959082510) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 1188972293469110281) (lf 3277083) (lf 8559982887014198624278) (lf 1188972293469110281)) (node (lf 57727649128485) (lf 7822230218754297856024) (lf 57727649128485) (lf 57727649128485)) (node (lf 118211393167559) (lf 9298276004821570879540) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 1126007669787672644) (lf 1056857) (lf 1056857))) (node (node (lf 9961593105864873598986) (lf 3539273) (lf 9224119724561060380708) (lf 9961593105864873598986)) (node (lf 1433743) (lf 6715425576528734748700) (lf 1433743) (lf 1433743)) (node (lf 990906280989720716) (lf 8043735291414593568844) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9150666052578913616040) (lf 9224065665972369047560) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107989974287310998) (lf 7527091324072197799966) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311307530437) (lf 747686058225090572) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672215) (lf 7748371178268217606156) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 34636696870927) (lf 8043537100045640073232) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 9298086847040151207976) (lf 8523341871) (lf 8523341871)) (node (lf 8255152219) (lf 1157540563022135318) (lf 8255152219) (lf 8255152219)) (node (lf 17114816735) (lf 7748515294555805351950) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 110512261243017) (lf 3326245) (lf 7305793441184017317910) (lf 110512261243017)) (node (lf 128105521160357) (lf 7896107267041817853976) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877768) (lf 8043744286519220420662) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 1157560359734657128) (lf 1712289) (lf 1712289))) (node (node (lf 82208726765350394861289480) (lf 3424599) (lf 7305793449980110340134) (lf 82208726765350394861289480)) (node (lf 11879702697) (lf 9297978754052024352796) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 9298276025712291807322) (lf 5436465229) (lf 5436465229)) (node (lf 17114734823) (lf 9224254817156718952456) (lf 17114734823) (lf 17114734823))) (node (node (lf 7969822190145161576584) (lf 878301993364799516) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 7600977379558972555294) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907527) (lf 725162012908371982) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955258445145505848) (lf 8560181039900245147660) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191210140627843104910) (lf 7896026197850478526480) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 499769) (lf 8043618180232095678508) (lf 499769) (lf 499769)) (node (lf 9224371956933029675162) (lf 1157533966220705818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 747680004065902612) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42333143932939) (lf 3227955) (lf 7231862351899992031258) (lf 42333143932939)) (node (lf 26941055082509) (lf 6198817663272125448220) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 8043708259921224646714) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908967) (lf 5682236760618164142088) (lf 1908967) (lf 1908967))) (node (node (lf 29139004497941) (lf 3309929) (lf 8560181070686570725444) (lf 29139004497941)) (node (lf 4094074917) (lf 8043735265026314502172) (lf 4094074917) (lf 4094074917)) (node (lf 14027399313) (lf 1157502079175065608) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161131920359472) (lf 7748272099076415275020) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10404369013426501148682) (lf 954876383787122766) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8254873627) (lf 8855220874082240544808) (lf 8254873627) (lf 8254873627)) (node (lf 135804116164759) (lf 1157560353694859278) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827243630651) (lf 1125977980355641358) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 160532187676709) (lf 9150548910053085855760) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105529) (lf 9150485876150976970798) (lf 2105529) (lf 2105529)) (node (lf 16980353243) (lf 891802896977936420) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 882795691481792532) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p43674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc326d1cda30eb2367a92ad1d71245494e20a88a38cc6228c928c92f11e1493e329840507f206d2926c3f907e21f9c1c648b18e2222c2925c0750941235e28687e98002235c48187e8a4931a1c37852478fb61f5c3ea86f10cd61e7a922c6890899490e0e7818ca48321843fec92f0ff948fe8ce821a91631f5c3ea879d0bb21f9a434c869116210ea91ec323230d48ee2be844ca47300bc226523781f6003a91ac30b03fd48c691892338fb61f5c36a52318fb61f5433286f0a45f1abc3b6522d85ca08041324ab5a45a0e541c88ab4a45b2ab41ce8aee8b331f442cc860d0c851136205844ca43b13e490e522b8faa1bca914c4f3001e1d4c204847ea44f0fc432581dea44b0604007522383de06ca910c40d0b15487e0f783a50786101a90ec41b08fd486e2d68546a42b10243109215241d087e10f82649a8735046a18406a4331c3419f52178836180c25f52158bf617f421852139b1a362c2034897912e0f9a907c4f3241e1982908c409085d481e90383e6a41f119426e47538816110c007474f8e9e19ac3a9520d8646404a905c7fb11dd464e10e833a9057464c41547f58fea24928f5d1eb034123ae44b886f927e21ba3fcc7f911d6190a466c39d1199482632384dc8067110c01948cd8bea0a14257887311da2332903c895240b252c4a45203926220aa900c5c921ad47fe1368031090947f60bf88d5107b246c41e4dfb9bf637e420351fb8cea10ba8fcc6b30ed947de17283a9040234ee69e8d3b080d47d63868670a3e708048f8c3a9061d47be339867082b307c40ac51ed8836121a8f5c84b07ce1fe444e51e99b1e364420351e783da07c450851e58f821bca8dcd1b9105507660f683c703b1218e8dc8862a3c746dc46a51e18d1219c28efc6870ce147763de86870ea922264a58888888b102c22251db8f9a1eea8ecc7cf0bf20f9c0d4889723af24fc42251d587ce2424485889a9267246c49951d38812119c22251d1851e026246ec94b11b9233e4a588cea39f467410b48f391e6198a8c5c865105b240c41647798cba1014201809301e11dc63eb87d50ee21de43bf878319c52e963ed87d9174e2e7c34a8ba48efb1c3c8c547718fae1f543b88c970eee32823b8c77d0ee232526d5cdab087122d647188b4a39b45b443051cb8982455a8cdc1b702fd335e3ed87d919ad1fce3f98868a32b21a421e88b18fe622da3f3c2110fae1f54329864b0fce1c34343879d231617723f1c7e30fd722c421e47e78fb61f5c3ea87e70cca199c379879f05460dc48bf87ea901f24c440747eb87e21f543ed87e70cca1bcc15f821107fe0cf46f78d7f00e6192c1f8840503be1f5c3ea86670f3e0dc43ce85b90fb6199437982a30de2461c8ca91cb1cb21fac8cd51cb8cba192c07c84dd239315f4017813e8fcf1f6c3eb87d50fce1bc437b866b238f46243cf51c38026082a8c3d18704351f9e3ed87d70faa1f9c3d0879d0cd61bcc8c4c2710dad45fe192917f22e5377e3ed87d90d6a1adc227822f0872376e10b8dab916a238c4334d11a2e6220644087eb8fd623163f480008fcf16e4260821107e20ffc19e87db0fae1f5432e86530c96177420687110f3e0dc433886890cfe13746888e4d1bbe01dc8b9887f0fce23148e34d118ca6192c2ee840d231237bc6f38325230a10f421c856308aa116c6d58ddb238634428e2c015001d46168c288b0a31316e43ed87d7238a397c03b9189087222c43f188c3238f127c25386d4a3131034227845508b638f46948015003e462421751c5a2e60c9443e887f0fc61f9c43188b1107a086421e84390a9e158c6358dc300ee03e4013817f036e04fa635c7db0fb21a6434d8c6a99af1a6434d8cd6a387005400f80f9001d47062ac91bf887a46f628691bb916246e649888d2a36f246c46251b588321f7e45187df0fbb1f74000485f8fe6217a8d9d14911a144f6037913ca3431f6c3eb91a0a27f000489f81fe903f24bc40f51b180de065c0be51af864a46b62ac9198a357008400751a985f2465c28551a791c6236247bc8f70cc54696331850b11ef23dc8d1c90311ad468614886d6a33f119c35a519d8cc6218c49888f2a337220446b850b22ce14c4707867d1c79466628682fb232f23644718882a32b0c948ba5193926221f28c8c2350431463e19291618cc6458417d518d8032003a8c5c7d90faa0ffc1f8874b0e9a15fc19d51898a2a003a8c3c863230b1f8c43e82faa307065c086518185ea45fe10d917da25621f28bdc2f722f321f48bbc7e310c608628bac3231b9545ce19282faa2e323dc331516f90f645b64978856a2d7459c8b4d1610cc5459e18282f8900b24bc402512da25a23128b2c30722c7198c17c916191ee457e48188808fcb246c3f2515d809603ca8adc0e7003e033a606c72d181945663958ccca2af44bc25248c791c6231a8aacdfb046a38e28a9c4a322a323143f3914f8fca0002897d12f1189453689888c2a29723048a4c92f1145451e3ec87d50af61d2a8a2c21b226b44d443147ef8cc623e43f6c7ef0fda00028a1c027001d4506000913f90ae24bc3ee513d832e023289dc01f001d44e621e9137916244d63f187e18fc20002899c8f3226324c4458512f8fce23d647a8662a25b246c47a512b9262218a894c7db0faa0ae4379512789d60b6434c86fea24b100c1ff821d04cd) (q (ReplayFast.packedGroup 6 0x1e461e87d50fae1f64675804b0d2a32ec34b8bd500be29f429d886d8fae1f541ff83f9062e36341828c408a771f5c3ea84050ca60ffc1fc81b5062e138658780ff1881012e02584e108f61f543eb853b11762f5229dc22f0fb61f6433f86730d6d13ae3eb87db04fa1b6a270c04b00b230f43eb87d50f96197432584eb0dfe138429d44eb8096016401a87d70faa1f6467583ff07f22424487890b114221b42758a7d00be2f541ab824703ea20ee6cf831706163102275c837125233dc72487d70faa1f6467587cb0cb2192c1ac85a30ebe053c3928563021e4afa02ccc3d0fae1f5416c82db17aa0174500404b806a1f5c3ea87d919d630f43e58cbb09d6167c0258a7d1076367c4928461117a23b448686ff224e0b6c5ea8059140124963eb87d50cb2194c207853d259120ee3ec87db0d7a098433f821f8d6a19d4265404b8096043c3eb87d50fb233ac65d859f187a13ac01a87db03d20d640a7883b114222fc230840f043e1af445dc26109971f5c3ea87d919d6196432983ff07f20c5c2a68c410e32334210fc7d70faa1f6467587cb06b232ec2cf80350096043c0f4814f187a13ac41d88a1117e117c477865d0c9635ec10f8643099614ee26e8cce843f30f43eb87d5197613ac01a87d919d6167c08781e906b2053c41d88a1117e118420786590ca614e4964404b8fae1f5465d8035080a192c1f881e116ee4a6453e821f1af6012c6e1421f8faa1f5c94c8a7d197600d43ed87d90d7a098429d87d70faa0ffc1fc8317043e310229dc7d50fae4a6453e864b07e210140f08b77197600d46d7804b1ad1087e3eb87d50c960fc420281e116ee0c2c6c38d5d0097071c29d40478fae1f543ec8ceb187a1f2c20286590c960fc48ff8cbb09d61a542cf821f006a009401081e116ee012c6bd8e491b86071c29d8a7d008e01345008bd505b60d5c37f8909121624a4963875e8a7707943eb87d50fb233ac2cf8c3d0d2a13ac3e586590ca6192c1ac811319b21644392875f124a24a44958927121623b447388bb1072190c23081510a76103c964c54d19a1012e3eb87d50c960fc4202821f004207845bb81e5004a00d461e87d919d647fc65d869509d61f6c3e5804b0d7a280402682db14fa1bfc3eb87d50fb233ac1ac859f187a1a5427587cb0cb2192c484890d121623b44948837117a1d7c0a7845f258f1c942b192be843f30f43eb87d50fb233ac8ff8cbb0d2a101432e865908060ffc0798a01258e00bc0af8a7d0072087c69252c7987a1f5c3ea87d919d647fc65d86950cba192c9638d7b1c9213742638ccea58f47fc10fc7db0fb2087c35e51ff8cba192c8ff844309b947fe3ea87d70fb6197432c8ccf258e47fc0178485253719fc37851ff8fae1f5466792c722ba280420286590c960ffc1f8815f03c229f45bb80ad1a0600dc5ea91ff0d464a6a963cc3d09c21f543eb915d14020b6c0f587d919d61f2c202864b07e200d4010804f03c22f545bb8697015a1bfc07192c5921a4b0e476881aa2bb101432e840322b9012e3ed87d9080a197420180f30096012435e52c185b613bc07052bf8b22336295ec7d90faa1a043a54b098fae1f541ff83f1161149f693e8bd4a57700440074b09867e2c2463752b98d0219c295bc6a30ce132d665a8cbaa56b15f409b52b38fb61f5c36d528788160054234842c96131f5c3ea928716123362425c8ed10954ab63ed87d90d061ada64bc46900cd2c2608a8dca95e30fe41f8838c9537325c5848af102ea2a6a64bd2ad16b605a464b52b19aa2379c0cb8d9ea3ab1f5c3ea87a08e03475438052af88d201925d5cc3d0fb21f5464f869717554ab60b7816716e54aa601c92a8a557389c1928e5ea553079c0a8884503494a9e2878544a54b19f42174bcf83d217e407f8bcea547379c3ac8deea51f07a49474ce987ce053c44c8835924e20d2673c89907cd30f61ff83f906221f6c3ea8c3d0fae1f543ed8ce90fb21c5c67352a18cea1ad294fc311041d23ae47583e6a53b1f6c3ea86890de548ae3ed922a843f1f6c3ec87d508060ffc33f86b50cee087c379529b8fb624b63ea86f0910f07a40a880e50ff720d44938816865b24b419687fb110d4a6620283ff0cb2057294bc92b251323b441c4cb58d324a225e7c39f03512ede3ed87d5176e1a545e74bb78fb61f545db8cb4a4fb1a5c93e52958c8603843fb88e8a527190c948c835124e239a3fbc7f7103121364a5884ca51f054442281a8a51b21f448cc93112314a2e8cb82f6979f1a6c5e74bb78d2e2eda944c03b1a494a1e3ec87d70faa33ac3958cd8a2eb45d47155285805a003a941c47b08594a0692d81fca4ff1fec40e527d806e3492899d1330cc547fe32e865908060ffc02791fea4f71f5c3ea83251cce1e7c93cc38b0fcd49de4518418a4eb23c4331512d8cc644b4250527381f6151a938d25b03f52116422893f106549be3fb89088d7f0ffc1fc83168d7b1afc33286bca4db100c1ff826704da49ae009913aa4d31184207854ca4cf1fec436526581ee003a931c26d24c300c43488c6d857208b262ed149115d30663ea87d918da1f5c63786590ca6306433c87150a9a317292fc2db09de1c02491c923127b24fc49e4c198fae1f543ec8c6d18de0ffc1fc87171832468418b525d915a217c0ff525b90ba22ae47188aaa4b31fec41d52578402) (ReplayFast.packedGroup 6 0x189c27986608a2f009c06544eb83ce0e4c0b781a489cf079c1cd8081035113861ac85a30c864a440a6442f8b5605720cfc02724c9028e386879e808f1f5c3ea8659008e194c2a680a2808f011c3eb87d50fb233ac202865d0cb2194c20183ff07f2005400c801b036a03d418b8161161e28046208a7d01fe341c38c803919a2108465d40478fae1f544c383ff07f2067c00783110a76011a02cc8690431011e3ea87d7080a0ffc02380270cb2007c0af8a7d0052016426586930fb233ac32583f1067631bc217811519b2162c2c886810ef910be2d1835903d21f2c0a68db310720c94476892b0ebd067e02c87d70faa1f6467584050cb20ffc1fc819f08f6058453e88bb0cb2194c2a385170a2203e495e8b08833f016433a87d70faa261c3ed87d9080a196432983ff085e1ad42a386810a2203e4584815d14f901663ea87d700b2028e66887d9014633aa02cc59f033e011c05287d70faa1f646758987187a197432c86530d2a1a5c65d8bd5090a106c210804f00ba00d402c8cc3001e280427381eb01c6207445088ef0a8e144428a8cd919c617a42cc445f8cf210ba0cfcc3d0fae1f543ec8ceb033e32ec34a80470056261c32c865308be006c33e92a5001e49cc61e87d70faa1f646758cbb0d2a011c015898707fe0fe41f884e1249a0e347138691056e112c338822d025a4862270cde7008e1f5c3ea8ca106fe398c3f38e2703670adc13d419f808e00ac3eb87d5130e11a4275801b001e1f5c3ea84050cb2194c1ff83f9036603dc07d815d10360c442a3819f14f906ce3eb87d5080a196432983ff07f2058440d81b30622138453e459f8fae1f541ff83f91b3e0c4429dc307188113ae3eb87d50fb233ac61e840307fe09bc5ea869708bd132e3ed87d90d06087e23392a080971a3429d4047808e012c10f84eb08ce132a275c21f008e012c3eb87d50fb233ac61e86590ca6100c1ff83f9062e117c620869717aa09bc234805f10da153453e810319a1087e02387d70faa1f646758c3d19761a5410f845f9c161f5c3ea83ff07f220ea10fc7d90096011c3ed8683043d025e33d91a0808f012c3eb87d5130e101432e840307fe0fe40238a0101e603c4009881909d619f42168093253d011e025809710321f5c3ea83f90ca6101404b801308be06d45878c3d01aa011c3ec8ceb130e19641ff8cbb00c6019434a815d04c24994958445f806a30f427782db03d6012c21987d70faa1f64675807901ca207445088bf121232ec34a859f08bd2426025881988d213ae3eb87d50fb233ac32c86530a9a3344051c3ff07f2206204bc04b0fae1f543ec8ceb0cb2194c1ff83f9012e01e400b84eb1976028c40d84670a9a22ee66888198e32206240dc7d70faa1f6467586590ca60ffc1fc8da30d1a0c44620871919a2151c29dc70f228d028e3eb87d500f213ac65d840507fe19640b08a7d01aa012c02387d919d630f4329853b161e0404668854d08ce028c93e44eb8faa1f5c20283ff0cb2058453e87d919d630f401c881b124a341a04bc7d50fae10141ff865902c229f40fa804b187a194c1fc81b509d62c3c08080ff19a231042a6867d012e02040418bf11986080420d8bd5255a32d204bc40f0fae1f543ec8ceb187a0ffc1f88cff103600dc65d8bd5083647dc959404b8fae1f54202865d0cb2194c20183ff07f2012c0798a01012e05840da8a7d161e13ac07f881986223102275cd331a0e035c6ae4097808e1f5c3ea8987080a192c1f8809716ee07840ef84eb24c9025e3eb87d5012e2c3c03c865d0806101402580f314021f646758c3d0cb20ffc0b08a7d09d62064207881b1976121433a88bb006e2f5435180a31aba365c05580ad1bbe44a46c848bb80961f543eb865d080610140798a01012e2c3c40c8659187a1f64675807907fe058453e840f103632ec242867509d61f6c6818d07015602b40518c0f199e1bb435b481b8b4613bc16d81eb0d2a00e40728461103a228445f48198faa1f5c20283ff0cb2058453e865d0ca611fc2a68cbb19a200e40808d0689d7006400b84ca812f011c3eb87d5130e20640078097012a13ac5f848198fae1f5440c8cbb0cba100c202804b01e6280402380050fae1f544c384050cb2194c32583ff07f205840d98a7d24ca03ec0c180390a8e162c6718d2119a2141466c4819808e012c32c865d08fe006429d84850faa1f5c201840501e628044c386530c960ffc1fc83f102c2341c0d98a7d006e49945ea81e11b0e1a8c9158b770222464c637453b8fae1f544c384050cb2194c1ff83f902c206cc53e800f01f6486c188819f99a2040c620404b808e1f5c3ea87d919d6261c61e84050cba1964329864b07f20fc401a804b0d261a5434b8cbb17aa016423e805f00ba015c53e8a0103d20d642d184ef0a760394443881b103a206447688a1121622744778837029e043c0f08b77022633642c5819f014648dc0d940a38fae1f541ff83f9161e040407f8cd11882106c18b82010145067e3eb87d50c960fc4202810f03c22ddc3e5865307f234bc0da81c5038e2c3c1f3819f0c8514ee3ea87d7187a1f64675804b0d2a32ec34b8bd500ba280402f8a7d00b200d4202865307f201e429d88bb036a2c3c04080ff17e2080462048bb987a13bc3eb87d50fb233ac53e85a306b207a43e58151107223b448686fc8a77))) (q (ReplayFast.packedGroup 6 0x1f64202865d0cb2192c23e8485002a2c44643800f0b222f4c0f0915d077630643938c5b16fb2d1c05689e29623196416880a507e2252c344867f0cba11f4242801507fe1bb40af840507f2002407c80fb02ba0e3403082790ef248c253ec7590e6510d63ed843514fa1a6c34b8ca294fb1f6c3ec8cc90d323292500c72718b5252e34482d1014a1f6c3ea865d0c9631924a4c87d22e524d621e891d8e6622cc484c9031239236648189348f77101432583f103be03dc0f0415f8d12057a3b8c3251735057e345868702bd10d63ed87d9175d0eee3ed87d91779057e33f83f107fe0cf433587d70faa1f2c6428bb702be301c50088d904f61e7c3768a7d0ee203dc6438c8d17fa2e6c5e1872d0c2e0eec67c8e4d0f760c6c4a4894b112a242421a8b1106ea1dd41f382d917692c463ec8bf7174924265e187d90fae2efc3ba8ba10d2e320a3b8c7d50cd61f5c3cf8a7d05a2280460383f107fe0cf4329864b0bbe24943b88909045e473a53ece511706399a484cc5117961cb47268def06fe131c48448d982be280493c88d894032ecc71548d98cfe057c6038bb7021e32141f883ff067a19943ed87d70f960fe41c6816301ee321c6468bfd17361cb430b83bb19f2399c3dd895111da21540e491890fb22dfc5be8b81030e2c420afcbb7190a19fc1f883ff067a196432585890ca6057c37688d9248e2eec7138e2f1402177c07b8c87191a29f25ddc6590c9616241f883ff067a32140af86ed0cfe2edc46c92470fae2fd407b8c87191a2ff453e8bff1cc64aac5dd4bf587e20ffc19e82d1014a19ac20286530c96177c9138a0124f62fd246cc66b0fae1f54647879d071616e49268e230a1a236447188831811323e1b883f907e20e3407b8c8717fe3236336840307fe099c13680132355321e336865d0cb211f42428c05802a46aa0afc67f0fb61f540af86f71c9a38ac72f84c118092ede64283f107fe0cf432c864b0b120b44052840517a607845db8bf585a20294202865d08062fd45a186ed18aa02b44ef80f1190e322e14b8278990f2fd43eb87db0cca4622642c2d1014a1f6c3ea865d0c960a8c632c4dd0ded301e7248e5f0ab239525ffc3f107fe0cf432c864b0b121f5c5fe8a7d1cc64aac5ff877318c930163ed87d9180a301c21e86971bb52ece70d85591c4529f63ec8a7d17652e0e2ac8e5c94fb1f645c18cd714f90b4634582d097672e0c6568697176531ce0ff88578cc6494442b42d18d120b42604c37118112f2e3ec87d5187a338434b8bca98d7194c32585e118c303ec2ed4925924a011c3eb8c19124a1dd46344c51808e249419285cd1bdd24ae3ed87d7187a33743ba8c9085a319ac3eb87d505a21e7c1c587e71ada1a1c4954c0985f20c1c6c8492b8faa19ac3eb879f07161f9c6eb8c510cfe38ac1f883ff067a386c33687db0faa389c936892b057e1bdc5fe8b9b09821cb46044c518faa19ac3eb879f07161f9c3ce867f1c560fc41ff833d1c361f64329864b1c4e177407c851b17a636cc2b1875918c52efe5df8699194d2df63ec8b7c989f006c1054b7d96fa2e045bf4c47a32a086a620cdab043528063eb87d51402011c64787731919303e497885703f5302e89588a4981301dc89c4a018fae1f545008c8a85a31a1c1684b7f8fb61f645bf4bf78d2e31d25e2c02717ed1fae7338e2b1bde0dfc8c342d187e20ffc19e8c0f0fb61f5432c864b07f219fc15f86f704f613041b8838d02c61fac07b8189030a03ec2c88bd318320b445dbcbb7181639325dbcc09176d0b465fa8c611686317c1df82d103ca184c0e582ab10aa23b443c47eb87e20ffc19e866d24da24ac5e28bd31736389c72f8dc322e621f44988e490ac61faa607c6871b0635b46bf83250fb61f5432e864b09ba1bdc36082a3247d30361519186981739142ae8db8981315642b18dbe97071f6c5c14bd397a636cc193917497ff392472f92ab235a39525fecb7716112f0e5bb87db0fb2261c3ba8ba519321a6c63949878fb61f643eb8986976f39642ad8dca97072f0c66b8caa96ef1f643ea8c3d176e2ddc34c8cb897031a5c34c8bfe96fb1f5c3ea8b8317021dcc5be4b7f98162dfc34d8bfc978b073c0138bc50a2d2fde07b81cf027d2fc607b81cf03252f5647b850c97371f6c3ec8b9b18d6313c34b8c5097a70c948ba4b9b8fb61f645cd8b9d0d2a2e525e6d19d04312f16336800f080a19641ff813500a205825decc6117321a5c6314bbb8eea31925d7cbbb177a1a545d74b778fb21f545db8bd282bf1f643ea815f16ee1ca43938bf496ef1f543ec815f18321cac6044b0f804e073c0694b0987fe0fc419e92ab183129f634a8bc49403334c3ba8cd491f723ec33149c98026003a4c3cce5179a1a6c659492b8cda197432c847d090a24a600f91c4924b1f5c60c8c450ee6311a023c7810ef6011a484c7d70faa31fc6438773190920463f289b3016e27223f2c0ad015e2caa035c1b9017e00043f2881080d301ac0018068917f079c080835502a122ee01c82d50102221a436c3ad0369120e17380f082bf2fdc6068c06809b01340af44818902195c241483b89f217f433046ff8fa61bfa094c1f10252078241cc6050f6520763eb83670ed106d60f781b481830304912481b873e1eb240cc70d25711df600a86752505167e33c842c8b3319e4218453b8b4e) (q (ReplayFast.packedGroup 6 0x397e3ac87209cab1d6418387209ca332343314e4d885a10c422785291c9310ec722d1bb0a1138ae0a18e23823a20b44624e1b8fda220c17b4def839e145a6f3c35d067d377e17b81030a11376e18382f69b9719f46434dbf89f603ca6dcc78b0ce136ce3df86f09b5f1a2c1598249045136ae3908d9791ce21ea25cc4b90861364626391389b1b113c21d4d8388ae10ea6b4c4c10e6a1ed437c4c8f991e11226aec5310a6a3ffa699c24303f534be11781fa9a0f1294681c54f0982113267fc5c90892112c260854f094a478c4974cf9a36e129267bd1a710b933ae162822899c7113c20a4cd98606332266bc535060e3356945850899a714cc6284cd181ae453c403808a999f0c14664c2f7198745bc0ff4cbb894232d68a5841499670c0c89f4cad91e632ae48c8732994f49bc37e4ca58a6214224a8c7f912a1328e1938a7c994321dc3f84c998cfa006c2184c978eb214d4390493f805e102c49f4c8f89821282646d1a70a11321e00d820e990b128422784a7085931965f8905898b31f8462ad131087531462848c4ba3661062607c71b05f120ae17b882b0239249e2058926981311a40128062980f2214464493f802e4992498c7b50e5d24be2e4850c924f00bc932491b898e10f2489c6fd122349bc472490b8e6a14343da85b90f49240e0f391ea917713b445d445f8812117a270c1e909c123f60f391d8917f167445f48f9802a325a476c015255d206e3e7881a91c71f6491748bd86ba464a450c7d923f11d7e3e8875e834f079c0d341a583ce06920d0c1e70341068e0f381a28353079c0d447b78f9a1eda3dcc7cd0f71037e0f580de81cb07ac07240e183d603820a8c1e902a105360f4814c829707a40a5414f83d2053a3d6c7cf0f591bf63e986fc912322844484875914221d2449c8ed1179215647688548003224c000488591262212418c8931061209e4498826901b224c40648039126200a420c8e3108120be471882e904b238c412480b91c6202a400c8e31001232e48588ca90ef242c43b4871921621c246fc92711bd22e649388b8911724fc44548ef9206244a41fc903107d208e4818822900f246c40348e9926223f23ffc9310ffd239e49789108cc723e4331464391de190a472c8e90c85227647386429137239432143e7913a0f9a3f8c89b07cd00063f88000925b1f6c024892c90db10248c641c983ca07220e5c1e50395038e0f580e2839b07940e641298c5604a204ac09510d920e63eb8838890707cc241442f83e210ba5ffc01b2549167e204859e8b3310242cc4bf783d64b02275c5ed09d52fd63e9925e977f00bc91d4bbd8b5a48725ddc36324592ede27c9216976b005c8e84bb3881247ea5d7c36323e503d60f980f481e707cc079442d881210b2078c1f301e106c60f781b0835f07bc0d741e183da07820eec1ed03b910ae204842a886310242184523881a148a290c40d0a41147e206851e97431f4c8934429881210a2225c40b0895111e20584468893102c2244525881a1492293c40d0a4d05860f8816082b707c40ad415d83e205723b6c7d90ed91dae3ec876a8ed31f643b447678fb21d9a0edc1ed03b5077e0f681de8f931f543e447b38fae1eca3bec4090ef9226694e881290d71a2c8944245848a0f9c44c892710d5227e1f386432416227a478c663181e23c244ac89507cd2e0e1f388a1113d2e0634484d9005611325bfc0e701392c462ac8b1096d70a8c13d4b4386e209f413c4b118b8e46fa584c07522ad293615b8029045928061c5827a93ff1f9c051c38b0fae1f54051481380921f6c3ea865d0c961bc437982bf09b91fae898887c886b44dc21c44058b720b461b8919883f30c140fc415f91c6204a026c56308790126344868b086a057c168866d0fb21964325840307fe0fc433f868704ce09b419e801313fe1fac026840501f632340078bd30b22012460c8b7d0e5a1c9c2638e4c8e5b2d0c05689de880b19fc34389ff0fd6013421a815f0cda19ac32c864b080a32342c8852702be0b44329864b0e5a22c42f044058c961a1c32c815f01f216445e9867f13fe1fac02687db0faa1bdc1f883ff067a100c21a826705a2194c39688b1249a178413c8925080a399a396c4c71c35101660c82d1014a19ac3eb87d5080a1974329864b080609c4147879f01e2178439689251cc51fae21a82d1014a101432583f103c21eec646404d880610d41ff826704da004c1f8833d0cda1f6c3ec84050cb2192c3f58c8d001e2f4c2c8804d009e316c62c8b41149a315462581130d2a370a3f5c3f107fe0cf40af84050cb2192c07c8bd30b2205745a08a4d18aa044c3f58dca93ff0b44052865d0c9613724a5c02513911cb63ec872d0eb22df2396c7290e5a2dac05689fe80d701cc03547eb8fb21f543f5915918311fae393872d18b510d634584348ddb008c8e2443585a2252c376867f0d121fac70d8e27086a252c34387eb1c5619fc713866b0cca1f6c3eb87d5238e2c423f5c2d112961a24343867f0dda0a8c5008e5f1c9a1fac21ac4c708691fae0af88b11c9a1fac168844f190e2f4c2638c408fd7057c07c80fb17a61faa500c2d107e2252c34486870cfe1bb415187d907fe0cf45bf8e4916124aac2638a01188d2dfe1f8868707fe0cf40af88b10ee22c4616880a507e2252c34383ff067a1a2433f86ed0cda) (ReplayFast.packedGroup 6 0x4b9a023c92b008d016e63a876f0d261f6c3eb865d0cb2194c3258813012e016c1a98c8b083a000c35f8487097e015c36a866706ae24ac2ed935d087e24b21abc76f00921964329864b07fe0fc41cb85db0a9a148c2be83568d7f19e420f9232883b1d4c4964397987a1a4c20183ff18ee1a5c1cb846904de011e5d5804717950e5e20587d50cba196432983ff07f2121c012800f00ae0c5c2a681b51b462aa45c9810517810d4e409840b11321f6c3eb865d0cb2194c13886db0dae107424384bf05b3009495d405b812e31d43b78693113201243ed87d70cba196432983ff07e200140048c6b124a09c436d86d7083a1afc24384bf05b20264073805d0f76016c1a980f706af0cfc60c822b17a50d4e3b78af085b3002400288130816194c1fc92252445016e03c80350fb61f643eb87cb0132017402d88fd0ee60d4c5e88c3f17de33945868b7514f60b641cb834f02d20f0407f890286a71f5c5bc8357154e28bc5c885ed07360d4a1abc7db0fae1a5c1ab8c3b14f22c2c1cb85a301fe17b49474b798fb61f5c5bd869717d923f63ed88fd178e2e345f4869716f12f1e3ed87d719ba1a5c5e44b8d873a2fac5528b8d145a17e41a9c353178d2fae34b8357160629cc61b85f9178f168c07f928e91fb1f6c3ec87d719b6337c5e38b6f160a2fac53a8c3905b20f041cd835101fe23f2492c76f18d6025c349889908060ffc645924f124a327c4958ba990d6099a495c7db0fb21f5c49580470ee6326c64e8697175124ae3eb892b195e1a5c5e48775174532be3ec87d719be1dd46494c9f993e31da492c009102601241ff83f10f760adc064833d089a24940958bd2993f1f540c78a9b254531de3ec87d519c2011c64f4c7598ee1a4c3608c751c7a025c3ac88f311d21a8443591551c2d31d636088990fb61f643eb87d507fe0fe404b8caf0eb232dc65c86630eea22ac63a82710db60c3c2538c210e36104a657c7db0fae198c4558415094e12b436d82971aa931de63b881298f3129c2144c778cf222643ed87d718f21b5c1388c7698f319e4205876f113201243ed87d70ca6192c33886d704e231e42ed85130a324844001844a98ef011c3eb87d518ed31e63eb87d518e232c43ba8cae98ef31e43b98c76a6c7452420b5335a66a1bf29b0ce4508791cbe3ac872ea6bf06d40c6535d8cb2194c002854d0a454d6e92e8414a6b3129c20a535791321f6c3eb87d50db61b5413886670f3d475644c87db0fae1f543ce91d50cce46229aac88305f54d4e46c8788a6a301cc3f6534fa5a6105a9a6c02508954d2e14b8276885f0ffc0078067024a10ba9a4c8a3082d4d1e33d8670a68b4b4c35053438b8e14323d5c7ab113d4d0671783251ccd366e298853d1b354cfe191916099a301b4668533d83f645de8bb8858a6770a5c25f5339a26a086299bc803116d4cd6937894ea6670934998c02304514cbe22a9272a65b317421c5273887249cc4574d2588aa494a68cd32d1a4a08d468c532d8466090c713532b8bf61782994c0c926454c9e00d842ca64b00c4116532387a2077a990c05f06d2058298fc5ad0b4a11126b8cd6f1ae2198298ec7110bb203ec292531b8eb21a7298cc44f0d714c5e06980cd05c203d298ac7570e654c4e8d3850c8fd71fac17b4dc3849e4b7c115820d06b60f2c19f4dc19b86370420353118aba38aa987c93d112d4c362ae8508a61714a42dc8524a6130c641155307864a0862982c32b04314c0e2a793018a52148a97fc67f0ce14bf62a785290a3d4bee2ec80fb24f14be61fa83fb06214bde19382faa46f103491b417b918a20fc0bd52f587520b7420352f38d1211226a4cd491a8e101a6f1cde31bc2101a8f2c2c323c94bc63ac86a0a5df0c9410a52ed8a621c8a975c32505ed4ba63ac871ea5cf0bf410652e5864a493610c822f249a083296fc68525bd4b8e22b8ebaa5c3156421d52df849e08a2903d2070f714b761b1826ca5b7340c49752d989f6120a96bc54f0a114b5628492d3889e153c22552d1894e10c2967c54f08794b363328448a3f711ec8fd52cb91561062964d14f24da46dc64752c7899e485a960d14103f54afe2f38418a57b0d843b452b9899e11ac22452b381f23f9a642d27108290d162638c8486830d141f58340990b321421c52b188aa1052957c2a304354ab611d8218a55719d4233842c991f113c64752a586d61da2950c2630ed14a7693d8524a533173c2ea8660a52300642165283a2da47fa93ec52324f7001421852798e22149a074c0e9013149ce8a48414a4a31a14928526d8fbe105292fc4c7116a10f2928c257065e08aa926c2fd05ed491e8af82faa47f1ed439a523b8d0a0acc1298228a46306340f781ad0cc148be29a8508a45b16ac2c6522b864e45d2913c4310a52142a90ec03123b1022e20a808b101b2034456521b802a11a4908521986b2227a90bc4630891482e3418467089147fe11981faa3f700545d951f989e210b28ecc68323b147de195821aa3e721541f3490b9212242a6b4cd6908793236646891ea3d7215444751d988ce112a8e8d1330875471e2538529086146ee2d48768a35b0dc40c551a1860a07fa8c9c4090cea19c28bac30505ed45be227915d8a5248428acc7330d3608628a5c2fd041d451e22a843a92a325443dc513788b610ea894c319045e08aa893c45d1d6d)))) (q (q (ReplayFast.packedGroup 6 0x2e2c0808a9c827b19dc10441398272002409e4c398e1a477a61bc2b9269530c625d9290985f19fc38186f4984317f430185249833028404d82e701e52ff633984bd17df1c0c36c4bed901e480c05f8d0302412fae12b83310455011e02392f497d3011c9184bd3808e4a6241dc047107514ee023853a97a3011c90a4bcb808e487a330c047241d101e0238660862b011c2034313862a0fcc1894bc98022009c0aa8b0a978f156421b4bc3851609da5e0c04704ee08a4116828b06ba101a5dcc7df082d2b3e1b8827a9207240c5b84a479862291c0808ace95df05a45774bab80da1fb25d4c8ab12292e9e391850b174b469c48a4b9b83fe33dc2854b93a502105a5c8c4c108712e3e117820c971b217c2214b7f8a6a0c1c6174b7b8a623142506ca91022228325bcc31916ef153c66b4b75a40a1ee25adcaf916c6059c63e4b2581f617640c64b2195022c940b78b20961b143c2ee4b0b81ce018a578c38b04f12aa61b882f8954f1fdc4244a7b91d2246435091290e6529e6151823b042d28be03a8cf8809312942608049089927fe2b1832b00b126f658a8b99022628924c3cb1b177202b44de494d86460bda496c44f087124ae1b89246924b161c19e4903992a059c58349018afa149a05ec80f017923b62a3842a91871b042e6915291831b048ab48b1846a473a44cc01116fd222e463885c90d745b40fe48138e2e1fd642b81fc8fcf172428547db80ee12923ecd12f09391f5e3fa889c8fab14c420b4779806208aa3b8d1710d7f457c17b46999156105a32ed271082d196615182768ca745b40ff464b8046003a265cb51167a045450b442f8ee62d6a212c0310895100e33183ff80ea1fb21fcc28f002e082a1f8c32719590e5e1e087b881471c943db40978026132a02dc40b0ce1012e38886708093153c2864047902624b426c80490cf21f6c3eb86d704fa1a6425d84a7012e028c20183ff10d6099c02584c1008e113c02d83971ada01d489686c1084a45b48d04397808e113c49684c10096025c43580a308060ffc1338699094e012425d88990cf2016c3ed87d70dae09c413e86bf16ee08d44788ba50d820e541db89010fce058c1c08889111624ec4a687ad0c661ee202dc3ff07e237d469e8071225a1b0470989ff067a1dc470740498d32025c051840307fe21ac133804b1026102c023844f0092197432983f907e212fc02d8dfb08ba34540128011085e112a02dc04b0d32129c4358813125a136444c82a30cba1964329864b072e01d46b88d6d00b621843a94699808e012c04b80a308060ffc43582670d7e113c5bb88990fb61f643eb86db26ae09c44808bc30eea1a6434a8ba6872f21ac49684c1225a1b04212805b1c2e0e5c720442590d6012c49684c111320a8c43088c1093e16e48ea87531c5d016e023804b012e028c20183ff10d6099c35f83f907e245b48a484190a7a1c6c0fe823523d1012e409892d09b213040518d7b00ea109402d804b22591096409892d09b2028c6bd886b1c4e025c20183ff04ce382c03a84c111320a8c3ed87d70cf248cc36b84a70ef21094461912b042e346401288ec80b7028c02d8e38872f22c41cb4753846a085a35fc44f0fb21f5c4c386990d2a2f42265c24d0415028e023844f00921f6c3ec86730d69011e05180470996204a221c30b03f90eee0389152808f24b402380971c16028c33c92330976354403887db0fae1b5c13e84a709821094460916d07751096250849f0d8216e48ea8e62877748d46cf40a38fb61f5c32e8653014619cc36b933b0da9028e0238e3900b610548a4804b24e9016e3ed87d7094e12b436d82971aa1012e3608e6310d60e5c4588e26808f226402487db0fb21f5c3ea865d0ca61a4c02d8813012e012c05191d50776322c21284bf0daa199c3a5874d0a9e44940238e5d1c82356429884ad082a46cc28444258776322c02d80a323aa025c34987db0fae19e436b827d084a011c7098d59060a01c489f4425812e100c1ff8ba88777016c409804b113209c402487d50fb21f6c3eb86d70cce1d2c2a7874d06321b6c33c84a706e2028c8ea82fb110622ac1dd8e351b36104a1ddd19919ae171c6d340a39026012c329864b0bb6028c2ee418384fa333a02dc7db0fae016c3a98503072e19e436b827d0ca6192c8ea85dd07fe025c1fc830f26ae12ec25388130d2622643ec865d08060fc4496886b057e099c19e80f1077623b40c186bf084a2e6c5fe84430e5232dc610871b1951110e6aa8d7f19a234a21ddc3ff07e20cf4221802f17a62e6a0c1c3ff07e20cf4349840304ce0fe4187850308161964325800f11da03dc0c181610b1a2f4c1dd8903199e383a481cc190fb21c9c2ae8add14a6305c07f8d86920309f444c82a3012e21ac7098e2f11fb08d40fd87cba39a085a02dc05b1cce22641518759012e21ac7098e2f046a1a8410b87bb8fe624023a9c05b0ea6025c7098e670eb21a4c3ec840307fe0fc44358e2f2682099c19e823517391d4e34987d908060ffc1fc87531cb21d644098097072e381c1878305184211a4690826f04862e3a3a9c7d50fae1c443ce85d9116210343ea87d70f3a16e402493570ce2129c33c875310d6375a3a9c0490fb61f5403b86f110d6130470b8cb5093d10764429166872f1974329864b26ae475425f85dd06af0e2c6454353845e) (q (ReplayFast.packedGroup 6 0x7c469893cb279b0c6409a83231a694f2e117800303e607b40f893cb131a28649e693cf854602ac0658d2ca79b27346a083fd07ee10041f793cd19fa004c69d821510ce2184455916d082e04140fe53cd808a490410a53cb845e27346a080050006196c1fe81ed07ee195420083ef03e2040407f8b931a76004c1028cfd183e050c2a28d35026e153c2be80591a894f2601a89cd1a820ff40f981ef080207c44cf8a09006e2a8c9e282a3278e0c6410e82651a7e081410a8d311586219c0818698a78f07c40f78a0903da2a2c0028003026a2b4c0888d34a78b07bc0f68a8b03e6267c00180cb27892736002800307fa07cc0f681ef080207c400d8015003234c467e89cd133e2a2c5048143006e34d4551813504ca087428b93c5a7922aea4e6c015003233f44e6822f2789273600a801919fa34c400d800500060ff40f981ed07ee10040f893c7028603fc69a8135061a27345988b8704ca087428b8bf3279302ac69653c7802a006467e801b00060ff40f981ed080207c44c68a291432099402287ff0fc2029c6908d2ca78b006400d93c5278e34c41f7840107fa0fdc69d81f1061a0c0c51d53c79a620ff40f983f701fe00dc18689cca78b34c41fe83f703e24f126a1c3fd03de0fdc20083ef03e2350c00d80191a7609946988cfd1a7e08cc55193c5945203fc1868b869a870014001865b07fa07b40f783f70caa10041f781f11a86385468d80171bf209946c9823315462c645148165028604046ec8db5176206349538136a787117422a8d1c818b13dc06243ab86c60d6c11543a98cce0ea41d586dca78311743ac841727461a829dfc017053e083a586c5fb0c3e2c329dec1cf17e203dc0c5860103694eee2398025089126c6030806709fe120a4c9c9b10222264a9dcc67325fd022e256808aa76f019c03085a709fe101a3fdc00b05d60b7c067459386b2168c0a787fb01c5163e2c986470b1d4ed6206840b0b4e1622255c40b09e61372254c4a9095622729d9c35d05be087413653b18c6207829d7c8f312321cd29d6c5ad0b4a112a9d5c7550e9a15bc3b653a98a124e9e8d98416a74b0eac41c53a3915623fa29dc40b087e14ec993860317fd4e8634791f4a73f1ff4021539d805a0cd4116539b8ab614229ccc82711594e5e27f80f2a72b08ac1e5835b008d4e4e33e820ca723121c225538f87aa18c40ef538d89ee03d2939c45724e54e2e13c827b051a0a1c9c4c2b506294d061479340a70f1b9c1488276a70b0a4433d86d8a7070d8418a53818cee20629a0d34104ed031617080c501e14dfe2988a10a6fb188c3cc87c887a70f4c1e4827aa6f716cc2d78bfea6f30f2c6ac53778c5a4dd61e787c8a6e718b41e487c8a6e3187c20385a70b4a2ffa29dc53b0c4e2ffc2d284069077187c41d536f895a10529b6c2910cf61b729a0c2bd04f2005c14783f925324d04107536b8b8e142a9b4c7030dad4d9e001935784f209dc105820f25ea0e849ab534187424d029b2c6890de94d761c587a2a6af0f149a0c2df06294ce630581b4a64b229420b53218c0e06d297ac20f06c6082a973c50b256f2e9472f52a388ba105294cc28f002e0fe41b1820ea523002401392790a4a16942c84ce580623392932c013049a4992941c5b30ed94a06014868b058a08b2938c603080d499610583a90419493e2c3813aa48f00c42265233851a09e2918c2b92249487e1d082789007200c456521586d204d2907c691264947560a1804499f31d6467c86a0a343171c71e51558b6a4c82897c6210c4e149a894c455082d382e15b80290d16382c0d9512584f60e8c13b42e9855a0ba413b4e67857209da731c383031639761d682789cb31a2c12c93309c831a2c37c483b8b4e20ea71ec4a51c73478c2864e35857208a2717c2b91401389e26a844c9c2f0d843b64e13852a383e1c28278914f229c8db924a9bf71a440188dfa9c1708a4703c27707860d746cd4dfb84520d7413d83c31b3f367c13d4131879a04c46fac62b03c1375e15180be9b4f0ae43458da719c20f1c0f08277005a08b4114832f1b35369e31786310df1368e14982789b3f09dc6cdc2e507460c526c3c68b045135fe29e84169af7093c34286ba9adb142c41388da9ab30f0c13d4d55850e09da6a8c0291a4134f60f981f10046004c12680609a5307cc0f68d209423284420c4d21856e032a61ec68d187934662538418942346cc28549f98ab646fa4e3d28310c1261e119898710b247fa4c3c1ed03e244c4895843d0432045408b8a108e5b07cc4fc81ed136202dc4e38a6902221cb40598143021e0ff41f78343043a088c1128987089a00f400088b708763652534c1f303da07c45348993015a287a68ac6d70db20eac681c6090f6533e645a88fe99cb1a442244ce1857209ea66fc121087a20c445b4cdd8042499266dc5a50c4e101a65cc6870f7a1d2a0c3c3c70c4a061c0ee4cb78d8217342524cb186464ce2657c0f519530b8413b474386c24af43b6873b0e8647ba64fc745257932762d2850f0b19326e07c857f0e1e148a450c36b114131de437828298eb18a41e787490f912abe2db836d02c127065578083010e2702557caaf010a267a635c2ef01e91eee11d86a10f760862628c5b702b930fe35592b6987b00bc2c3844c908b21140a640d990aa1fe406c81ca987716dc3b64a239446) (ReplayFast.packedGroup 6 0x3612054c2050022005c4e6800500060ff41fb840107de02a46828d9324260ca401b8a3b034618ec2f98b930cba0e6416a8a331412029c0b280e1154e0682519cd05006e0fdc1fe840107de484c6c981ed1465068e0018005040a005c00880a90652068c51dcd05006e0ff40f681ef080207c45458aa304ca28ec10e813515a604446c24a3b83de07b454581f3019628ec55d41a3840a00440548d05065200dc1fb83fd002e10041f79213139a364c002800303da068c519cb1904ca28240f981ed00ea28666908d5a8347364c1fb83fd08020fbc90981f303da07bc50480a702ca356c6c481a30196062c4248871143232141cd82d5050528660f981ef094e09c404f4a0983e607bc3ee926d22da129c99281fa8653081405489cd1b2607c40f78a0903da2864194816502ce29540018a3303e609c404f84a724d928ce0f881ed143207cc0658a33147702ac6ad432987ee08141fe801708020fbc0549213002234144e68003065207c40f68a191b260ff41fb840107de105c45291490ffe1f7402280a70466356c69491e8865307b40f78005040a02a46c4818d0652176400b83fd07ee19540f883170f6628ec38d8a62865302a40f889cd1b26196c32a8d990a8a14c452e40a9840a00444e680030cb619340f981ed0cbe19540f880a914320ca40538a4b1a8634846b84a4b83e207b40548a1903de28244e68205065205940538017000a000c1fe83f71586373c6b2818d17e62e1c6d681ed03de06340f88a1907fa0fbc9538a5f022e292c694833a958702a410280171586105c45688270606042a561c1f103de28241fe83f716610ca60018005002e004419481f103de2824561810517712b0e1fe83f703e22b0a9e4d18504554f163ee916d03e607bc93681ff094e4c9613e809ea30b196c326868f0d221642194cd1b1bf20ca41b887ed11061f743fe8045045e08cc1218e151c6e1a14115831906060bd25f9c1f103de28241fe81ed07ee04dc9538b8794ba2cc60828ac3861a28ea194c1f103da28640f78a09031629540b38dd8815308140088017139a00140018bf30152346c0a18db506520c0c0f881ed026a0c6470d4329800600140f881ed0152273410280111a36050c6da8135006e005c5f9865b0c9a0ff40f983f70cbe19546a1830d06062cc45c380a7043a032c6b840a980060014102801700222fcc0f681f1230a00dc561810101fe105c452912b0652342409a8319264a02a49e2821b1a2d0ca61028003000a005c0088bf3158603fc8c280370652345c99293c583e607b49e283fd03da0fdc9e443299586000c0028205002e00445f980ff0202105c456885f03fe0e6c452912b230a0b5c01b835507fa07b41fb932501520ca49e4c0a7061a2cc2194cced03c6037c96183e70652086a054c1f303da0a8c05480cb1a012b0e0018005040a005c0088ac2a78b3484680532583e607bc00087dd24da22b48b684a7082e027c081827d03fd46165f993d5158707bc5f983fd07ee0c341818ac297e70ff40f981ed03de10040f88d13028600dc6d6813517e62a2c5518265043a032c9928aba97e707c40f68d13028636b409a803707fa07cc20080ff230a2e1c5988265043a032c5f99325815635928c2c3fd07ee0c32102c9cd07fa07cc0f681ef07ee10041f78d41230a4c944d68a8b26c62c6469880ff27aa2cc41028d3aa64b46144e68d41000a0ff40f981ed03de0fdc20083ef1a624c941b893d90316267c9e48d3726c633f40b8801327a21f72992cd31230a27346a081f303de4f144cf932502024f349e3c69911054f166989185139a35041fe83f708020fbc9e79363278a34fc9e593c727920c6467e8215002621849e8d3d11a754f168c293631a6227346a083fd03e60fdc20083ef03e24f5c67e8d3d00d234ec9ea93c5043a4f1a9ebcd31230a4f2499293cd27ae220a9edc88105f54f468a4916d082e040c0fe53cd81fe0bd29b1c1f303e208bc01b806919f946164e68d41000a000c0f981ed03de07c44c68a0914324f2c99293cf149628cc1129185067234d49e6854f089635142ad8d470e1e148c29493d126c622ba9e8c439000607cc0f684c1015a033469653cda7a2388a8c2c1f103de28240f68a1927b24c9452593cd0b72001400183fd07de0cfc09b854f2332351c2be8d45230a10ea9ecc00503da07bc1b88167031634da992d3cb000a000c32d864d03e607b40f88319026a34d4992822f00d208ac67e868f0d22354c2c88d450ac6264c01b8a5ea64b000c00281f103da0c6409a8d3514524f2c4e68d4127b209341028cfd1a62050c0228a3b0ffe041499253d9800600140f881ed063204d469a93cb139a35041fe81f307ee10041f78d3b1a624f544c68a19279a045c52f92a714ba04140fe885d27af1fb49e8c0a727a234b29eac10101fe2e4a9e8c0031a5128a60f681f11632044451453cba79634c29e7c00303e607b49e753cb83e227346a0865b0caa4f2c9e852a78cb6195495353cd83e207b450c800503de063453081691a6d4f2e9e581f303e201a467e8d3f139a4f345ca80050006196c0f686550202050c69a81370a9e4f5401b8bb100b215142be8d44a7ab196c1fe81f30caa0fbc4f6854527a715fc19e4b9583e607c45ca8a4b006e276a9e6c005000607b40f893cca7a3153429e8a5ca79734fc002800303da))) (q (q (ReplayFast.packedGroup 6 0xcf41928a49167a312417a8ad1279a184c1e083990bda0682a0ac0611a19504e15c93309c7338e42515411864a1dc206cc3b501b1503e1da83930eb6036606c888f07012dce1fe83f7062113ae42584ea885f10bc3bd877516e510be2178b52a7ff171c6f14bfb83de07b40f88a030b36168c548873f152d2fde92c927f27fd2c1663f86e717f50e5e30e839683870b6c2d18359073e2fdc0e181c1037a0f9c961928916092fde1cf85f909de0b6c2d18359113e190c0df81bb24fe2fdc0cb84e0a81b07b45a981ef07820ee454d87411889502e94492c30b425002a04c65b03da0d544508b1c92a7196c1fe8953280f1edc39287688e7f196c1fe873f0ed150160f681ef07620edc5a288518e822a6a355c35505ae00dc1f3885125861aaaa01c65b25791d0632d87412579500601c84ed27ff0544355c19701c91a8e24386ab0d4619c4388854290a300dc16b885102a1159644e88df0ac94ff60f681ef02ea05bc3bd8a98a7f707cc0f689ab05b62d529fcc1ed03de2d5c0b48aec95df07b40f78aee960f07cc0f689ab09de138c5aa86e31699281e0f681ef03e2281c0b48a16960b2fdc0cb814c86ef07cc0f181ef03e22ba45838b051346283c581837706fa1f3c1ac82db09de2e0c48786fc96df2c140b38b6ea7ef059c2fc8b70a7eb07b40f781f11442059c50747d78fa20d642d187d70ebd47ce088834b23e607329f9c1ed03de1e043ba890296b307b40f7877315df2bbc5ac53f18dde1e929f7c559245d4fb69d68406a7530024224844d089e153c9d453eb8fd2142a9c8d3e127214fa631581dca7cf0d9c3b653e585ce03d29f1c07300014f8622584f308994f7e38687a4a7bb23a442c53d9918a208c8af810d02de0be29ebc4692699490e0029242a7a3105c45491a323d54f3e31887c8a6e314c472f42bb8bfa2ffc27c9370855f0aec15783148973006425c4181800a060405040c1852e4d2c64584090976006404e80c101414f2e45688db0a6647ac2488418a78b0c0c9b3c1ff16860be2992c37104f14ad633d9366a54f11949084cdb89e21c44610871124f2336c2925249882a122c21c52138a7e2eca8f5c5330a152ffe2048bfe9ae3208c42d4d43802244ea690c681232533c601580cc97e70ed41c091eb0395069632a864d034a140c2ee85db17e6339e15f8a0099871a0c23386750d713216002809a97e7195432681a50a0617742ed8af1173607cc0f78bb504fa16e403a8d5b1aca14d455d4b9b80ea01c4696492d925a10b25c3c37123512cc63f188d296330c648cc4ad38d6611f2561c1f303da354255dc303173524961fe81ed07de07c40178135124a04da553caa700da01cc69b4aa79a5a01bc6b04aa38f7a4922531c21b05f6297e1518ace94bb1a2c15c86f494ab0dc497b4a4b8aba466251dc3fd07de0cfa519c3fd07de0cf250cc135027200bc2c44a098ab2156c6e349f3a2ce37e24f8c305172527be0f681f1005a03dc19c813493b7156c1918cd6939b156c4e2c323233126b6227899f845e1aea4c6c65b0caa151c21449878cb607cc32f81f100c201a400a847c9117113c03148458606210e66182f8834b06940f681ef108a01c403b80751ac234b46ba8b2501f636040c586c106e2222c4218d6a911707cc0f78bb51aca0ae49078277063209f466c8d5a908b0694326865f09ba07cc0f681ef0b7201c403b80751ac234b46ba8b25176a03ec6c08d6503161b041b888431ad61a2c15c86f90f6a1e2420e8938908707b40f8918f22c235f418c83231abe15fc09c41a583e607b40f781a5057e09ec065851706e2000c014809b00e201dc69a8d3f1a6e28046ab86c1267d06960f981ed034a1f6615f80ca8cbb34241198dac865307b40f880f92569069600181a50651167615f827a865307cc0f7807100ee34dc14b8098847b002c102c6870e1e19c20d2c00903de07b40c58371004e00a42dc82050716069413b82a300e234d491e8d3e834b009c015801f0052129c0f981ed04fa0a4413880d1098201c40d28d44840b00a4015800903de07b40c58003003e07cc04c827d004e129c2dc8bb5071609c406884c1034a393c6ff8e191a3a1b048ff888b093906961fe840104ca06940d18e2c834b068c6e68e11130e34aa0d1c6c10fb106860d281c9109a210a0a2c43b1bb902a632d81f303de19540f889cd0152267c4c68145020215344f6414583e607b405489ad03e226340f7899f040a004400b89cd000a000c1fe83f708020fbc6828cf11b26484c0d081a3254e05144f68d850be6167409a8329108a08f40e48d890c3a062c32e89f2847b07cc0f689ad03e226340f7899f03c6059450493c506aa08f41cc814d10a320d46734845909e21448eb883503520f7c0a6465d8e924df2194c3d907b621140d441a383e607b44d681ef133e06344f881691b11051600183fd040a0fdc1f78401002e484c0088d05015227346c981a3046647a411e81f303da26b40f8898d028a00140d08cf103de267c0f192a713da17cc19493c5073206a442583e7038a2862194c0a9139a081400183fd07ee0fbc2008017242600446828d93034608cc8f4822f04863674342822900ea0b146ad41a383e607b44d681f1131a04444ed83f707fa10041f7921313762824132821d019627140588d5a834307cc0f689ad03e2263409b89ef0226) (ReplayFast.packedGroup 6 0x7bc0f989a315d2036416a82db15661b244ea491189de24445fa49d583da07bc581816716d926fe01b835501ca06745c1498d8cb60ff4381876a8b7703642dd8c92920703640f681ef120525ee1db87b692cf196c1fe83f70caa040407f83110a8e306a4afc29104e922c68c1881f0fb91cb60b38ac88b7707b40f78b6e839303640f681ef188a2cf40b48ad081b307b40f7818f01b2322c69b41a191ce1c8a0a2c1ed03e2000c002813681b307b40f7818f0342196c32683fd07ee197c32a840107de07c403c81c901b212fc204867912be19ac388870d1bc637ac3b488b1028a16ec2c6872d2422001450c8d890632335a396c65b0caa151a2ddc1ed03de063c0e481a101b2197c32a8079097e10244af87110e1a19ac1f783f707fa10046f18deb0cb61da445885bb028a07c43968da9026e00142a3845e8e5b07b40f7818f034201e40e480d90cbe195425f840912be19ac1f783f707fa10043888de30e1a37ac32d8769116205140f981f1021e0c9c19f8cd718c6310c56b89df149e317c62683590eb60e4c2f692a88b77196c326865f005200c401680231ac213742c48da91a1a035c39641458cbe195425f844f0b7644c44b38031028916ee46985bb0a11259e22789be9163197c32a84bf07fa0fdc2a7855d0ab236a46ee802d23b2112c6f28bb71b120c443ac8b7e81b307b40f7818f0392068432d83fd07ee195420083ef03e225ec4b3866b0cce1c443868de31bd603644c685bb116227542a7855d1b5204dc00285470b312756227850911a626fe898897d1bca119c0a2497d8eb229ea458c003006237742ac8e4c8b7714d46c440d987fa196c0d081ed03de063c4bd89670e1a1da41f783f708021c446f1876f19ea07cc0f1865503e237642a184ad116231ec65f89f515ee2d845328cc10726184c2dd85a301b125ee32d8655081210346ec8543095a22c44bd496783421e8c0f681ef031e072432d83fd03e6259c6f587690d164ee43388de50cf21b3c3ac8dd9095a2f944fb808115f5259e0d087bd0f49257e3d187a50d1625663668db8916314f46c447278ce61c9a448c6d50f161bc2393c70327724ffc3c586d48393072413c81ed03de063c6e987271bca0ff40f9840104fa0a446e78267046a07ec8b69275091e2a9404189be8e4f129c2568dd91ba60ff40f981ef07ee10043be8d0d04f20a446e782651b120c5c119830b136a020c54e41c9834207242e1c7bd27bd170633f919289d70a4418b41c987fa196c0d0876903da07bc0c78deb0b86374c03c876f19ea078c1f781f1067a0c9427581c90b8228144af8add150e168c3ac86131bca1c0c9dc8adb0f16244c2f58ade8b830fbc3b783fd03da0fdc20080810bda1c9c309860f0b82259c5a08b1f167e378c37486d100951c9e1fe865b0ed222446f541c983e607b40f7865f0caa27644ee89a91336278c1c984bf0c260ed43ac83810cf2379444787030cfe1adc35a8855045e113c23381c913fe3772275c3fd0cb606843b481ed03de063c6f5876f03e60fdc20083ef0f4a1e843888de30b76170445889d91352266c4f189e507260ed4393838119ae13ac44748b199ea07b40f181ef03e222445028add15aa2a1c56885a30da603641c88aaa912333d404088910522333c6e74891810207b40f18bdd163e503c5ec45c383da07bc0c78dd303420ff40f983ef0b861e849ef8deb067a0c944f08c5315b21b4c0408bda8b8706843de85c307fa196c3b481ed03de063c6f58dd307de0cf4192897718ce4ee43ac8de48b8707b40f7818f1bd6374c0d0876f0f1628cc1928c69188a2d1456c839f0bf20ed41c0881b0b7f22444a341a183da07bc0c781f30cbe19546f88c8b1a6e33846e981a1081231244b18959097e020c4be41a183da07bc0c781a10b3a35820d0c64d07de27543e481ed03de063c6458d371be2197c05281a116d616fc3448ddd09ba131c4fd45bf8b7e170c33580a519ea196c32683fd03e6078c32f81f127721a243b58ddd09ba131c458878117f2320c52b89e70dc2168c4898c80916307cc0f181f1180627f45368ccd0dc2168c4898cca834307b40f7818f13aa22c45b58deb042237c432683ef0f920ff41fb86550f660cf4192821b10ca457c0d087810ef631ba458c1ed03de063c6f886c1191634dc03689d50c9a0fbc3e488b10546472c37c48b183da07bc0c788b11b9e0a4413c48b183da07bc0c78df10d82275432683ef0f92315c26086f10e0622c262bc1ed03de063c6458d371be21b04036915693ab07b40f7818f1be209ec15182b91ba627543438c4907fa0fdc20083ef0d82171c65e870f1bc527560f681ef031e09ec15c8dd3057e35846458aa70d0e0a8c69b8df107ee19543608c7f08161ecc65e866713aa0a4436b86e7187a315a4eac3fd03e607b40f783f71b9e0c3c182914f1672275456491b7015a020c9254cbda68e4ee46e788b19162379262bcda91ba60ff40f981ed07de0cec19189e118ae02b45a24c7f83da07bc0c78df10d8209ec15f8d6119162a9c6ee8be7898e455a4fdc1f303de27ec6638c7f15fa1dd40408083198a2f9c3698cbc980307cc0f68b6513f602ac60053ff8e0619fc37953cd8e1e15ec293521985b61bf2624c3fd07ee10041f7840d27fd244e16d84ef122529262d19218834337ac97b83fd03da07bc1f781f11ba6)) (q (ReplayFast.packedGroup 6 0x7c40f78a0f03e6268c01c8af524da106c71f44c983de037c5748903072a1f3c0f68a93076a07c4507865b07fa078c96183e706b20f7e3b485ba87b7037c0f781ed152607cc4d180ad15fa02ac55e80d907262a6c142837d03862ba43738397266a27521c9c1ef03da037c54981f313460e4c57e83db01561bbc55e43db81be07bc1c98afd12060a142f88aff03da03642fa8b5b0c662ba41ca87cf03862a4c1da81f1141e07cc4d181e323e62b643a085bb06b21fc41f387f710aa038c0e680350072044c57a8b01087e2ef21c9c1ef01be240c14285f115fe07b406c85f516b618cc57483950f9e070c54983b503e2283c0f989a303c602b48f98ad90e8216ec1ac87f10fee038c070803900f22edc57a437d8f52240a1bbc2bf01a10a160f780df15d2240c1ca87cf038607b454983b503e2283c0f989a301b2078c14287751536066c57e80ad0c3647cc5248ad90e8216ea0cdc76f0c9a0fbc0f681ef01b2240c06f8ae90eea2a6c3e489630cb60ff40cd83770eda1cdc9dc428583de037c57483950f9e07b454983b503e2283c06c865b07fa078c3d6893b128e48145c1834b06b22b642dd874115361874a0341c383de037c57481ed15260ed40f88a0f03e6268c06c865b03c6190431d84e909de138c5ad89d515fa1b2c3638903156a066c3d6894717060d541a58359154a2b642dd86af1c2d066e06c81ed03de1dd40ccc6e31535037e06c81f303da06649fa81671366070c142819b07b60df41d994050b76168c1c9890327ee206c4a08943128e20d43fb83df02a22fdc0a7819709c601ac06f43df81b206640b381ed03e626cc9fa81c3050a066c1ed837d07264fdc481881b128a502c5ae894324de0ecc59583b1168a00d401b8b1d27661a4c3588bf513a90e4e06c819927ea059c0e18285033650142dd85a303da07bc1db8a9b07662cac1d88b4503e626cc1c981e30dca275427783df16421b4c5b180830bee139c48692c30ff2038426486ef16c9139e0f981ed136613bc90c43df89de0204141887310de4b0c48380e50dfe00d401b869327662c72142c1f303da03640cc8167136607bc3e987cf13aa2dc436386c916c6027c0418cee838707cc0f680d90332059c4d982cf05b62cac4ea86e503e607b406c819902ce26cc16d89d503de0b5459086cb16c6020c36489030f4210bc6458d56833707b406c819902ce0e4c9fa81e303de0fdc32a819b0c6a166c2d185a116d216ec5ae873f28122a6c5c189530ede1ecc9f9419b83da03640cc816727ea07bc0cd834b06b20d445a285bb16721d0454d81a912064fdc9f9881b128a24ec90281c30c2e2da43a29402838707cc0f680d90332059c4d981e30ff213bc3db89d50e4a26320d4c65b07ee195440e93df0f65066e0f981ed01b206640b389b307264fd432d81e303de197c3f88b83112e0f9c43888cb24de251c8eb928928162d740d486ab03860a1444f93f70bee066c2f98b5b02a22d9c36380350836275424386930e010a1606c819902ce07b40f989b3072618cc37e89d5050a240c3d6842f0dc61b943f28b64850b07cc0f680d90332059c4d9839327ea07bc36486c716422d8c040828509ce4f5425741c383c606641c9889703521fc493787f703e607b406c8167136607bc070808101062c845ad86cb243227520d4c1f303da03640cc816713660e4c0f784e909de2d6c4ea86cb1642020463b419d8d021c348f7419983e229644bc865b03320d2c1ac81c90e8616ea0ccc1f114b2066407f8b73183906660f989e9033a2f7c16a819903e2296406c81e3035218fc31c85a309ce16ec425940d07cd06a61fb8655035232543d981f313d206745ef808105aa07c452c897901b2196c0f681ef0cbe22ec63881c30c7617dc2f9888716b6322401a803708361a8c5d141c383e627a40f88a59033a2f7c45d8c7101020b540cc81ed16a6036432d81e309ce4a3c423884b006e20d45d1814d114206ec2dd87d107cd06a60d485bb0e2a322438b8c1d03e229641ac81c303e627a40ce8bdf01020b540cc80d90cb60ff41fb8655062e15340fa841b050a31c4a058872835307cc4f4819d17be0b540d48c910f9e06640f88a5901b2196c1fe81e30eda503447186ad174631c41aa940b07cd070e0f989e9033a2f7c16a81a9192202040f88a590cb60ff40f78c7d013e070c2dd876d11c61ab49b18ba2838707cc4f484e9033a2f7c04082d50cb60ff41fb86550e2e1c5460e8c89062e15340fa840f119906760f989e90cb60ff41fb819d1206070c16b82db1746324447185bb0e2e495c60e41c3833a240c0f989e903da2d4c0d48c910d9631f4274808303861fdc07080ab015a2c120e1c1f313d2067448181a919221b2c63e808303e229641fe83f710922f3c2758c1c835317e43e7819903e627a40f88a5903da2d4c06c865b07fa078c0f781c309de16ec3b6940d0d262fd4486890f24de4b0c5c189bf06962e8c0e488a10e8231c454d85a10c3a23920cec19903e627a40f88a590d921b4c6488c7d010617dc0ce884903520f7c07f8c1c87bf0ff41fb84ea833b07cc4f484ef05b6329a0ccc0d903e627a40f88a5907be0f841cd819d073206641cf8bdf183a32543648c9113ba00dc5d78ba293bb07cc4f484ef03e2296432d80e5110e4b0c2d1890d0b761bfc34993e68e030b6c277870093b3) (ReplayFast.packedGroup 6 0xd642d187d103da078c0b884e909c62b8c57286c715de06ec3b98198837705a40f781f3133a078c5038613035205c42748ae30d8e2bbc3658ab5006e0b5c0cd87ad0376250441a814e835307bc2f585e915de1b1c5714171806e0b5c0b8864324fe038a0cdc1f303de26740f1863b09d22b8c36586c7156a2bbc5c189470f59037e0f681f3135603640f780df27f60b541678b21164e1b2c5a584e90dca066a06fc0a303da07bc54485ed03e626ac06d80d9140e0d643e881e301be2a6c0bb819b09d213bc2718b4b16aa2d3436586c70dce2c845778b2707361eb41df930e8337036405181ed03de2a6c0bb8611151217b406d8a070b461f4432d864d07fa078c1fb865507de07c43fc894510362bbc3d993df0f4a1c444b384e1021e0cfc2c684ca82ef0fdc32a876f0f662d6206fc0a303da07bc54485ed03e626ac06d80d9140e0d642d187d103c6037c0bb86930e0624445aa417783da07bc54481f31356196c0f1865f02962d543718b070dca2d3444d8643164e233c93f925917ee02bc2669401006a10cc2428b488297078c48940df81b2171405140db8146036432d83fd03e607b40f181ef03e2036c0b485ed02de26ac50b8b57029622843b688e316921a4c06f8b5527f616843e98bf5121a502c3fc834b0c2221440e4414b8146036406d816903da05bc58b80d90146036c0b781f103da05a450b81f3135600dc16b8b5712d2196c1fe81ef0ed21db434080df02960394040808316422d2c36991ef15de1cdc39d87390e1a10bc26581391b99052e0f681f313560ff432d876d01be1a4c0f88a17006e0b5c32a8817258620d445c890d117e1bfc5a78b550d5a2d242d0926881bf13bc2768b550d5a2d2206dc0a301b2196c1fe81f303de066c3b680db01be281c4ce814b02ee13bc2768aeb0d5a2b820bbc1f303de2674550803705ae05dc071414b83e607bc4ce8aa1006e0b5c1aa81ed15120ff432d876d0d26078c1fb81b9037e1c0c57587d317ea1c04486890f2512499c0a5824703ea0c2418b8ac082ef07cc0f7899d154200dc16b81ed1512184c1fe865b0eda1a4c0f1865503e2205c961927f1172243437f8aeb0d5a01a45708ced0b421184321840f0bce153457340df87fa196c051876d0d26037c39280d903da07bc0ba81a914fe05dc3818a9482ef07b40f881ef01b2028c0ba8a0303e6265c01b82d706aa05dc0f187d309de2fd4482890d121e4814961926701ca091c462914f1046201c0de8bfb15361e044bd41bda5120d543fc81510bd2179c8c181f70119036e06c80a303360ff432d876d0d26036c45081bd03e607b40f181ef140e26745448aeb15c205cc30987d309de2fd42d08039121a224c3fc84610bd2179c8da41bd87fa196c051876d0d2603640f981ed03c607bc0f8817702ea265c5018a9515161f4c2778bf50b4200e4486926f1126118400088ad035223942f492be8353028c06c81ed03de18443068a9b0e7e2a420cdc1ed03de4fe40ba8a9681bf196c1fe876881b7196c1fe81ef01b6238c57640db8146036432d83fd03da07bc0ba88e3152d028e06c865b07fa07cc0f780df15d2268c05182d705b62a944ea80db11c616ea06dc0df014603640f78ae903e6268c16d89d501b60b5c55282cf157a0f8c0f68a9303e2283c1f785a30336053c0878111117a2b620cdc0df0146276448181ef03e6268c16a8ab301b22ba416d89d50d962be42fa84e907c20f940f68a9303c620cc41a893d113a1eb430d819b15f905c60dc81c12526053a06dc1ef03e6268c16b8aa5059e2af416a8ab303e2283c1fe8401006a00e406e80db15ea1ac4137826d053e0b1469640a383de037c57480d906e607b40f780d901be028c0b88a9303e6268c0558abd015a2bf43778a9b0f9a06a40e081b915d20ed40f88a0f0cb60ff40f181bd038616ec1428895240a501a0e1c5a306b233a20dec1a903de037c0f68a9303e6268c0b880ab157a03640e080a315d20ed40f88a0f12c60ff40f18401006a00dc01c8aa515ea070c2dd87d106b2225490283510f722a6c3c586eb187e4d1c13741a981460fdc32a81a882e3028c1fb865502e206a63b787b282e307bc06f8ae901b207b4549817103e2283c0f989a3035200d401b8aa50fda21740de8391071e2acc0fd8ac9177608040d98d64837b07c40f780df141e028c0f989a3035200dc552803915ea070c2dd83590fa22ba40f68a93006a0ed44b1865b07fa078c32f840107ce21541a881bd0f1630fc242826d04de1a449a341bd83de037c57481ed15260ed40f88a0f01b20ff40f183ef15364f7c30e81cd23e6043c0de435187ee19543d941c38cb622820d4c65b07fa06a41ef81ef03e6037c4d181c303da2a4c0f88a0f07fa0fbc2c9810f022206f619f8ad8835307bc0f980df1346070c0718815240a4b0c57481ed15260ed40f88a0f01b21c940d485bb0b26044408981bd15b22c043db8749153506a605181ef01be2ba40f68a93076a258c0f1828506fa0f9c1c8838f15662b2436781a90e6e0d421bec1ef01be2ba44b180d903da1f4c3e68cfb13aa2a6c3c586c306a31cf4338428583e207bc06f8a0f06960d4456c8ac90e8206a2051c1c303de037c57480d903da2a4c0b883b503e6268c48182850c6617d42f88b5b15fe0df41c98a9b0f420f6c27380e3102a132490280a289cf))))) (q (q (q (ReplayFast.packedGroup 6 0x153c18c84611f5d1aae7d18673060a184c7db84550d56105c3de86fd11511bfe24984188dfb199c332915f11de1c8c39087a70eae1e7c3a6837106320bd2356c0770fd9190e32185310d5a19cc645837107161bf4182863f235217247ce46fd9f2a1ba618285c923511b9624d937e8da7123c24993ea8d8f23bc42d46ad9f4619cc645934b1f560dc41c582a308aa3e4c8c385c90632142c23088d30a9e3152321c5310c8619cc9a582a30d561ab436086b79fae1abe182863e8d5b45c447d91cf22be217c11a93c51ef51aae7dd8fb70d8211549a446a3a2e223ec93b91a30a16124400046438a623ebc320c5c70d82469231fc23508aa2e4a31dc8fb06461fcc31cd1610c6f297c10d4635860a18ce47d885f03fe09f413c837122d518762a783190eae1d4230dc53d1ee1184e29e8f728c2309f466c460f8526383a2fbc4c105461be22e5c37f0b9646622efc5df014517d65d287208be714f47bc45e785120ac413b434580ea0d122f2c07719fd070e0f481c28bc707ac489408b80e2022a2e2c68d275516f603a8d908b7700ac948453b83d21f5a15dc40905750b6e33e853a837719fc0dd419b89e2066a0ccc2db033116860088cdc8b374f9465745939bf6483a277c2ad1aa913b60088b0a81b3168c06c426b805233aa134c26b07f609a2275c479242513a614892b489cf03e448044e39c164a02270c61f193913363408bea899707b46d344c980ee32da257c6771af5118638691dc885f1c3465c4425857239021f3c68b23c90f9634492b887c7009447c43e18bf2206a071c02d01c50f7e33d83f8865300bc19443dd8d22491a1edc68327750f6633d93be87ab0f549e743c187aa4ec21dec69108490e4e2d988a086fb0db461d435588124dea1a8c5a9193d0d2e2808c6a861319e461842c586da3142142c3c926f9091e33e9326840300b492840958c0e02520fbc53125c2156472241e38b72153c29341cd88ba105a0e4c22b045a092c12493888383003c03180f7037f0da40ae41bd88161a4433841bb8e061ada0d4c30503f9066e328865709e623b20ccc4ef01c24b1490c41778bca19142f1414b8a6a4692072c5630875038e34783390459037e2ff87b281b70e9c3c987b281b30d643af40a383da07bc06c80a301be05bc0ba814b1536038c06d86330c6e183c54780e515320e543d6894324de07bc0f981ed132e1b8c90c8a9481cb07b40f780d902962a6c05180df02ea05bc07180db0c1e2a3c374895d06a21e2c33886cf04f1038e1fb86550ede1ecc9fe40db83da07bc06c814b1536036c05180df02de07c40ba8a030b4607cc4cb87d103c605dc1ec83b3150606640718a990f5a25143fc84ef0dca2a52071c0db0fa2036405180df02de05d40f681f103de280c2d1817707b2052c54d83b315060664072887507ba07cc4cb81e301c62a340d4819b164106a60428282833307b40f7895d07ee19542f585e915322a3437589590f6505de0f681ef01b2036c05180df02de07c40ba8a030b4607cc4cb87d102ee243c0cc8b2107220b54072863b0bd617a454c8a8d0d8e1bf454a40e5928e07b40f181ef0c861eb40728a98833307bc0f981ed132e078c0cc864309d213bc54686cb152906660f681ef035105de06d80d90146037c0b781ed03e207bc0ba8a0306b207cc4cb87d103c606645908177035317ac2f48a990da62a320bbc0d903de07b405180df02ea078c06d87d102de07cc4cb81f114060d640cc8b210b4605dc54c819b8d92244c54a419987220b545c1417781b6036405180df02de07b40f881ef02ea280c1ac85a303e6265c3e881e3072a1eb45c1894505b60b543fc8a95164213a43658a8c8297036c06c80a301be05bc0f681f103de05d450183590b4607cc4cb87d103c61e0430883b702962a642f583950f5a25144a387f9170613a427782d5151a2a543658b208297037c1db80a30c221e0406d80d902de07b40f881ef02ea280c1ac81f3132e1f440f1814b0bd22a3436386d3152a2c8416d8391240d052e06c80a301be05bc0ba80e5076e18443c080db03da07c40f78a030b461f440f1895081cb07bc0f981ed132e13a42778a8d0d8e2a52071c6d304f1037e0f981ef0146036406f8169133a05cc50383f70caa052c2f585e90bce16f45778ae70f66038c01b81771541038e06c80a30296037c0b481ef0bd22b8c2f38ae703e626740728aeb09de0b6c06d8a0706b2168c07181b9029e329c41b417783de2b8c4b081f3133a00e40bb8ae124da30fc20d87111c65038e0f981ef133a13bc16d865b0caa038c961890d17ea1a542a6841b15c105de0f981ef133a196c32f8035007247b4570414b83e607bc05180d901be05a44ce80e515d6184c06d8a070b461f440a541718fda220c17c40e583e607bc05180d901be05a44ce861301b6281c1ac85a30fa207b40f181a902e22a840bb864311ca1fe493f88cb128a066c55682d501ca2b8c363819915de2ad43b9889f15360ef43728ab8833707bc1fe83f70d922bbc38b9257158103960f981ef133a196c32f82d5010a039425780350072103c57086b1090d06660d481ef0d961b1c55a87ad15dd05de05180d901be05a40f781f3133a036c50383590fa207b427484e315c62b943658aad0dc60b5454d83c102ee066a0b8c0d9014605a40d481f303de267430980db140e) (q (ReplayFast.packedGroup 6 0x199c332896682eb1d641f8416f92f205d4542816f167105d60ba872c92f32b0460e8169165d25a61e2920e92c70e9491147958f2a258a4b3c569275a148a4b1c3a70f65258648b8e5e92bb4f1c17c4959805a0cbc90a822a92a70bdc08a810a92a31994161822d079e1be24a3c3150662243a4a1c6510cae1532489c7bd0f392446011822a921f0954115490d8cce199437886c30f39241e4568416920b305459681131471240e31281da920319cc33386650c8e1f0c47cc7551c2e1d2a475c8eb166e044452048ed86be0572475c117022a284a467c523119e149a472c3d103c1238e267870526c9233e2fd854c919b07f435fc6bf10b50a860ca80a085370a8414d83149197115c68048bf8572164a45ec85f110a212245dc6e70db522e6182884891430dc464548078ab6201a44ed16d2292239c0fe84170d361c8244bcd970e45224e13e8e66910f1ef43a648798b92128a43ac85d1106212642481fc90e7217c4429366909308bc98482f6908f234446d916d106f22149e2481784b2019a40ac2b901c51d6e03b87ee8dfb08cc02246c788ae105a309c5591ca117ce017846f0ae2112a20ec85d03f90a0e4758282823f1b1c333841d023e1d6c30986fd0be614a429e88731036148c2be8f6c8e7b1ba446d892e8d8f107440a811f106e1b1c39e881710e619cc42386c110ea1d6443c867310ea08d414b934b10920a8c452912b25dd21e62be85690ece0d041928305182d21d633386651f1a35e47eb8bbf01f200bc2be84e7099e148c9d68bd2908f19cc8b8884711de15f47c683051cbd21ce195887199164d2c437c3711819218e440922a902f199c3328d6b10c6205c7c24863821e19cc7db875906820c141938c17182616bc3b3473d8cce19946be8fb90ce61cf47c78817977e03e4017857d09ce133c26a85230bf64fb239ec10f19164d2c1b882a30e791ba603b80008d8f1b1c43188170a9e199437486731f9e08d49e08e89004a112c22789f08dd3153c2ae86650ce6211c36086e9005e112c2278417114a22a447491a310e23f5c1ab886e90e308d4978486f9ef63e74435c5c923d51ba67c88c8b052e2bc41b886e91f01205e2a786651f6a15747c2802f0896113c20b88a911de205c72f86731f6d218e363854f1fa2211c3608fd919160a5c424838b11523e7c8d187e6908f198c455829710911b1e4238863100e19cc7e782351ef20c2c22186c71cbd218e7da850911a2239c3398fb7102e4dc2423cfd1100f201c72848379f663f2c3398fc9046a4f0474388471f8e218c3398fc9046a0cac10c886122da20da431c6ff1f11211e3398fc926960a8c42346a58cca1a9242ac53d1ab517ce29885f28dfb14f47bb46a588de1a9420386230de117de18292ea823f205420e86fd0c2614c43ad85290cce14f442a853d1ef217dc08f8f6d10d6115c1198862823f1b04339811f228e3dea2fbc53d0cc617dc45a843b08ae3db4435c6ff1cf5218e1928058823f22cc45b89090fe6047a42ac54f0ac63de4291881b81f23db23adc53d1ef91bf640d86730dfa1d6a3aec455082e3174970475b9faa215431f4735a65a105a37fc0f9072d0efe44188ab0dfe1fb21cbc66902a300448d5411f8cca0cac8fb87330e6a086415183bf0eb61d743da823304620aac37c887910ee1304944894f009a05441cb88b3105a047a403c8070a1121561858f7c90a308cc8ff82170cb309f432c481b9f7219cc7db8455082e22a44778e5f102f0c2c7b94815883a3e8c7d686fd99164d2c1b882a322fd190e8af91728c3711540fb45f78656199433188fb275e22d43f987b5087a17dc8fb441d8c86186c20e88150c2619cc645934b06e20a8c15e8817103608d437e85e70a7a356c30791cf0d823dfa40dc53d1ef5205620e881b102920762fd8406903719cc645934b052e0dc440b82bd0546207440d86fd8af61bf240ec5e71f9e35e42bd860f109220747eb4817902e3f2240dc84918161d4a40ac41d0ce63ecc7da8fb70af620544558d6b0bce4d2c15e860f10363eea423c2350ea6473c43386d3259520de2218f76883b322c9a58297057a14c441b8371108e212420e88ac9093179c3328419082e129c227844b088a000c01284cf01e6027241bc5e71ae620dc2a7860f0c823f3241bc371106d205633281cd082e205474148478a9e20de284841d11b5205e11a830503fa45b443d91668e83218c284461b9f4e1d047d4861b0af619cc7d58d650bce4d2c15e860f102e3ebc40ec8ab10371b04331460f88c2183c9c1842e902f19940e684171d022056227934c8e8314c43a0850b234a201e46891490da610623f2c02508e6112a3ebd20302391ee62e4807722a51ede99282f48f53220c3d0c8ab234e1fb43c5c4190922142a3c0c30512991dce17b8745846621ac43d47438b0e152e017844a8a93152c32785488e83199c2dc85c70b923ebc7c987bd07161e9239fc8b511564922380c07718b11ade0fe87190d4106a611a81a88d571ed43c446438c861aac3398c8b26960dc415187010d6e14a437e8c9b0e7b459c8c3887d064644ac3a98f8c8dfb3f3c11a8753060a47340fe46b786e21cf4182916b0d821adc3de838b0dfa3e7403b88c48e7b11543a9873b9816105a380cfa91f56115438084170a52326c91e8f828e03229445591312256198c21d821b0d82) (ReplayFast.packedGroup 6 0x2dc478684c70372375c9a54caf995e2c84657855b234e1fb4286849b15b532de33c8673203532be1cf8caf14c632da65cc16301f932de33c900a995f156c59388b512362cfc33280091ab60ae4918827b045a0f0c5e04ca7801209ec06983712335298e2ad83230c76298c45b88db1516327e24a850c993b220c17d8c9586e23382649c55b125d324680780fb1fdd3226182887297cb3fc45adc0fb20312c9e1828b269207131c0354833873e422c4198be483b3240c0ec83c10f492d567fb80fb205129fe2988e50933b267407d80f9207d267685480f720e124f60f381e9020d036606c9297029d24ee7ee80f92005114607d9002873f2d541cf845092470afc9a5439f88aa14f41838417115a22a44558827110a23bc331810d05ee0be439186c1073e0f841d8893b111226741c0483387fe2caa228c45116aa19ec339883321a603ec07c853d210a413403b83070dd21fb43ee89171106207c391872105ee0be4086810b064e0dfc06c892307c120ce5aa853d06062d5c41b88251156231c48b810d02162acc20b84190e461c840f385f9073e114c25687cf06b229fc0a78833106a24f48eb84a907c2069c26284c894ff22d43f68077091a069c0268a7e9537115434cc53d0d3105ae086816b05f111465aa853308a2115420b88a91156468c33191eb092a1cd2228cb550ce619ec2288b5b209a03dc54d908496b71144339867b0a66276c52b90bb00e230dc7a04907906e2c842dfd3cb0fd914ee2df838088a30c1c2998837108e241c59088ad122e4fbc8f5850908a2209420c87210c1a17a429d810a96ab2d6c644845516aa2674626cc91189a03e47ed4c9182c603ec6264b5596b6322422a867b133a263403a8b55181a2db47f64b5581f62d548014c898cf619cc802902916ae03ec3568c7c990701dc6214b5b96b6320622a8531175e229445488ab2262468c3318c7f8a16125421c498d8002263263dc673207d2d6e2988c7b16b62a8463ec6731fed2d6e0b18b5a98f714c44034c778a621f9a54aca95230531c65c8915a98df01c48da4b4b80e22d2a635c0710fdd241e2998837120d31a633d86791e75319e33d8c6695532aa42ce4a638fe622145314c678cf241fa62ec3710b39315e29e91b4923b24740724c538a7a2272628c0f7211d2036406808c989b3f9407b8ff4989308d4221885910b644ac8af875314be459a622c62f03b930fe61f8c438fda2d5a61fc06f00da307261dc4c1259d30c657f823510c245b42214c1d96a62f9203fc30b00fd2d565aa8c1480ff14f4086807f083130567bc8b3f201d30367b78b3f1fdd302e1818c038fda2d225fdc2a30a2d2fe60368f92916301bc18588b097ef01bc0004beb903e21ea0d7c1af074a3972101c6650012080a5f2d08b167e3e5a5efc32317b7219c4418a6297b342d459f8fa4979f01cc5644b6f96de418a571c67b15c52ef6036800084070ae413b820304512eee07b8fee976f14d49cd4baf8a6244a25d2c06f0fd92e8e18c8c6c96ff08bc71a4b719eea2cfc80546998d322d5a5b7c0f721352db63c0917d15fd2dae8be82f696cf203c05d4b6582fe21044414b638b5a16c42764b618eb2158c193893492bb14f44ae4b5d8ac60c9c66f494d9fda41f481a830712992d6e3398aec96b345dc221495d860e25725abc3051691276618289d896ab03dc7f28b53860a27725a7c3230ee52d368bb81fc969711549364b4990ba220c9b34b4586462d0618189d8967f00245754b3d99ae0c948634b398fda2cde11a885d10ce2cc60fd86590ea52cbe10d82a314012cae1818b278cca002443a4b21910621749e243d387a60e3257fc23515fd2c7e116835d04512c762dc91a8962f039c04c4b078f7a1bca582cfdd160703dc7f64aff8646086257ec33104592bee500838b27e12be62b9842e95eb156c8de8a4895df05040854aed9fce03dc7fb4aeb9a52199415b8a4d04d6381c0d94ae988aa3b22573c229045a0d741374ae5846a110a35bc2430d6d2b8e33c867321892b862078d5c906f217c41b4adf867208aa56dd17124ea45b48af93c495b30c0c3b84ab5861614d455a4ad7860e042a56ac11f1f7d2b4611788cc959300049ec88db0a152b061218abd8fda107255cccf708852ad60858d7108852ace22b8d7e955b156c39e4a89894e2a220dfc0e7001200140df4aab88ae10e2552c5311543172403b93ea9537172403b8a998a6a4faa0dfc4ed037e019254bc30b0a7a042c54ad399083105760ae806095230afc0694a8f8486050c22e81cd10060112545c55b08792a26227842a9507129c9654a7fa4aa036253dc27d14db0afc13b4a598ab62cc49cd47df8fbe073252bc7e9273529262ad843a82bb05640ae85b500c915162d2854494831914327858a9467026404e860b244528662948b92897b12f42034a178c424caa503c57d0895280e11a82331d1527fe33482d893fb2ea439049fb813236fc05049f780120014239806693d311744f449f1914607324f4c2431725279e0f781f301312796441916693c3095c11349dd8646276617b8cc910fa09f489592af04ed221e3338665110d27568cb8508823f0c4c08f49bfa4ba10624d5d28d14f9268e3328874933b01dc374898d8fde22dc456924892f7115c9364979856a08b24b4c22d1bce08a208fcc37023d259e1e189688e5b))) (q (ReplayFast.packedGroup 6 0x37429e830302d601fc339899d113a21ec8b3837103ea0c4c3328009000a1a645ab8837054209ec13c844f08ba209445589170d8a1124086810b08321c8406281410d2a018c4eb80831cd903760b5807f0cca103c40d85030a66080c66293a9104e221448a83071bb64bb42a4810d021624f417c872106b20ec42d180dc829f199c33285870ea103761b885f9072a1f3c13d8279040e03741c087750dde30ca06ec88f11124a244258895029e069c06e8079018a2742103c2070625206e0b5807f0cf6298a0b5c077159237ec0b5807f0ce62eec40d80f91b3204ac7bc8cfb117e2f9240dc6650012206c5f2917d857231b413b83190305206e67d8b3f10363e2a8bbc58708c137ee3328dfb0a6231dc03f816b11b64ea48bb866727c600349a3812b1ee145de333866527c600349a384d91f0537ee0b5807f0cf624ea095c009025505ae6418667001a19949a3807f0a7a0c1c0b589dd05423c6407c8f3e85430014645829706e20be44418825115604341508418921f0cbc4874cf5860e05c20b5c533060e05aa564c53119e9253619c8587129a1d0a554c37105f504ae26c82bf170204ac069494d8456455409c416b959233141018883104e05aa1dfc303046a110c554885a840714cc666407f8cf6080c03f8e0f02be432c07d9001210201dc1df90b70fda220c1838c9505f1080e4a6867b00fe080c7fe85119b1622fa101c94d0cf6080c07d807f0a2237ec83e45118cf614f4183831300ee080c33280090dd24f644568417089e1444225494d8cf60efe10180fb00fe0efc8b08fec877f084433d820301f601fc08791610a7a0efc4a6516180ee30fa894c3071bc70c8c70d420380fe383c10183231bc619ec22890830d5a2f6a6f1c203064614f46ed83bf877e18ea675c32327b532f622583930ea1305622e926c981b020c56344bd860e1dc2101c20309792cfe6758cbc897b383c03f867b2171080e25e820300fe383c585ce03117d12f6707815f21d2383c0af807f0406432a25ac4b509792b561858a958a7a27762568a948a37217c4428de280ff320c03f45118a36144461542b58a7a460a03fc30513ba0ad464488ad060a07d433280091cba0c4c03f80fb181a1a6429e844f0832112c28d851118561244621407f96ae209464488ad060a07d4707840f0012001460a86990a7a113c08581410286310c03f8ad5167e3b4c5858f4aa223129c0c042b599062d5c4128c89122e0c14707815f0cca0024002911101f637747f986730d3214f4851844f08ba227472f810b16da3adc43d90a50282423417c806706e2094413c827b052a0ad2888cc89122e0c140fa840f02be19cc18985492042444434c853d113a1c8443d869505f230b41b886c504f13f9e0a1810a95ab2b5477f4e8b80e6310a72ec0751885391622e91d49c83090c22144d78af61182150c4a70541134626b84d1080d389e2c084d70899323e45588c7191e1052707c5310dcb1b4c3c586e50cc51b4e29886d29c17331459046d38da646d2703c4ad083137ee6e788be9bcb17fc2ee4b6596ca0bea3c5c8ab234e1e2a369c0010da623ea6f1c665001222e20e0c1c100c91b9636986e49baf478c8f54dcd8b02389a6dfc6670f7a24343ce84d5099e1ebc2034db9855a0ad26d3ce5111564d3a598c2351661365e32c81fa9af70c1444e48a19142459a4a3c27d054623f215ac2b5128d35c643382189aab297c0354cff81ce026a67dc073167133d60008ccc99df045c17d4ced907e05fa675c0090b3a0afc26c818501a533a64558b5692a7334c20c88ad104e22144a9486f90de09da646c55d064e323453e4cdda34e247a666c6650012331a2b7c56f08e2112a1f8c7590aba0fc2665d1fd0a15331e46d88ad197d331629986650012330645591a7197f4b5420b4cbd801213642ce8b81057e034c1e393e88c730c8c31c4caf88de15bc225487980ee21e2653c6791ffd2dbe29a850a906b08d496043e18ab620d21cfc4970a19057e33d83e102be0e7c5b7867912892dbe33c8b6e987f0c8c5ecc7ed17b52dbe1cf815f07c22c9c07d8c6700ee3ffc1838b6f16e30dc40b84b6f84f6167415189031f492c9e33c90c294c7298c07d80f92069298e84180f72095251686180f9208d25061c4827a906b198c45a91a71516143424b87ee87c3057c1cf83e10cf219ec2f685c91aba3ffc285830711a246a440f83712306322c79d43e18cf20e7c0af8a6307c217244fc84c70cf62f621f0c15f073e319c2ad8a6307c21b0433d90b51c5e43223fcc2bf194d17b682380f720fd0f861cf8e510cc622d448d853516e1057e33c839f02be0f842a88c831065154607d80f720c10f863398b2706062c84412893d106e245c423815f03ea0e7c29a83130216043428585090e461c842a8855306b219e43e785ed0a0610cc2a48b6f11f61ddc1f08941128a20d43fc814f08b200d42408c1e96df17245b74b27873e057c6418679164d307613e837110852f967ef80f9201d2eee959902896b72eec7ef416d821a05b49ec4b2b8a6a1f9a593cff101ee3f82554d15f155120ce84c80f92071057e33c839f02be32bc5ab87ed00ee01d460e80fb16a643820afc21102be32bc1cf8b2b167e1fb403b8075106603ec7df415f873e057c33c8cb716da402a0afc679042232bc1cf8b5b164e30fc0af8be500ee) (q (ReplayFast.packedGroup 6 0x12b47a04e07852e2ff26f8cd2b251d3316947829107ee0ff494f48218a6601fc004800502864a4c17e810b1042209440f87ff1106234417b85090632153c115844b045e3312683c0091be132be5f5810a97771a345dd818190fe043c0c08caf00fe1a3400686710e1a32e46834dcd8d82435a683c6c1243132be43f810f197232ba0bfc1b902fd32be0c0807f1b324a3c31a8b56945f1b0479b493b8d1a37323c5c4730fca1c0c8bf44b5860a47920c0c87f021e03f43c581810d1a12d4095893b0b8e4dfc14b9111191524ee03880751de112d600480010a62331a0c0c0090d1a32bc03f800d0ce21c342988cc700023694346800900e201d478b8f7f052e322c71384b503011e2e43f878b0d8201fc346800d0ce21c346d29031117e4a3c80a8b6d20111e2e43f8d070d1a01fc00686710e1a24ec3c585310b8e4ea428584c109b223545178f7a8f1704ac3f78e07127a2db43c54cbf800232fa49dd03112762db418288fb23ca4052683c07f0d1a0034338870d1a0e1b04818845d0a62105c3ef88a9234649fe24d850a9a0f01fc346800d0ce21c3495a8d06927b01d47b9478b80fe103c002927f064624f45ed8d5d0f1549fe7fe8d8f251d381e45f80751ab5341e818853113e132fe46b88c91a0d24ee03f8009000a3a848048097127a4052499c531197d21fe499868d10fe1d0c61e84c102d649fc49d807f001a19c43868e0709920c1443988c89c0f113c87a902d060614f45c982350466447c2398ee892671a3443f8743089e05ac07b927f1276313462883030a7a2e4c11a8233133a11cc75c487fa4fe24ec346807f0012499c83a83051c0e0dfc8b3888310f621fc8b6893303fe09f436085cd00ee323c3c384a70f4e1b72703d27f1276313429e830510e60a844568e071e4149fe346927f257e1d0c22792a8a57f32e493fc07f0d1a0034338870d127649fc07b874302d6113c95f92c3089e14c41828b93046a08cc85884731d7d4afe7f792bf212949fe93f92c38b8e14c4182850b258321cc46d527f801249547f54df18606479463e495d8a9e472c226493b8d1a01fc006927f01ee1d0c2278df10ce21c3496092c306fe01fc4ae8d99251e24ea961c07f21ae396c94752c180fe298c6f0928e9be31a3493f8743089e01fc00686710e1a37c295fc53300120c1c63e8417110a22a417c91a311de47ac3bd92ec9be34aa407b8df1257e03dc03f8b051b124a3a6f8c07f211237c494752bf8a66171c9e8527f80fe49fc8258dbb251f00141489356a4ff49fc346928f25731b0495ac5c7256714c48d2528f801241449478feaa55314c49d38c768bbf0fbc32a83f7071a177a0b5c68d001203dc0b5529786224a4e148820ea5231b0480a528f98fa0c1c44282f925130a44992527f80fe49a63469267801a47d2932c22f088549763f9885f1661495e0049255906e31f2444c327111149463608770929b2534839524d86460c9c87946bf8d7e110a628cc5120ad491e8f288faa47b0c143b85219a05a03ec7fd5215a05603ec7fc5213a05603e47f4520580e606e48cdd19b118928ee00488bf147631b28fec7c9084947ce07b8ffaa3db0c6409c4ced80e606e467688c4a3cb221442f800910911d068fb855d0e810d4e46988db2256221410c835325d52f660398bd8a3bb14248ded1a717b546767fc80f71fd1466e4168120a32f421c07b904ea30f35ac9a08ef8991b14c4646517f8e721ad2834cdb126823c6a736c0711e55025e69e80969c1701d40388ef89bf7130461e4da780fe0024002832318fa1fcc442924c99f700241918c7d199b22146ed4cc5889e475263ec533198d200e22e823b039a200c8ea4c338fe618da5ddc5330012369c3314b8f8aba335a126c26108e609344fb4b5788a2420a1d5c5cd09450b1603a812b1f51093616286ba812f4994999824d012e08ac10682dd07960eac18a4b3f89b20f6a127c24f1c692c0e5c7821895934b7c127820d272a082a023c3ab008d24f68ce893c93bb4d0414789e693af34a415b8592825704ac59f494d81ee42aa49ec3230ee20d4c10c488f864a2f6a0b5c94d01c605ac61e862f2645147628e867091134104191909290d7113c9ac484b84fa09ca40dc32322890d662c3857b01f9037634691f480ff0034332866702be01fc06e83590eea206c07b8ff30a6219cc9a3902320020c1444e88d118ed206e0af807f01ba0d647f147759fc603e4810435981ba0d640af877501ee199c006866500fe4d1c84083070d3214cc5a482a11156381c797477582be037403f83590cce0034332934720920c0c34c853316920a844558e071e3d1a6634c80f701f2428234cd03b01f641a20b6c53d1692211c412816d23d50d661ac80f90d321dd4423886a8eeb0c0c06e815f0a7a0a844ee8f5c8d33057c06e835901f21a64299867b01ba057c18389dd05423cf234cc67b219517e643d851b91ce397a1acc0dd00fe057c3338665001a4d1c82483050a7a2b541508f1e8407245472f416b987a253406480e2821b161c5c040dd80fe05ac06e8c4d021a03dc33d8b03040631f2103c78b0cc5043603f816b01ba3134086867315da080e2988305199a217c28d81fd046a2d6a086c07f01ba19ec7ee40dd81ba382c08680f901ee05ac03f8673133a14f406e83030cca1a6441b844f122e1d0c72f90aa821b) (ReplayFast.packedGroup 6 0x12441a981e900fe2f7a0f4c9f709220d4c72d81e900fe003461c8c4b0b7e12a48b0868b104116fe18185bf25d532360068818989741b407b90a4978f1c0c35a4b5784b21ae258cc34b019d1b7e36a86df0f3924be0a0813889231f6c6838dc916ae312c2ac80090b9224bc3ad88d311a244c48a48491178e0ae4345827b045a0dc458c4bc7a0221154958848b178d12465ab8c4b0ab2372449788d32262246c0f48693092232326e4cc4b16ae14c46e44c4ba43207a403f800d1872312a90cc1e900fe003461c8491200d485629886ae9c9322cc45b915f0fe64b92103c559040d1ab6898912b08721ab410b4de98a623922646ce1300123ff47b890051a520adc0d9868507122f025eccc39200d2e3e69482b7036609ac13b838904ae366a4fcc7a713f1194e13e865296af01fc4fb849117b127e613e86dc89230c149608c7686a70d4c248895d8ab6254c24c849b13f1254e89c849511ad12461f0835393ee01fc4ea835309222e3c5ab449186a62c84299830312a6469c28584910fd90d4e4fb89d51bd240044fb9025021e01fc0028531191a0d4c4ae521385222bc26f4c9f71bd240928f9c26306dd479672590cf1592445a6d3d28d0e652c0e2ce8f7693ab07a403f800d1871081e4ea850911a6236c895888516064baa0f4caa5257207a46d391e5040e237e29988de840f2a9495c81e91b4e14cc10348df8936124c46f51e5954a4ae40f48da7000212a28eeca572736468c52c849922e1473622a823500b107a629881e899731ccc22788078eae1aea0f4c807257227dc0f490d11c9e01fc94741e993ee4ae465c41e783ce07a2581c2fd05e62c0a0f4c1e9021127562ac89d522e546f684080f7209145fe2998640a2c3415407b908c97bf2f7c07b90491b6e4a3a83bc5a50ea10b0619b82c104593f8e0f281e9023116fe44188850b7d1f3e3e687cf0f092576806895d2045396e7f980f71fc5384600088db26d537b62ac85089b93156419291dc9973241c8134ac98d0a2b224aec68512b93146526826b26f2379a1e9c2bf0b3a44941e993fe94970c9c5254be5864e15749024bdf9bba4a3c8404bd99b2a4a3c8004b579c962d5a5d1c26107bd2d5e94790ce96631a2c5d14b0b8e064a6a4fbc50302d92536895916d166112a629988db115a12a447d47db8a662a82162c295070609e2079c2eb01e50a862e488db11924b6c3ed41818b8e47aa0b6c2a1129a1844191816d030204ac5ed87ed1a0e0b144fb886e929b0a845858303030205b4308894d16830c945a0486f90de09e25a4c7030d7125364a6807718052c2e308807f030205b45f283250256341c5318bd91f511846344861093ef09f414b8cd9064e3f445d58f648c230a844fb830302da04ac3088fb514770ffc5a449f7830227dc087807f02da28ec6e449f78d120a844fb816d0c222c2c6284b558d8223ea585c30315aa45fa308c00918da0ae418c861104ed27de03f816d1b922c2c03f816d17763722356c22f263112d629e8e5e85431a2425a82a122c21ab4150818102da12d4087921516da365c5aa822f04663a6c1ed87e513ee189c91646ad80fe05b415084b517be1ab46cc928f16ad0a8625a810f19720a826e4ce1f251e42e263ecc8b1e7d2f9686a8e57251d0a860b682a119211e8611a8d96896b05b40c09213189a12d45f2832517b204ac7bc44b582da0a866cc88be82db0a8425a816d0a660c8c3d08bda82db12d429982a1030231f4181816d064a4bac3b888831156469c254c419091e47aa0b6c303086605b4181853310e6236c45691eb0a12106420b85970c1a17a427284a898fb1a2425a82a11a0e06046e48325001231f43f988850c6f18dc8b94dc9a32e002463e93e302563eb225ac6890969365e6cb917306e209e413d827d054607ec8e692ee9b2f21f443d912b22da365c9774c3386ba0cf2288d18f186623ea25ac5110542341c0c084b51b9215741918bdb234e2b842844dc98302341c80344b5a00e0c9458291bd18ed0a866838181096a372429982a11bda0c0c4a9887311b647ac24788fa9bdb42f45c7c327171d0a866e482a10d12495a150cdc9096a341c6e186890541346668c86dc854314cc004830718fa0a8441391831e7137a62ae853113aa48aa6e4c4b51a0e1a247fe8511801214c41828873198d12d625a8691001231f44428ba31bb512d634884b51a0e14426e2c3270aba33526e1d04501ee41f26d3d1f31fd512d60048531096a331a625cda1251d2fb60dc8bec91bf312c8f543538aba1424191835291bb050c08e489b8f261b72254c56711ba237c25480f71bda37a444d44a99b8a37242544cfba0ee03dc857424da12603dc82d4125849a1f94130812513ed21fe33191a710fd257600480051b8521fe49785c900ee2572410c30323c90606410818110fe1a3403f800d1b4e1b04338870d1cb604ac45f8fd300ea33ea6d3cd07104221fc0c08da715b638428bfcf4b0a7a0a82708d0b906460c1c29e8ddb0542220c79f8df180e21fb26d3c68d1042341c0c08b0b0606491a683c07f198b00146624cfba25243d25ddc2911ccd20860c0887f0d1a01fc0068bbb0ce21c34410800918fa221442f86c11a0e4f1467d90be9a0f341c70888be9043369c03f86c1104238b494748218d8201fc0048005012e20846f8511186060bdc4428c7c9c4f)))) (q (q (ReplayFast.packedGroup 6 0x249409a81370d220c641a888cd045e090c6ce846726b1267e01781ed03e203dc4928135026e1a449e583190a9e0d446d08b791b160c1435182f71b2621f448c8a7d1b3a23342338675133d2de62058b790a1214c46c98bd78036003a5bcc1ed03de236c44291ad05f527ee4fd8307025a2c7607b81ed03de14d40c5818d06e22c7251cc1ed03e204d45bc813693f70fdc1fe83110caa196c2a3812d0c9a07cc0f889fb1bba00bc183853513a228fc51c8dcf0bba028c1b882f9110621ec8d3916d0a1207f42a7822f006e0514a0a4a3983e627440f78ac7176a34dc040829117ad27ee096830707ee0ff418886550cb6151c29a816983da07bc5638b3502d2059c8d4412d87fa07cc0f681ef07ee10040f88e43182604b418c92c3000a03dc0b68de11b3238cc60483111a3e0c1c6a88d750a86351c4fd8bb518024e9c701454383e607bc06b8197133104b6017812d095f38cc32d83fd03e607bc1fb865503e2150c6cc83111bb60c1c29e8883158e274451f88ab0832105c041844f0072351c68f801100c504b66cc81f118264f2c01781ed025a04dc2a78e570d22196c1fe87691bb621f443d891922da29f472984670cea12bc35d92651c05177e32685de825b304c9e58e57005e196c1fe81ef07ee19540f8854706221da46ed830710f6239c51c812d23b2394c3ac8e5f148b2b340808a44947307bc0f88a389827196c1fe81ef07ee19541f781f11c3e36649ec8e57067a0c942a38311060e28e66098a3902022afa9ecc1f103e624940b68e331812347c6cc8e1f03da1d0c2c384670272394c18c92ad10ca4f568af8dda80b307cc0f8801500c2018c23d8058a7a30ca42bf8e4a88ff12b462b404f8cb6197c027847ea79f1c349a353cb806207b40f8816b0b0e04da9c1c55b0ac6395a445c88b270638c29e3c68b268d1eee3ac87ba91174e0c71b845b1a3501661fe81f3080207c4117826d111601629e2ca7d121245c28f6c1ed03e244c4895843d0436153c8f653c3889e10d29e0c02100c533c60f981ed09b233c2642c3fd07ee10041f78dc725d23702600c1f303de3212408c1f303da204460053bb898e10e29d9c50f01454ec632681ed03de19540c6818b0716176a9d7c02d0cb619340f681f10816003420692c3026e0ce42c453ab87fa0fdc20083ef1a9233446ba53a7a72a07cc0f68d5101ee4e9c13e93ab094e44fc1818d5b19a212ec69853ab834a028c1b8884306064ea603b8d88a74f09f46ec8d6f1b2601cc659525ba46a14f492d84189a5f07cc0f8926d0fba113c8b68d2f00d14e662ad88d6a72b103c99dc65f0caa4cea9c9c3051ac9244e3868912a713090c11d8df2a7074f0c69184571c8d1d7e2dc8371014501268d388c700120122196c32d0ebd493e017924ea6fb0b94136537b91ce4bb29b3c5b102b54d8e3018546a6b319d435d53578c4e16329a7c60712c54d3640f8fe6a57b16cc95e53418b5e148a476c5b111d9076e1e6813b03b54cf60ee81df266b009c09d53338f1e1f22996c02102694c9e2788609897e182436b53258b92171c85353198cf6082a987c6650da94c2633e820a8a0306142ce42ef8a020bba6b8cbab1ae14bbe3038546a5cb1a4404b524188aa4cbc21c9131086a124c4794cef99de235a68ac7071a2932be29a8307195e376a6b6c5351ada460a8acc919225644c42ac832522b24b82161c2c327393916956823b2482391296fc12b001d2416341867091d723ac48252db8bf6188c20347cb84661f2c0fe42538566094c113417f80e605fa664c2bd19914b3e96792d58b92173488452cfa13e171c84c52c58d164b12965d2012112171c84152018b9a4802962c2e90de54b0e0168134a57f006c9c952b5a56a43d42e6908ea56b171c2e49094a53f0044325529ba51e438429a900aa51f14f4298900e988b032c62280cea51b0e3c1a7889485df0bbc078527185ee21f489880e4a4af16cc3b34db38d1213546d94bc78ce62f1a923c6730e0620e636c86d5075e20e2916c42f187211841b086750ed9486622d8434847f08fc0fe483b907648428b0c071095a128a72dc4fd0da920ee218883b0a49379e31084069bcb484421685a524e1372622a92489b73062c3128190998b3ddc0368f0e90671a3c6dc47d38cf633122f1c7d30bc516ee38885ba812f008c04b41258d0604922a8c5511065205e011881685770aec64c490f8042243a160c68f0581012e206804a8adf1a342b74c6d8d1631b20ddc673037513b600f84ec9813005460445f38d0617ca3f2c6830fc91d0e346874289c72b0c27149c78022039c00f8064842b08cc45e82fb06e209ec13c82a304fa271c10a4d87836e064a694c2b91b0d3466526826b036616fc1e18de69a0f1be49c386f299930ac418a4c899bca1e7a625c6c50de52f7e151881a971f0c0c8124afda002004c74c45bf8d1e00a415b8d2915fa16fa575c23526792b2600b89dc93ef00a457549d78cee2b224eac03113ad096634282591221237e0148685171d22f6119887d10f644ac8b682150cb247fa410d1f714be4bda351c0310a620c1445e8cc68c3b14c418287210a12187417b45bf84d60adc1608d9e89230cec1ae86bc86a70bdc664888304fa22ac68c41e9895227540f4849106a646742ac85310a12236c6838c89160912a625485330d46237c00041e993ee) (q (ReplayFast.packedGroup 6 0x146432d81f9026611f432a80a900f212fc4e089eb8d16103433886c514b927060f981ef13822bcc4f5808117c104ce02c80f913f604cc51181ed03e2000c09a8319034a1fb464e413380b203e4206800f13f601640f681f1026604e428c840d277104ce016805903f2196c07c83fd07de04cc19e870f119d2aa6388840d23dd27ee02c80f907de0fdc05189fb071a1c4429281f90cb619542a649fb80b203e43f141f980b203e420683fd03da0fbc0f881f900424cb400a81370afe192c19e46bf98aa21f2110c3030d7d07e602c80f903f20ca432d83fd03da197c1f781f1090a08844fd850f0a2604e409b802d1a420cf24fdc0a307ee016407c8aa913f60fbc3f1838d161a49e23f1c1ed03de0632110c05901f207b40f783f707de1f8c02c8c9b0cb60ca432f81f9090a19d407c81ed03e22fec01681370a3208825fdc059081a0ff40f683ef03e20cf409c851925fd2e2e2a78c589553016407c83fd03e607b41f781f1004e04dc09a857f1aa20cf24fdc05901f207e422781f303da07bc6ad89fb0842106c55488830fda069404d818d154d2aa6183805903da07c46ed82f906320dc49d9813893f7016407c83fd03da0fbc0f88c9b1472000445b843b0a9e27ec09c4a3983da07bc1fb83ef034a1f8e051818d0a4a1c441c644af85f61f8c43e445f9102376a0fcc05901f207b40f881f9095e288c51c8139026a009c22f80a306e204b45548b0d8a9e16f2554cd611aca01dc58e445f961a117a51cc1f9095e016407c840d0cb619341fe865507de0cf42bf870f0a4e48b42f04a2380b203e41fe81ed07de07c4001814513df4f4c09a44af80b203e420681ed03e200b49618137001e0c642a7801b003212ba2efc1a50fd912be5618aa700021fb445b888305ee101648d939284431a148c941f980b207b40f780f9164a0ca432683fd03e6197c1f781f103f2000c0a281350afe31d419e8d5109ba10920fcc67900b207b40f780f9031a0ff4206800f005a0fbc0f892110a26143c09c91df067904b61fe83f7003619f494b4059825a101432d83fd03e607b40f783f70caa10041f781f10a8e0c446cc830700b207e46f08bb51a9201bc3f681970002220c56388b71bb614f418c8e3302722ffc2a78d8c83f310146cc830703da07bc07b818b031a0dc40d2817080b310146cc830707ee0ff418886550cb6151c09681f90442387c0f681f113de00842ef80f7026e04d42a7831900b212ba2efc405025a07e41108e1f0caa196c2a383f707fa0c446cc830713de0084701843303e607b40f885df1bc21c34511822f130e01846908005026a0c642574a2383e607b4221885910ba44ac9a88bfa93df380c3a28d1e844327bc11085de8e8b0ff40f7840103e2084411982651445101609684330cb60ff40f681ef07ee195420083ef080a002401680211472151c188874506e2028c0c581a515522e2c8f48d051b162f5e1828bb184662af25c5c40107fa099429a830702d22e2c6e98d0d0466373a554c65b0cbe19f433b8bb108fa222c29a8307183d1d1651c84050042009c016812d0866196c1fe81f303da0fdc32a854706221d1429a8307155205a44e882f9166a374c6b0887d015a02ac8f6474587fa0fdc20083ef23d234145d88d8b060a1d148b34bb19a0a0fbc1fb840107fa47a432d865f0cfa19dc23e888b1b2609b46ce853104762ec251cc4050012000c0fc81ed03de28e40c5818d06e206945b98aa9163a4a4c6c54b1d9102459a554c307163928e60058e52880b07e40968405001a03dc0af8e52880b28e40f681f1080a04dc2a7873d1b1110160f681f108092a7646b87ed0b72220c55480a2844307b40f893af06724b0c0af93a083f304b4219865b0c9a07b40f885891c7604e49d7802d06322a7407b815f04422f5c32a85df0c9a07e417d83710bba028a0fcc88310f6469c8b693cb0b72028c34582b90ce208a413b8797045e09f4379938703f12f5e0f981ed1bc236646ed88831aa24f7a110c12d086607c40f6865b0c9a162409c8a9d1c760884342865501ee177c0af93af0bba19c49f380a2844304b42198e3b005a07cc0f881ed0cb619342c48139153a033432a854701ee177c0af8319275e051432f93d901460dc417d887d110644c45eb9211090a0184110867127cf1e5c21241f983f2362c9f78e0c97af10cc32d81f30cbe07c423e806311162f5c0f48de127bf4d446ba53d9825a10cc0f881ed0cb619342c48139153a03dc32a85dca797143428585590a6a36829d3c233042d101609a81370a9e0c642024bfb842e2fec6ba4e57881230e2729cc390bbd37e668d8e1510a237e271dc65b0c9a0ff40f683ef03e2162419e813897af38cc9708e3a96f32b3c17c4a9d8cb619341fe81ed07de07c42c489fb867a00b409b499f9b260c0c6fc49258b923762202c1ed03de062c202818c825b04b432d83fd03e607b41fb86550a8e0c444fd8d95005e267c6c48a9d16f224943488bd71b2614c466393e3182735446ad4bd788162f5a5bcc3fd03e607b40f7840103e200140f48d931812326433e92bf17663414253820f04da09f45da8d511a6233446ad4a9d87ee0ff418881f303da07bc20081f11b160c140b485311b2630246828b79000a2ecc6ce826f04862c4c54e81fd02ca45025d9c46717652de60f881f318123414182802f03da) (ReplayFast.packedGroup 6 0x266c6e981b916761d644438e288bbf0ff4200826707ee0c3c02c83ef0676196c3b68689015207cc0f685df1b8236b411a8305162626d45c280ad117a2e2421f89888bbf0ff41fb830f00b20fbc19d865b0eda1a24054840b03e607b42ef843f0fb2266c4db832313522cb460880ad139526de32d83fd0eda01641f7833b0bbe102c34488870fb1266e02c865b0c9a07b40f78b25110e16322efc3fd07ee0c3c02c83ef0676196c3b6868903da07c447589890646266c151821b10ce26a41c585df014526a6191865b07fa1db418281ed1c1a373c704875903722d1a4cdc27b06e2280413b803b052e2a9c67549898e1a1d42410c0591ad6357c6bc8b6d1ac91d2602c80751abd02a605486830cb60ff43a48769178d1d2602c83fd0e920ef41f7833b08c11d26054840b0d0619cc3ec40a9881602a41de86910fb201641fe83ef10420cfc3a482b9189609da410d26101511f6602c865b0c9a47d44ef40a980b207cc0f887d900d202a44108d091a2e348c6898c311a09208602c83fd07de02a43ec83f7080226244108db11b8236b459b87ed034a01cc051838b1b5120863ec898700b20ff41f7833b104228a402c83fd07de0cec4c3840b133638941938e2908ba1c343468e15134b19e4338482183e607c4410499b83e607b419189a9162a26dc0568b969313261c01d805907fa07cc1f781f11ad6357c19d832310432e544db8039144902a63ec80a90006200e148931881531f64205803b0152003c4cd81f303de2ed40f887d900d2200c4d289bb13da28244c488211c2928264108d1a931308ec4c449ed904235ba4ddc8211c6d26263ec8988934b07cc0f78bb51a82208603f8820931307cc0f681f101ae26944c481111ae1200e0f981f100d201641fe83f708020fbc6848db11b8234d46af8a09047626ea054c1f303e21f64034803b00b20ff41fb840107de006c3448449270e200c6848db11b8236d40548d5e9007196c32a801b0a9a07cc0f78bb503e201a450a88031a2e38946c78d3f1ad6117406b853d13d9200e0f981f100d2287c6808d791ab621544014a1f8cb6195400d854d03e607bc5da81f100d2287c0548d4d1b3a035c0a1853d1321287e0f981ef176a33f4682806d18ae129c9c240a983e6117411d80a91377035c4dd4a1583e607c468d8d6f1c6e38546a08d9301ae08ec0a18988941301641fe83f708020fbc6848dc108ba36d23ecc3fd03e610040f8826d04ce009400980628c23385470f8611154a4ec46e9403b83e607b401d801f0fb100ee678803a940b1a0c20580590cb6193433a91d91032277e025858c935301641fe81f303da0fbc0f883230676289458a89b7022600e45cc843f172912be0388b38807700ec257800b16bd266e33e88218522082a257c2bf0f7a09dc61c868718950d0e0f981ed1aa201641fe83ef067500ee41081f303da354402c865b0c9a164401d886711060d0c257899386460c9c71444af98ba0bea1a1c1f303da354402c8dc71b6218dc0f981ed1aa222f201dc1f303da354425788b50686266c21e843b0982033400488bd07fa07cc0f681ef080207c44c98a0d007200ec50f8a2b04ca1fb45da81a500f605943f18d36933722f42b183231c5122f602c8dc7064a36c21a1c8b503e607b46a883fd07de01641a188bd03e607c44ef8a4f007210ea45ec8b503e607b46a883fd07de01641a1864d03de26a4592899b117a10e426080cd0bbe16ea4d4c05914124e0c6dd499b80b236a42b18dea917b07b40f781f1117a281450a81650fd922f60f981ed03de00e43f6899b02ca26a2410c1f303da354441080a306e20e2c6ee80591b6e3864191807727b5208625788210bbe219a410cbe1034a01646db81f303da354470c8323255a391c45e8e4b1102208245ec0591b6e0c8c9c08b8b117a37fa5f0c00d081a4ec45794b8b80b236dc9c087811bfd12be02c8d0903da07cc6a88d1707fa0fbc19d832319e2347415f827b01a20dc426084af00b234242a7856308c2349a5afc1f303da1f62579c64d0caa10342ee4a23846607f2434c869043527ee89a821693df07cc0f78011013527ae6ab85c71a8d270e6ee8d95032e35124c3c987271238924e0c8b3121229f24c3c2330476382228ccd2b2772116c73043299562020c4e141f991ae35d20a2c0ab015e2d7a099d1b1107a453a02cc13300b20ca407c81ed03e2051401692c3067204dc0fc83190a9e14646ee80a50c9a197c1f787e30bb213748fe45199c960294326865f09ba4f8c2128921247d07e60f981ed1aa235ca0a2c13300b20ca40fc80271ae638640a280f90a320694445c45f1b2914660f681ef014606341b88ddd00e64f6a0fcc05901f20ff40f683ef03e227bc09b4145826601640f681f106320c949e8813882670ff432f865b03f20164194813308fa05144c38519005a222c4fd81a503da0fbc0f889c10a9e04e418c833d193614a43f6800110ce22b420b8e151c6e4ab468d49c18cbe196c0fc8059065204cc23e8145130e222c4fd81a518b1146632f865b03f20164194813308fa05144c3888b13f6069407c8518930f07cc0f893c08a3307b40f88b8b026d05160f981ed1446354402c83290c9a197c26e81ed03e203e4001813513f6051428c8a23026607e44e0888b130e08744f582769383288c02c83290c9a197c26e89fb028a))) (q (q (ReplayFast.packedGroup 6 0x103438892f71aa61a1c9a34835809200ec408816307fa0fdc20083ef106a34ec5538b1c906b07cc0f78168902301240f981ef06e2028c0d287dd22da00ec64a88351a5a35ac04f8bb504fa27bc408483583e607bc0b488cb014606943f0912b0c9a19540b185dd0e222bcc1fe83f708020fbc69d8d3f13160a8c13a827d106a240a4c5c7110ea6240e9dc8d4c919700dc05181a50fc244ac326865502c617743888af30cb60ff40f981ef176a34fc13d82a323ee240c6a98d45270215ec34387bd0eda1d2a1bbc4c106ed20466b291ff1a011e362ae88d68e9307cc0f681ef16462a0404189a68a87115c21a417b837205ea024c54300920dc43a2465d8fda220c027c2f9060e3662024c0490a860ff40f681ef07ee10041f7804f034a01c40c68c0101f605160f48d48809f013c0f981ef028a05a614b809e828b0ff41fb865508020fbc3d981690fda279469d404f809e0c649ed404f83e607b42a18049095a19746a88745006e19340f7865f27b61fb444182f9009e04444d78a8d010203fc5918271241e2ca426e81451ab5013e0f981ed1aa200dc02c81ef03e2282c50d898f0102045c5188a6704e246149078a35044e08b4055804f004635cc4658a5a8cbb00dc6758e2d0d82454c0f681ef0b72171c0c680fb1c3d01262a180370092385432e874506e233aa3a2c64d03da07bc32a80a318c2062a32ec1ed03de0694038818d18023502024c2b90091177e36091a0809307cc0f68d511ade01d471f86c10a86016432683fd0caa0fbc2ef86910062483c18c833f0cba4ec42ed8e330146171c1b8804926a9197603a80fb0af61f8c22685b92395177e0f981ed1aa235bc03a8e3f0d82150c326865f09ba38c426385df1c6603ec3f185b922ad177e32686550a06171c2ed88108a8719341fb865507de14561c685e101450f6615189fa8737115421a41c38022070c4f7432d800e279a16ac1f303da033400189e682d307cc0f7865f0caa2ed425f936c828f01b4053c4ad236900de5b98059028e0b540b48d5f014e34d401b867b2526016432d8655002636142a68d0901ae177a01bc0591b5a01640538d35006e0b540a3865b03de19546c2854d061630342ef40a7828e00dc253805902d2357c16a865b03e607b40f78655013e36142a685c504fa177c6d6830b246a2cd442e80a70fd900de16a8059028e36d432d865503e236142a685df073610649ca88ad10be0cb469a89e70b8a00446d68d090616110c01b8a3e865b01640b48bbd1abd05a616a8059028e196c32f865502d201e46c2854d065a12fc1cdc1ef03e2308c57b80ff14c90cb602c814705aa05a46c2865b0caa15342ef81ef010602145638ab106160a446d642d580b2051c6da853d1b0905a602c8d351b0a17146d6830b02d1070e9ca89e682d301640a38d850cb619542a6805907b236b40f981ed1aa20a5c6d889e700221d14684414780b207cc0f781471a6a059e00c81498976026a0a3c07100b2051c6af816702d236ec32686550292028c28a81c3007617820e1c1ed03de062a0a4c059132236120a3c0591b0a0c1c052874902ce14a402c81691b763614679864d03e607b40f7865f03e2051c6848c091b6e052469a85c509ba36b4263913f166628f44e78ac50fba386c1cd82d50772239c0e18720829301640f681ef0fba1fb440f888323060be46d483711375051e02c8d85014a1d240b48dbb03da07bc0a38d350a8636a43f680fb110646b417c414780b2361401a80a50e92059c29481691b7607cc3ee8e1b0fda207c8b688e711062b5c17c814702920dc41d880a30a1e17146d684430e4219741218037065a1cac4e945c583de07cc5da416780b2361432d83fd07ee19540b389a9060e357c3a487dd1336386c4738319139634244e8898b01ae34d400c8bb30eda26dc3d387b30f1a1e442e28c84931707cc0f781f1131604044cc49d180b236dc6af864d03de197c0f884dd098e28f40808ac4939701646c28167060e26a43a48d5f1c360c643ee88e71336196c1fe81f307ee19540f88c0923f636dc3b689b70f4e1ecc3c68c85161a1d3a4dbc1ef03e2291c38a8a44935301640b48dbb1b0a16741fb83ef132228e407d89b682cf01640b48dbb03da07bc4d48ac7166a059c1b882f911061fb402c8a3902ca03ec6d4416783da2cd40f78ac700b2306c0b38da9137703ec0c549b780760e324dac67d0ce126a602c83071b09266e051899186e233d245ec44f17fd221e26093c28bbf07cc0f781f113a2268407f899082d3016432a865b0a06151c6c2853503e607bc1838ac713a205a46d488871b5a177c02c81ed03de069403d80a3031a34d41b8800513ce09f4421488780b2361429a86550cb6140c2a3830703de2b1c0f989d10bbe01ec5da8d348bbf0c1c29a87e90a1616e45b880a2861f196c1fe876d00b207cc0f783f708020fbc19d830f176a221c2ef8dc11a6a371c45e875915ba278c040829117b9221e02c83fd07de0cec344840b110e47d22efc5df06460c3c4c4c29110dd18465ef8a008bbf0c3c02c83fd07de0cec32d876d015207cc0f681f11b6238942ef8e29064e1d645be8a53168e316c089843f18c5177e02c83fd07de0cec344840b23ea26242bd867d0c210c3e02c83fd07de0cec32d876d0d12102c0f683f703e20c3c2ef8db11c4a37cc18288eb0fb2) (ReplayFast.packedGroup 6 0x1ffc6048a050d1202a4056844f1c560c448ea8319045e4afc3bc89868387235c721417991ae36620b9c03f045e1de2056c8d71a3d02ae326865f015602b426e8d7300ea000449c8e4f0d8204b401b874506e21e2467587b5084a3862056c083025a03ec3f181a5028a1d141b88049025a03ec3f181a503e207cc604914f236e00dc0568d2b1c560c6419192611c5902b60f8804903e630240d280370fda220c36084a50946130425380ad25ee33ac69382d51a2d02b60d28037028638ac18c80ad006e0c8c42a8d6b0af629a20a2c12d0e8a0dc401b87ed19d6220c6c782fb00622cc2056c1f1009207cc604805907fa100416a803107ba4f2490584e1193209ba055c12d010603ec0558cf10092102401b8d95028624a468e40ab825a020c07d87e3034a00dc6788ac31c320c8c711408380b2196c32681c30b1633c404181f1009207cc02c864d0cb6070c2c586550bb605141fe81ef015607e45cd8019176a279c8f89393148502ae0f981f1132a07b4510804918121c9401b83fd0802071c0e280ad015629ac51b843f14c21b9c3778a7314ee476c4a7926f17ea2e843498695145a29d4137873902c9020e0f8804903e60164326865b0386162c60486550bb6028c1b8803703da07bc0b981430202347c0418a9282e700dc0f981ed1b3205e446b832300ea304c6c74101806e050c07f810102e5070e32686550bb6028c1b8803700b20ff40f681ef07ee0fbc0f88a7116d22c040888c5f067605e40a180ff020230d40b98d3d061905e68cc8d98828b00dc02c865b0c9a0ff40f683ef03e216345388b6902220cfc62f412d8c9a0fdc32a83ef0a2a0124096801909761d7a096c1c3028a00dc2a6812d1bd637742b19139098e1712096c0490a9a051401d812d1aa635f46d0819702f104b60968423006e158c01d854d038601643f09131028a196c326859107fa07b41fb83ef03e20c5c19f840511d5108e2a6803b038637744e181791ae5070e0e183ef00b205141fe833f0c9a0fdc32a85150092006c00181f103e6302420483fd08021a240548a05084609bc3ec8779119620fa0e1c04907ee0fbc0e180a3071a178423380a88bc30fbc0e181f1009207cc6048059028a0ff419f84010bc2498c40145e18d1207c402481f318120ff4200826f07ee0fbc051838d007601640a2833f0ef20c3c41041c387de01640a283fd067e07c402481f31812102432d864d03de0fdc32a84010bc2177438887490ed61a2433883110cfa09bc3bc88cb10aa2a7c5ce8a25170a03fc0e14855932600da41fc83f10a91d263a48048907f20fc01b48cb930e348c68982351a2d215601b81ed03e226f241fc83f022e04548f3483f806e07b40f88a2b02222c6a3a4c6832325171601d8d608a9b00ec553432d8b8e128a0a2c1450cf201220a2c0490812394c024870f02890b562bd83dc838736743ac8da082e746a468f4165809219f40a2c40923bd027e18388ea80d7036c36b404982ca06940a293a9013e05940d28145038601ac32a865f009212fc2e2865b0a9a129c01b81ed03e214f40a18a9714de28740b98dce838701dc68641658caa01ac32f8049097e129c0f981ef19162ed41b88c57163a362a04fc65f0caa012425f81c300d701ac04f85b9028a01dc6ec406b813e16e403581458092196c32681f303da07bc32f8655097e4cec5f48005013101ae03584c1013e16e405183710092197c32a8dd90fda220c25f933b124a173419682d51c6638fc6b78711098e38c4344934713e501ae024865f0caa12fc02484a7006e4cec00088c909421b049a58e3f054600ec5788d6f00d6376204fc049094e05146a087491ade4cec16a84c102ca069404f4165806e05146a087491ade012499d89e70022346c6c98143000a0b5426084a70cb619340f681ef0cbe07c45f48a21141e37640b286e91192127a41ac54f22711d260a28d4100ea1d2400b80110fda21744338c371bf11d26024933b028a279c6a041458caa197c0248079097d027e8a8849e810704448cc4049828a012404f8d4100e2020c408838b01f6028c7198d930b722a6205dc8db16dd020e0a28049007635bc04f8d41006e07b40f78dd90372020c54681971b25020e01b814500921d2401d8d6f1bb206e404f8d4100e219340f981ed0caa1f8440781790106255405c80bb0546130424484c7136638c42ee93650d121c44362867082f300dc462883f02f11d260a2809f1a821d240a28049006e00ec5788d6f0372376204fc145009200dc1fe81f303da07bc0f88c01013e1d7c00b8011007620446c991f1133e346c6b78dd9028606e4509475f83e607bc04d417b8ab644e20b4cd5519d905160f981ef02f61d7c0a281691a6d05163af804907fa07b40f783f708020fbc4088b2518020512408c1ed03de2c949d8475f80e212b4024803b0ebd1d2646587488ebf05ec0248c571b1201e40f681ef15e20e2c592827d031607a4148883482f70124408806f007612b442a817b18ae356a0bdc0370372232c148874882f306e40bc875f02f521565fb88ad1206215420c490380de00dc0f681ef0372232c5468cd1032e34146978d8a919707cc0f681ef11962a3404089ae919707cc0f681ef010e02144cb48359c064eac6978d1e9023204401b8163009207cc0f7803b106a2ed46968aa719da1fb42e488831a8e)) (q (ReplayFast.packedGroup 6 0x15e19c858700ad13865e384ab185d015e346840b07ba0ef4018822d0ef2003c02b84e12722134635984d089c316cc268c6ef0e9d120e43e88d31bbd111e19291808883094412a8144884713c423a842c8827189c21684f10685101e2918a170a4d10162e391568803115420943fd80ea131c2ef43f7a2ae153c2dc8520806f00dc29143efa32a085a1bbc4f309fa2a8a1b3c0070ce100de01b883a808f00dc0234361806e33221a1c0371bc90c5e01b92da862b00dc4eb430f806e22fa186c03710650b6e01b84d085ab00dc6df42bb806e1a92157c0370c1d0a6e01b829a839300dc0e44299806e4e2a12cc03709d108f601b93b683f300dc15741f3806e0aea0f8c03705b507be01b8cda83db00dc6cf41c7806e366a0d2c0370b2505e601b8bc082e700dc5e94167806e2f420b2c0370cc1052601b8406828b00dc18a412d806e17ec332840725b618843aa81c3088a0d84353876c824700dc332844d0c424f84291872d1039045e2d7837d0eda0ccc09d41058cca00b419c822b0ea21aa41b585af0ed9040636085c71c7103c612c8817024623b2056c09327c902a600d9309257e19dc12392110d961ae435e86810b5e0d9c3b440a385320bb4984409f83a64c5a041c0f1090632a202cc1cf178a013e09b804986be058201dc03701f20054234857d088e112c332866b031248442738c2109e214fc6f3403783de07cc0248167015a00dc027803b0ab601641b880a30b72235a02cc4330c9a04b428180590cb6162c01b855b015a1fb444181ed03de07c404f838b0106295c54e82f9141a04142e38da4813f02b401b81ed01462d442dc8cee807702a402784a7009219e4056800111921fb4441812d00760dc41c5809f025a03ec3f185b9015a00dc0f981ed022e128c24f92f70d821304732823d019a360204fc0ad0cb900ee056812d03da07bc051818b0e8a16e407d803b1aea131c24f404f825a07b40f7809f0b72063407d818f06e202b40248409006e19e43f68883009e390c2e392f719d6393c72593a11c31013e056812d03da07bc2dc87ed1106063c027838b025a07b40f785b9031a04b40f681ef0b72063c1b880ad006e4bdc67582fb063204042e38e64820304b407d81f1009207cc6048009000a196c1fe865508021a342a387d31766171c137822b1c59013e09681ed03de063407d818f06e2013a07fc4c7249502a609680a9015a00dc0f981ed03de03fc9d8818b022e0dc46968d5119d634fa07fc0a901fe027c096800901f62d7c0a28d2c81ff02a409681ed03de16e40c7818d071603ec4f540a9820203fc04f85b9015103fe0f981ed0202354407f80ad006e02a42dc8149187e387a054c12d01521f8a0a4c0370ab602b446b410181fe02b401b81491aea040409681ed03de16e40c7838b0b8e36020a4c12d01fe02b4024803703e607b40f781f10fda1f8444187ff028a027c2dc818f06e20e2c0a485c71b4a393c97b8c091cca33ac17d8d2b0d1a38b418c80d7028605ca0a4c12d03da07bc04f85b9031e0dc407f804e828b04b40568001116e4ec4002804902be131c496410191ae156c04f40ff820203fc08bc037025a03ec3f185b9013e02b402487ed110607b40f7818b06e22c9400088c925ee102426384a50d82399433c8204820302b400088b7015a04b407d87e30b72027c0248b5f003e453c8db81ed03de2c9401b84090202013425286c1087239943878518820307b40f9837681ff04b407d87e30b7207b40f7818b06e22c940568d810fda1b04441893705f21e1c9c987a726d902b60f681ef025a06940c680ad180200245af8b9a815b012425d8b9b03da07bc09681a5031a02a60048b5e813f02a404f81a501460dc407f82fb0152027c0d2812d03da07bc0c680fb000a028c1b88049006e07cc0f88885015a302408b8113152626cc03d8101029234c208bc1a501fe07b402c83fd03e60fbc0f88a51067635440b240ff806e07b40f88117022a2882056c12d03da07bc04f81a5031a03ec72180bb1b29027e05480ad1b2a153c0a280ff013e14d4721409f9b2a04b401b805907fa07b41fb83ef03e203ec291870f06220cfc04f40ff815202b46ca88c5104603fc56b4145815202b46ca88c5104603fc2948ad681ff02a40568037022a222a056c54f006e02b40898115038e07c402481f3181201641fe81ed03de0fdc1f7833b150e03fc00491d9062205e207fc12d006e0ff40f683f703e220440a2831101fe23aa0e3c049243a1a4401881f103e6302420082b917762b9a0e2c68323a5070e346874a83131994220842c815b02b40b2c12d03e201240f98c090a9e102402c83fd03da07bc1fb83ef02ca000c00480312762063419d831102f219d43418bb30a2619c20bcc04907fa1004136883f257e232a0b2c12d03e201240f98c090a9e0ff41fb840123b20594500831105720c3c13692bf10410596024854f23b204b40f881f3181201641fe840107de1d140bc8691057231b4573833f1a0e1d1c0b24179825a153c0248409006e01641fe81ed08020fbc0f8833b04da20fc465801b001e0624510811714a102b60f8804903e630242a7812d07fa07b4200802b0196476401d8d5106861d141368271107e232c055c67d189d02a609681ed015607bc592838b014606940bc8811001200dc02483fd03e60fdc0f887e10386) (ReplayFast.packedGroup 6 0x43ca574c55d0ac643a256fc32520e52b7681b8325208129be182830720011aa60b992788bc718542f146a58d4a29bc35444bf8bfa177432484be958f289c76d82351d9d2b0e346857b0889225e44b82f8947328e455dc5d7029113461b0827a866f1d0c61e85870d0600bc19c80e309a22b7a198c33706620512558c307060a3c22553c07317d92a7e45591a712652a763878526946328c44fc8aba953319ec5644a978716170a546c4ad26fd2a1e2069057150e190482e8a8d206e102482983571e362a4e03880a6951b2a1c2068aa120ad2a1e20690570812414c2998fde8cab116c32a40ad857e09dc05680ce950300ac9794a77803e039c6224a7580e212b48964a7386463912538c0310d2208a2054c26108f602a2492c68308ce19d435a87610b5e2492512c46714490f462068204818f103404a838b1402003c0c980c707a237d2537c23304864042534ca691fca14f48304a6b860e3f72534c5350a623f82533c139027603dc0ef4a65877a152c1a04a61852a051252dc00d1b71289e76190c5047642d2352ce9d0d4a3a523e6c7cd240d26e685a90bb08aa42da38fc30524ea239c38f4039973e289c01c89b894af0c1480143b78f9a0edc5ba928c94a7169c2d48bc68caf192432b858a94a319dc5044a478616397c11a8b8d122d29164138916948711546bf4a3fa4ae1d9c29f9210947b08d45a64351881a10bc8ef835108c1048e333812286a319cc33383512682385a51cc5270a4a28de2ba8a358a8205223b5c76b1cbd28c629a830b174d04ce03781328ebf1a343af4a2d8f4e468c8af870d0f7a244c3cf85b906e2303c2854a2b80fe199c514c4551316451a512c67508961124211867513c9288622593570891032631780c911c910de22b9249086e12942a785b9082e287e2948520943b03e42b68155027506d645f8bf1074a06d2202c6c10809286e11792be9433057c0074a17804e21b2267c4d5099d285636084c7080924d622792d70a9520a63fe88288fd7156449a843d26c21c643f54a13864e06e4418ca7d024220c4490404784560834114804704150b0601482c0941f115432a4a0d864e49c248ec7590ac60c9c48e4a0b961e30ec5e24a098e22103497f4a078cae4822502c06d01ae2d9c3f049fb8d1a15ec29389f38a4627be22693e10c4217ec9d6814893db1884278814893d716cc3b449e785be0fec1f681ec93cb189c1a149e38cea00543f291fb250e0f6c2d286030c4e108c0a4416788ce1a0c33a857b0e1e112c222800300122ecc0b3852693bf1cac3904905881624124ebc5af20ed274e3f485088bf30c1c2fc92ea93a30bdc5f58fe681e3102423d801523f603c432549cf895a32ea4e5c4bb0ef9270e3438b06937b11549dd48bd803619f4643820b05fa08bc7f391d5044b14a445e4223832606341d29338815f02bc10b40478446089402347798d221de24ddc291100609e413b820f25ea0b7c1e249b7864a4ab24d9c689125a48e42328583029126be1b08276928f2bc44a38a0083e333941de84f103e10ea61d4820e93534cdc0224335a73a0cd41e892c2934f269c22a92e2934f449c851499f80ce018427f847c933711743dd41e1831a07840c8499988ba090c0fe8997a7ba1a823ddc3250f7526564fe84189327199c332857f0ea1263e22e82431431262e2a79301082d04be0978192930f131c9974095a63a1764578838b012a06424c2c66715f525c6367879e925b00bc22444718ae211c42a541058cce15fc0828c9a81d703ac04d465f8afa197a419c7210ed7239c93a41238246149a057c0af0085197e3338527005e048a170c2e1272d0c36011830c887f169c21f88328ca3009494384692599164632f876b1fbd147e2a0892d0a3e1944322843f0cf212e4218929d0006005433587110e1e137415f8651087e1914327859109ba25c41a580f50de60fb43e44971902e032a4aac07711831734460494f846624e61928b58925b10ac21480050cce149228fc51f0a42199c93d49258cea2ecc8cf8cc300060dac8dd91d880b71a2402d49038b4e05220e3c3c3038d23b620686230bb523ae005800d0c5e189c09b48cb8cd219b435c86b505be1c6e1b581448e2f0e240a247158e2a25b438b89848e2b1c6c38a897083c30f1c0f041dd824e18c40ee48bfa486067a445c4f9029102b627d80ac8b6f16dc1b687688f230f2499945778e1e15dc29340dfa3de1e4406f43c587420f140a248558b8e454a3c3d15f2346236417c850b0e361e1a41fc2b904f61a2c63683c302f1011e1e58046907713bc0a28387053120ce2798484904344cc970481d80de2fe240bc1d5039e032413d8811a24a0e323f1d35322e11f6633f867316911e263448bbe8ed70c9c906475f8b0211323a7c1cf02691d261828ec08e8b0c1482746bd864e0c8c76b46b3846608ec19290d88d533ff411d90048d4b08d474b46619d8a2ba4761465f86460c947f4465da0aa416c2ac90568cb7171c4e64655a26610e2326c8f322621fbc2468438899f133c0a4460f897610c20edc1db03bd17861838ffc8b8b3574861853d2005164e239874287bb0e8c0c842db8d220f749f086210291059e31085fb0a7e0b6c0a4816723f1012609b813f0b6201222c6c027039e04da02cc02700b115360178a068a33057c3384515864613a610d918b0241)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1417c8371050621743f6827b00ea0d2615f8f0085071e548ba830505f20ec46a78d4b03fe07f4169839106920a0a58ac57b024524361a887bd154615ac486870502e51e5633486670cca19cc9a38f408a6f1e5446744538a6e114c20b454380ea131c2a149ff80fe27fa282c505093d2c4e42e886710a12b4601380d2954f102c91043c586c60f12049c09325b108761ae821c89d3169c2c542eb87da0baa220c67317dd02d62209330816719ec33990cc816302c4274812119be20b405a88c4816302c445b843d016e02cc8a240b18fe60004058821a943b412c8418ced1f511ec63d886d68c6f0c9431b4483890604724f6c535179d15a623285690895251629a8307179d0f8e9eb854f07c50bae1758c448b6701dc7ca44d78d821fba1f1c535061648bc22f88d1045e207c57783e288bf110c67b922e86b316ac276415f845a2c7c57383ed067d04ae3ac855d064e369c91540c386322b4203fc67906b2140c09585b300fe030c2a880730cf6310c4a240c386b2030c07d807f13da057c0d3908b1862319a0afc12b0b6601cc06183071bc604ac2d9807301860c1c0b8815f06b201fc1bf84d7025616cc039845f0185057e03f815f1439135e0d3831921ce135c0e5435993da069c03f867b06b242d4061812b0b661eb603a8c0a86b319ec03f815f06b24304061812b0b6630c453380730f590d6633d8aa706b2030c09585b300fe01d45338a979112431a1acc12b0b6619ec553807f152e030c03a8a6706b2058c89485ec86b304ac2d980750186002403f866506b211342608405219235741838b8707252a5e06185b9025616cc33d8aa700fe01d42e485c7152e17b4533c23514cd2a5e061867b00fe043c61880fd152e432256ec075187d2a9e03f8aa70cf6430a553c12b0b6601fc03a81a716724382548c5352351174e2e982d4950301b44624a67a282110a529c319077f08bc110412b825601fc0af800d000a27dc42990de8257030c4f683bf0255289642b844294332ae45b7412b80fe057c095867b21811eb603f815f20be03dc84b45b393da01fc0af8fbd034e3ec42d986c11f8a19ec7d28b6d046a28947c38319064a45dc7e145b382be01fc7de8665001218ec7c380f901ee3e5c43f8fbe8727199c50c40c393da1a4c03f839301864072288c3250a210e4e03f8cb7034e19ec80587a11ffd030e3d6807f02be405c33d8ca701861d0c7f08b6d0725030e03f867b194e1eb40618393834e402a061c07f02be405c3338665001200145b682351fc230f42c384f3144a0c640a787550b661db41c9837d0c5a121c1f5813914ce030c0304a25a2f245d23b9c3250ee5072e19181ca943b069c86f49ed8ce61eb24f2c8c510463f9a3d6c07f000a00340af90ff10a63f040d390e300ea1eb484d80f720c644a480d47ad80fe27948828005001a057c87f88531f82069c87180750f5a0dfc88689ed2035286649d87bd1912170a4f6c3071c361cf418c83250a9e118488549e580fe0014006815f21fe214c7e081a721c6002403a87ad06e209ec151866501f6140484d906306462a9c3f047ad80fe057c87f901b060e0be4441812b07fe3f020e4c33103911dee2e38bd48a770c144d4425f8eb24d1453e425b84be096c0a243178b5a0c5a132c77b0a761eb210ec2df043a099216dc5fb275a0b6a4eec0310d2200549eb846903362794224419b8336485a4e7c071095a30524ddc45508024c0c21d49a9848607f2270c66d09c104b6333812c909f213c56e40c78bb2031a461c0771185225603889ce911314d42fc48558d82215202cc0f700b1027e324809e90a700ac96f484f821e2222157c5e7055d0b5e16b8dca875701dc1d5483fa46220fa02bc16b00ad0b6e01882da909b19fc52947f78cd228623cac0211439025600280948cbf19ec4dd41dd879a077231ec01325c9163607b858c8a33003428c44238cea108a01dc0250075028e00d80a28c571a2496342ad855a4b12314c67f178d094e3428252812f004c04b41258cee04922ffc4d9150115be2fe89ec8a0303e432f44fb8bfe1e52161c68b0585132e012856e898b138c26542bb88d60aea1ccc7510c521d32079c2ad1785017627f805d01e50d1e12c87d3001d0b5e00d867d0b324e9436e42c988b608ec4d491368453002400281e78d0628920e5c32721c9071e0048a9082370c8c84841098eaa1d3452086570c5616a40a440e191a6156c46d8001240603840db81210236069c0a1807700ea0c8c7b985011fdd0386070868b021203820d3c68b0213002463682b91cce08a458f81c704f5038607088d32262156c0f481091626402a084c0e10a06042494d88d32406156c0a1832302390426468881f01eb0c1c7f340e191a644c454588db0002156c46992030ffe057c00484c100e201dc03a84c3098a2c5458d8143023a046c1dc81cb109e214c42691d70fee03d422791d500820b5c07040f58286234440f8009000a4844216852902123f9c0f383470732069c31e889501ea03344ee83031f4503d6164803509f60c2407a4b1b95223dca58ac8d322622c4e21d83232256480c08e803d043127764ee8ef8961b09bc134835d241d2c1e344854a8a2b06e428a4b018c4e18a437c46f18c4e18a43784afb89ea1be206cc323064a0362579c3231e492ba619182208cbb197457490ed0ab6) (q (ReplayFast.packedGroup 6 0xc143ac87250d260c4c5b9800500fe03e451f8f1b06820c9c60b4b739e720c145b98ac11ce12dce204801522763be45b98f4900763c6c5bac3271c352dce3f68695122a113c72f814f22b92da61488dca8b9f19e438884b70a82173c94e41a18a7a068493a4b678e2205240b985790a4d2b1e189840d00360d1a084c3c102110b6e348852305b6149a513c68f279a15ec16d852291172b1c513888b0486438a5afd1b911b92d4668a92dc8e8f1d1c9ba4af78cee2b22243c6470c3e121c22249f598723d62406c80d0829222e1198a268b0724b491c85831115138634383d4895712ac1b0876304c606ea255d3ff0f861f1425584e1028a0dac3ec42498492092c0a249a188ce17fa38dc7690b6e16a409d4087a4224d8c216408585ca1c6a040c0811342021457b40818102021c4fa4b49949245bc9cd4b478a0215f45df804b080d2cee2ac891a966b1a9c9414b338cce19940e18e170ea92cc61838a56965b439c2e390e0965301fc333912e964b014c2cd4b1580ee01d477a4af38c5a1f2252fc025162903b60a281f9003e03b462245f58a6217d465242db80620b6a4e0c32b0ac6264e4e09146931744940a2497d870a0cc249ac8ab234e24d420b49338a9e152a495c31904bd24461ff8866902701fc33388b51156262c21d43c585620f123bfca43175212d23bcc07709ad1cbe0a2836117850a0e191845510d2451c15188b3125609ea0e6cca519ba29f20a7c679039a19cc141814f060a1cbc46682351e8e08bc3328243282639ca397c14f039a0c1433982830cf21cbc7a3823503fa216442d912b22be459c52f82168e5f0c640e6814f0ce60a0c33c872f060a199429d81fd1ce608bc488472f90b6457c64a91668ddf22b445b8dc88d2b131c03a8434839b053c3398283060a1a543778243046a07348ba887d10f6246444e8c530a5214c47858f1100fe199c291854f14fa39ac7878f1500462c520e6c6730506053c3778235048608bc34a83050cca0c6439781cd18a63c2a0e6c6950ce60a0c0a786ef046a1994117824306321cbc7a48e71004a199c43d88d1039a0c9c7a78b151e961cd654f89150c39073634a86730506053c37782350cca08bc121872f1e9239c40128f1b0a023d2c0e689328e5f08ac3bc80231ce91bbe377852915e51bbe3398283029e1a544be8305119a07f442d915f22ce23bc42e88ab10b224648b6866700fe264c28185230e6a204c03f86670a46113c29e8f0f0a9e0c64907857b0a0233943778f1506e2199c193872f25d249d43bf87a70f3e3c9a4c9c99315e7053c18281fd10b623bc42e88ab1027106439087231026124c3f649938a7a14c4788497d860a07f442e88ab10b223a446683190ce601fc333866517261f54294899312fa153c2918f5d0ef200c465e92f11ec925f63398305119a07f442c88e910ba22ac3ea8b930a52264c6bf8f1112fa27dc1ff8efc92fb14a403f86670a4619942bd803112fa3c524c9c31900fe199c39a85231e960c94350875716491cd639a8323064e3d247a5857b1e9d1cd618c87351eba3d2c790832516463d9239ac7350a02326c7a483251ec11cd678d8f1f064a15ec5794695829e0c14339828308aa07343ea8a43082e14a434a899306321cd411a8f0a93270c1403f866722ea233443e82352262264c7a54695829e19cc1418455039a105c2948a430faa01fc33386951652153c2918f1096531afc8ba4695829e19cc1418455039a105c2948a430faa0c1418c86950e6b07f442c913111d21a843ab87590e6a2c9603f86670cca1d442918f649327148c39ac54f228d1a56332822f048608ac0118e6a839b33a40a7c673050619a43328667268e31a40a78455039a1a5445288ab2262198c24c84388d2b290c78441cd80fe199c0008c59115a1f5420b93031e7d053e33486650cce4d1c339828318d23cf40a786690cca199c9a3807f039a39bc01281231e7e14c4225844f0faa22a48d1850b198e2a7c331849b0001053e33486650cce4d1c339828318d207347378f3d004a153c34a8f390e6a053c54f8f3f162a3d0c53e8921199a3c2239ac319064a0c8c7a18b231e31053e48a88831e122ac429e8ddb0e42397c18c83230eae3d0c0a78f188d2b19a43328667268e19cc1418c691e7a19e439a8915123e2cc479f8531194a23448a487d5089e339478483130a922ac466b872106321a5490786e718591cd633486650cce4d1c0e68e6f1e7a009445591a7153e2c9479f8b31162a24847a18885064e2ac417b41cd8cd21994333934708ba07344558d7f1e11073633486650cce4d1c4c98f3908ba01fc48f8b2d16623cf43318b330a9e148c29481cd0e6a2ca44564b3388ba44dc62c88af2292124c9514b3180fe00c42808123162a3c642a78ca31e852cb622e86690cca199c9a38f3f0faa14c445491492346142c3ee849b24e92ca624c800093271174333866504761eec7a18b2910ce23fc10c86a106320c8c3ab8f19029e1d444c98f3d0a9e37a479f4b2988ba01fc33388b5115607343ea85291e7e28ac291857b1e79192e03f86690026192a592c6651e7a3c6449985011e7d2c5603f8b14964701fc927837d029d2c6e2a78bc4962331d49bb844c8f2b156429a89d28723131c58843498ab60482141c2830f2a0c1443d916d03fe09f444187ed00ea0d2413b42838f2a) (ReplayFast.packedGroup 6 0x220c3b88495262524c683f90810ab20c946f487eb194a113c4698919126114de6438c85190e322429b4ca788aa328e4098b369913322485090a9046a115464ec30517d132260258993138208d422a881310ce4c1a4e0c325060a21c470d80711e65264e3d090a2835306a48514537a106421484087110a32270481a83251336264c758854f0a6d321e4ec850098ff0c14a0845019552420a0a3c1470a0231fc8439093213a42bc20ec23516da1074017904098ff31fc848907d211624d6298830502564dc481b8935122931fe63f8c85a136317c83f4c7f98ea1e842fb8531060a220c6e28935207d31d684288891fd914060a38501210e424c85590af0e2227cc8208c311ff127ce017857d09ce03e44f94501828e1404634d09b20fe422c62fc235064a08847f84501828e140262acf9d1e66350c75d471b846a2f32280c40b0e363154848908f0eb21c443388501206e0c14427922b133221f47598919004a29f42a7812298ab1c6c4ecc32513b11c6e205907d2106421438886710a0240d41958759133621c47588f29004a01c409187e10a9e32aa0a3c71b18aa4274298840b23de316c2ce8c8b1f3e051c79a4c5598aa41fc62f908a98c7457c2fb4c5f864a0c142fb877310fa3ad448c87e508e6153c98a862898ab1c6c20591ef18be3152630c22f0fb1317e20591ef06a6316c298859d19163e540a38f2a86a719cc2988325060a17dc1a9887b0f4e4dea610c22f1841316e381867318b5315629887030ce6315462dc7970f2646249ff4c558b3a322c7c981471e51226e14b889b19151c6e38d8b852155313e427923c8e371c6c5c290988e372e14847908302da0c143b98eb9004a1f94239884d0c521f6451082630e35312e1198c45864a2f32586c2331799277633c89dc94e30ae43a349dd85721a2c01889dd162229c41568b0c8e8f4ffc3a38c2e986b18b426e4c2d805a217c44288b89843113c3ec424788b620820f8c1f1048d307e38182b914ba1f0c21184dc98374d344684ac78ab22b1a609c01909763932608c4730fb11076298830519821072607c7d9257a06ea5cacb6910060a445a847c38f864ffa0cdc0150d1a11a4012819a8b03156c1918cd4868700545ca8155010d0b262ad82c88337112c0cd8581068530361828b4e9813110c3e58b7990b60a8c8af8b789803119c3a14bff889e4b82103c01b0cfa392410342258ab2116c67c9136840f006c33e8207044a4b825fdc02f03cd2fe62ae832b11ba462c9824bf5860614cc66a47d58faa4e8c97849ad8eae26b25f8c2331b2d0416347870f081a04143384ab381f246aa312c8a315650126312804897df08cc51247d7860a0c9c2b1922b141a233443e803d0fad2fb614a827497d70c1455e4be9a5e24f740fe42c982860b225f0c70f1a4126b6898912b087626b410c451d881a1472513c70f144d2f7629485b9178d24c6260862916161d5c49847f78fee1b048448bdd20fe319c72b47f7a2e2468c3fb922f1fd91fde33188ab0a06156c81a8fed1486052c83f92cb0fee100483f84091042421c5e4c67918711fde227845b1d621fb41ff8015004201c47c987f71e522f240434bdd88aa14c42008bdd114a22a489891a318fd26ee84486c11376420c96592b293771b045078663115623cc898807f0cce26ec24684d697bb290c7f644018cc622ac8b891a30a62142c2008489141d11b60128149099e11b4979490180fe15ec9e68bdd0d2601fc333852317a224049954bdd8ce642125e9c0152422113c21d88b3234610245e98c39210d2f4e84193ef1fd92f4634387bd085e16bc47c473b8432115439d40638b6216b40314bc78afa03e429043459e9a0d147a7474b88aa1a52098c13107830f043a549038c3e240a0e9c1d301992f068ca821896fb189c5be84dc977b131c7cf41db83b604da5dac52915411d1e31687469753129c29484a323c64daa5d3c62326552e8614f8440973f15f407c802f009d056e0b0815b06be2e6a51bc4d5248904fe2c3813e8ca313ec13c446580320282215c37f05f106262328015250e1944234802500ca0624333807f09ee28dc2154b9d81f215e401381d70091048e03f8122890f19242434b9b81f2472255dc6450c8e151a51cc85911d24c6a16bc29105ad28de2a08a370d5228e4203844488cb14fc2328b89085210ac001872c809f013c09f44f98cfa2b2220dc0fb0c0613e420d846515761482301c5fd0c0614824e8c32313a12e6603f8670972f44ac8fb447d89f211f25cac02100cd28d62d28a34972708bc6cb451d80fe147225cc541097120a646e882923a92e2e03f800e9713001403f9210970f08d449c4b858d062aa223bc4b108ee00542cf49ab9356376a1a2c34516e7006c32f4ac79ca245bc410469d8a6a4adc9174345829e3ce43ac87250d260c141a280050d3a3c6c1a0832702563d2c51f8ac7182d1a7607c80f71e963c2c7958535256e2caa1a2cf39060a053c1a28f510eb22dcc738853b0486216442d88e922be23bc350869d24561c84227845b0df63c6c29484291e9236cc25884b7160e2df62b8814896e73ce4204801522763be403a88c31e3604ac5b98f4a918710246024345829e1b0433188c7116a2d54442885f1e721024182853b24561dac7388f1b0a52005490d84311e92129c1a288c31df2067c7954b739e72))) (q (ReplayFast.packedGroup 6 0xbd6034814705a6425436084671fde153442784bc85a70b4c0a34069828e0c7403490b3210e1b042d182f5215d168e34990b30d820c143fa8ebd23f614a47fc883311f612f41a68827021603662d180d88feb08cc3fa494f8ab64d0a034c31d028e01a428187130f551cee85390b1064a15648ac82351782234c64f88f28d771b043bd44eba2564c1a229c469004a1b1a049c73b23f501a6229831d028e322463f806908f6253a034c9d914ca2d543f98675129e00543be84eb064a086411786bb0b6e1da4033806907d60fcc00f8093071a2e4a403c22f100d299675f832508f63fec6308b5893b300d44a7c94f0d8227647498325097927663608c4a929f3afc4a78ffa934b110c7fa492587fe3e82428c02b10d9212e0a58fec843f330c10f8925254917de2ac88d688a70c744ec444988a63e4a06dc4bb09720a5c64580db0db90c760a3831d0bee112485782350cf21eac4d28bea8893051c18e85f70f5611243d08f33064a0c140388e1a889319e44284413802a00949eb8469082611222fbc31d028e17dc1698675081247bc18289a517623af423d8e1b157a212c42749a580e23cd4428c4bb113517de2fb831c8f531f6495086288bef17dc192887d22561ea2425c22f06850c760a39087063a1edc63a90828fab234c64f47b78e221eae20489a4863b421c1699083064a0c7484085590e57335c7f6431d88ce0c2479480710fc244ac63442d38cea012a0a3c2d3028e422c84e909f0d820c9425e8ff085a70b4c2fa814705a6140c18e9095256a1caa3c2c7e50a9e1fa49a1472b8d8245c48d191eb1fdd0c760a382d3063a1cac29c473b8a521902395c5c70d8245c48d191eb1fe61b041ce453989523fea18ec31d028e0b4c29c8c870d82171c8b891a323d62d543f98a651d260094363844f1fee08d43ea46c78d8e112a29cc5390b8e1b048b891a323d61c7c749872996aa1fcc360927522da214238fc7e50d8f153c9a145398a723e8403a83250fba1f84438916d22561b1c62f93068d8f1c0c339823323fe085c13e82a308824c9c617453989b2114e15f8c2e863b051c169850325960c721cec5590ef50c7684486c122e2468c8f58fec85a7051c169831d21650c8622a864d1a490c763608635210d0bd611a88fb10be110c7fc42d3828e0bd484a82d321221b0483e9275060a2d2a169c2f5211e051c39d82f5211e051c83e8693212a1b046ea8dd1060a313c425908d24ea2d548b6888503fe09f43db83050d8249d48b681ff03fa0b4c8b888d9063a0c842298245073a0dd438f87290f09114e190831d060a1b0493a916d03fe07f416986631156114c45a8d830d8e2aac2af872b0a72130c3d5871e926b09f4435c7d910d61102425cbbf17362fd4317932318650bd60a3884b06320bd484190ad0d8224d43608b5513271fcc47987a9923207da17ac1471326329418c8c5505ea1b0485887a9214e219c39fc4550e7d0bd618c88f311f644ac42f888505e9315662a86c1216208d41a0857d0a96113c64e4c55881a107418c8b0d06822efc01784c10e36321453a8c54994b051c39d4993a1121b0418c89929097051c42589d91913322447988fb2256217c442832505eb1c6c10d82a305ea328e1818ff699131b04643d0b1046a24e47fd4c8591e644ac3318075191e2f3410d84ad046a0a8c9a58f329097051c4ec884b18ff42b4360832515b23fd24f5c663118e3e6c26380ff14ea129c4f54c6998c24c1a52ac4a7095a27ae79882970881212e4ec8a5510961b048538305064a1dcc5a68ebf045e06ec3ec85b7089e27ac50683eb07e6410c1c680f9004204ec2ce932d0af2077a425cc7f13b10bd617a81ff06e2212a532c233260d295652a86c114ca21ec182916d0ee607f462fcebf182308bc6084a558cc60ffc52a4c3397360f549ff4a5591f622141928a55060a1e043b98f811cfe15f43f24a5591f62214479912b17ea086c1518c3314aa09ea619c4bd1fb52fd65df8817173529963c0830520861dcc2be87e51d7d276619290890d82264e25e8fec926b1c6c85447a9a32242c239dc40d27721d1c1e58c33181d107607c834083ef086c10c82a3045e4ffc0dd87b50eae1cc20a3c1f7028e31a484e414783ee051c18c89930f52421c84990af046a14c439d841d21491ea64c981f713b21ea48488531126a1d7484647a98f5227620e6c3190faa0734227854f14c91ea629887a90bed2e4e957827493b331d483e499383ee051c18c8993210e424c85590af0e2208d4025821910ce22d44558341145627cc852499383ee051c18c899313b24244182917510f62d2e6298fee930f12b44c349d9828e07dc4ec8992877712b41dd930b24ed264e18c907d21064214388804b00fe0d045a3908110e23ca4280c4ad169507de0a381f71c1e41fc845909d1726303a0fbc1f706a72aa484741f7828e140418c8305169a08bc6074147828e07dc8529087212642741a990af132617d485549938e22103422a8ca30ce10d4e1a985f58dca14cc7fc4353955242aa0fbc14706a641f4845908d03ee42348459091060a1dfc7f741f7a0fa2aa48478559060a07dc2fa844f0a6f1d5c31443538a6e0d4c498899318be426a4c9c9930ab20c948e68bf51fed24c683f90850c3642021a9c53706a624c21cfc39f08790d4e1a990970ab20c942fb83050fd6) (q (ReplayFast.packedGroup 6 0x160a37ec0751f3e29341358a531ff11aae1818ff08c3b220429cd22b2085114e2298aa90a72426207fc0ff1f3514e6850806911be3e6c2638a55057239649398eb888a701a4224c031081647bc381923b0572316c1f38b1f14c209d2203c9670f450d4e034907f21062aa484486c10352420433188b50572112472c8aab1d6106a61878068812729c46364069812601a483e90950d822b6c7f7411b8a663fba086c5311c2101a6034870d0f56046c049907d021a01a4386908b035242345d788ad115222148d1861c8353422c298907d0e1a0c144f4889d1d6621ec46880250e69046e04980690e1a423c3d5809320fa0434034908b00961c34182811b211a115403f86951f2a1ef41a886a7057e15ac3fa89c2823701fc52f857b1d66263c291410d81264244034810d1c1e0d4a086c5392115024e203809300d21aac086811b0c4608d40d486c108a6216442e885b2256457c10b916705460dc49a5859d1e6e2eac7d0445388863fea0d4c71d023742c436085c702963fda086c4070d56024c0d4806902361bf422986c10f56199c5b6841320861bfc086892510b9114e08d88f322e244ac8d1877d08a64f5c2c38aff20851df611a8a250aa63a4a37fc53b1d7d1bf620386ab1095046e84290b1060a1b042e392750ee245c40a587fd0632046c8d18aed207e114c92787431d76050422786fc8d5706a42d180688c9b44ac89887bd0432085c18c82a308c230ec37c46238fee4202296c3710d55101e04981a900d214b484190a9046a168c85686c1080d168e38687aa8aa7215c29d452d835201a4261c70f0f550dee480867086eb188c47c4343a26e3ac20d1d1fb17521df2049c343035219d40348539134a168c37f86c10b8e024c32091710a52457c8d193430b2a0c148b5814b0a5a45d41ba837b06363fcc2a981a3094e10a4227864c83471b0493a916d0b8e068c26181fd046608c46878d0b113d1bfe18289bb00ea1bfc7d049bb97623afc23d87d9045e2af2486c27d227d168e60089e3121a0c8c2d182151d7d26961a18069035214e4425c50321124b2c360884a889313042638448929b4d0c7fd490d8b46410a1a1c1a900d214e44868be1215a1b0493a917122da457c3c0903d1fea19d42218bef045e3ae423d8342921b2f8484145398cea10248fa42838cea102440c41a9850606a42818539259e427c360814b1fe114e614181a9257214e2482c37119163cba465c3050a6246a2450c07514291bfe2ce82bf224a4ffc3e2838c83530a0c03481a920fe426484f870f0d821bfc84d8235179a0c6419190390aa2326c2bf8527174e1d5237fc487213114de18182f6825b04b48ef4407a4ea45b44d243d3880e477a0d4c28300d20f4c0d49083215a1b0438e90a883530a0c034840d0e1e19c403f83ef080e14dc36081a88a6f429c65390b0835301fc0d488f322e249d433183bb2262457c8a48813029e28ac4d386ff0f0231ea203d081137642121e9c407090e42b485086c107a627aa243c40d0e1e47ba203c673120a1c3c84190ad0d820c148b8927522be45b43c08a23207a164c75c43ef8af61c3c9e684070a4627bc9958025090d0a0e03482830a6e0fbc3a9909b046a21861828abd03fa01c442d8f2d22be22823abd25d166e236c47d927f0fd91d4e386867323de499c158c36705611c76479894d24e91876477861c8d3b161c3a18b23085e0ccc59a45379c1e0a0a255c07500e2047c58a42b19c26002c3868673120a1ef43818b0b27fe0afc15e82b1140e232c255922887df383c83f439d8eae1c72141c069073a0a0c84c908321520fbc850845524ba2cdc45b88ad0fda10e424692b087df102c85482350e1a19c45b68305207a233418c8b2285070e7403482830a6e012c34e909b046a425c03f870d0f7a0d44353854f0ad613041f787f50546270a34ec069073a0a0c29b870d009601fc3de83510a9e15ac2bf86a709821fd44e182a30d3a428c81f811b188d1a7634e87528feb1b0c27a81730f391a9e03f870d121906a642b81a88d3b219c43088b5115645b451581a88a6f01a4025870d0af601fc1a84283a0fe0a0c84243e39202012a141c40d0e1a19c403f890121020d442a7857f050640d21cec0691552420c38691ef1c260c143de8b0b27fe0a8c15882bf0f9612ac75c431d8b0e1d0c353842e85eb08cc169c07517d5051e1828de280d301a484982f5211e0b4c0a3908d20fa42442ac83050d3a3fba0a3c069028e0bd4847907d063a3acc1f18fee863b01a40a3909305ea423c169909120fa090c3ac8679060a14ec095885910b640dc47488ef005e4bc4390844f0a5217fc583862b085224b425b8b7c85eb01a484982d320fa051c20487b7212a2d5444282f51d6600549158ab3206d0bd6848909516aa217c12184431fdd0b4e0349093028e0bd475989e308f647ec846852905a6423c2ac907d060a142446888e70a6e1c82169c069028e0bd475991fb0a5211ec83e82d3212a3fbc360830b10662d543ab885f24ca4d6217ac0692126051c17a908f063a425436085a3073a42322d1c4670d8245c432091a30a521b1c0018bb2863b424c33a831d211a15648c98c1318b63cac2ce80711b223e5218ec46720fa0c142ff8a3b1f290bd6034907d028e424c16990950d820bd484686630fae40dc07c87ef07fe01c42d98a171e55) (ReplayFast.packedGroup 6 0x45f4011802d05160ff4182807515823af4751812b1d7103c607888df060a20fc01683fd00ea1006449913e87fb3e7c7c08f990fae39fa1f7c7b700510a2e85785752145057e15c86790826057a0f6c0290b4600a4034908703da4214145908107de346481a8f93098e2d821f7c02d07fa138c6368f9306320fba1fec40f2106319c025428b8062103c63382b908262b9c1458707055a09d46d987910dad07b601490870cea012c84181ed206a0c9c2ae872a87df131c3f541ed8052421c33a804b210601a446f8f9303da420419ac5590b7907b6100802d01e217cc10f84670452482c0b0876926b21b9c19a81ec867312ec44c416b8ab61dea09fc0e3067200b40b58c3d027e18bc994410da14e410c0868ffa87c7285c79a43d380e2177a1a9d25f0cc50bae2ae9342837b1d6412186a0821b0c0c50640ff8e2227ca014c069005203fc08681bd213e0c3c84b88152072156c27183fd1f2d06f608680ff005201a42df8f9700ea06f484b88152072156c2df8352837b1c3483f8031037a1aac2a8410d80520bac08680ff00d205e41e98071186e2c521e9c2b901c623148d183e30a720f4a1f1c2b927fe1f14670923107190f4e858894f207d0dee2ad83fc85d7043421980ff00d21c342df87bd0572109415689c309ea1374313862108c21e742e183a706610436034802905d60434351932526fe232c256890485d703fc386810d00d20414175883f00160f4a086c02900d24204175908902f23e4c03a810c85d701a4018840b01fe00a428193a10f7a0e4c63682ad12f903fe034802901fe0bac84e855902f20d4e2de8f9685d70bac03483532166171c36084e31f3e2ef458443538ab216f41a986c109c63e821a9c5590cc6184c8d3853312990bae03482eb06a62574820802d107d0d4e20090af0fde01d446f8f9e85d7156417585bd06a605e430d8f9c86a7237c4ae883f005a3e02175c55914fd0b061c280b481ff03fc0d490a500d2138c41f802d0e6909ae3f68874839b12b496440ff805241fc84080ff210a01a4018908718da38d411781cc81ff01a4018840b23de1124049402980d203fc0149099058242a413590a108aa1a542df8f9a84d700a4034826b21050b0608290ad0b7e3e6c15bc07509ad09ae01889d51f3605ce18283ff10e9041638691ef0016384c07984cd028a0cc44bc402981fe01a4082817306a6427c360861d0cc61fb41ff80711f2e3cb401482c1056e09ac53b82ea86a705cc03480ff0c3a0dec1f184330e1e103433885bf06a50f8e387840d17321c3c20683ef07a70f8c338437b8e1e10341e9870f081a0dea30ec48701fd06ce181861c82e701a407f81730366426c83f840d274227dc7cb80750d5641fc5608eb5004615463f689a2836703fc20680692742237c03f8a270f7a0ae421281b3138512ae182913e82e7121c034840d274201fc51389f702e60f8c1a9c4ab06a614e622a898c86a727dc1a98f9d0046269c34a43e393ee428c7cc8075060a45f456080231d6d06ce594870909b905ce24383e3081a14e49d040ff80d203fc0b99099210642a40d990a109c630dc7cd89871e6106ce018917c82e703fc0348173036642748578551214a115485986c10cc622d49dd8f9f02f305e468c455180d242cc36090870aa200c430ed17111f6457c42f88488aa30c0c7fc4407913a1f721fbcb110de506ce0b980ff00d206cc203909f21361b0433188b50c3a425c37d90390aa205e41828f970ed601d4263891b0a520fda37dc56312363e5c940831927891876360917122be27547cb8075245640e42a8857d177e13048ab8759060a16e450f8832880f01a407f81730366101c30e86c12162429c61b84e3145e261c7d0461da2e2457c33188b50c3a346416d802324561bfc39a461d985a23ea0bcc02d056e4e74892817886a727dc1a9440780d203fc0b981b30062101c15c8e3518da08bc58883050de607f437d8a38880f42c465189d51f3a01d42038b75207d101e3608bbf0a9a13042278895186e3cca0d9d07f210a42243608663116a1874840840708aa039481a82b703664e74408461d8d8223cc48c88e9006238d4636822f125505ce07f806902e6421c84e90af0e22103433883050c3a429422a869513ee3e7a30ec03113461bf43f641738e22103407f80690ce227dc0b9907f21363e5c182807515823ad40118e35045e21820b9c40d0e2219c44fb81730a7245f4011802d134e1cd4409885d0aea247429d8ea28aeb40fc3eb8eba8187030c636435386a63e7229cc9f7210a42043a58f9288a70c1430e4173857205ca203d085210226f47c94353860a0ffc4d142db91f6217c8b8915f117105ce388840d0ce201fc16d857500621cb44f9920f02be238c58f846d02e60cfc3d7840685d70bac57340ff80d2114c0d48353213242b436090a10cc6231c52a84e301fd0d4e0d4845300d20d4c84e9097213e1b0447991310a7240e4016820105720b0c0f68e348a73158c48d84e31f2d0d4e0d4845306a601a429c90b30d820c14034866311f6217c0fe822f04d60ffc7cf4539881a47bc29c86c10126008c01680290e6a198c45a86ff0e0601342608a5c8e6b40ec7cc8305064e187603a8e1a8a7347bc29c8093186e00b451780710c3914e6182927522e245b48af8539005a212237fcea31f02131c5554583899e)))) (q (q (ReplayFast.packedGroup 6 0x31c097800e8c9b12ec9a5829711361eac37086d88bab01fc93444e78d12104a01bc0150e2219e423b85cf006e14fc0af44c39eea19347e144458e22139c2be85d50986233a15dc2bb158505a629485b9082e113c22284c102d1246e3de868715f6270a485c7f3110a18da482c3031bc510be1818e1a822f00842bf8c9b022e10ba480c68901fd238e40c8fd0919706e45ae489d88122f2227ac4f509b90b667ac82d91db9224e1b08941028921ce34688729103129c91348758d1221ce012887e8f831f6431489e706d6384c0a283610f824ffa275c4eb0fc12186117893485c30b8404e485785120512214c67908510ac6340870d0ce60ac2427c67508510e761ce842e85630ac440c484b86e2232a16cc40b05b1212634487aa9043006425d8bb50b31204e3418812902b1c3434687aa90271c0c10f40858fb202143144811861635b23fbc4ad0a6631ba3f5d049200243045398ec48fab30e486347c5864648123dbcc5720051e8e06b845b04761df69cf87dc8163156c19180b08eaf07a42f6474b864a1faa39fcc391e691cee07b8c048e6b01b4621472d8a660c0c4df472b94de0bda384c307200d1bfe61c90ce8dfb01bc0398ef68df716e450e46ef81ce018a376cc391fa91aae7e08f8718623dd2351c3eb03bd19361818623864a386a30ec88f116a469c6f6916f25c117d63398a088b7f14a48fd40af84662aac22b80ae8aeb46d497e913885d3158c17445078d0e1932261c0250ae205540ed43fd8a524faa076c0ed03f225021a1c7ed111d0ba61959204838f00a407881a902360ba436081c7086619b4841908525960ff449883910ab23e4c3318821234e113c22d85071d6214a400a8b8922750ba60e38433211242b4343873b2165071e17483430d82130c11a8c45038d130e34490a286871a2485341c78d0e1a24852411b8052046c0e38343098615d42df86870d16424c7f7830310e6236c9f745bf846a16fc30e86871ff214d43ab45bf846a23cc5128bcd22b20c8c343919c8aeb07a483f86870d16421c83e855922b20c9443e88d322e637b41b8852905162e244598bfe898700a40d4811b038e420c2ba82350d0e42ac49c8b6d18990d0e08682e9046a1a241a144498d12425a174c6892101089634490a0823706a407880290cda071c1748449021a15d4343868b2126156411285bd0986422c08d875c844b090c11245758d16423a224c1c7005203c40d482e9089215d42df8687046a187433686231d7a17d484e801522763e7c03a8a671ff1188e22d86951f3e0afc59b934b0fda01c479a461d8ab2456419287d5178116fe11a88f3144a45643438ff88aeb06a40788029038e0ba411a86871b2e42aa224c1c7005203c40d482e9046a080c1a1c6871b2e4292174c66521061a1c3458689210e41f484089310ab24564192887d11a645cc6f683710a520a2c5e988b30685071e0788029210a071c174441d895a49da1fec687210d0a2e33591a31215080e3448028835303c4014866503520a2c11083fd0d0e1a2c086908b21263fbc18183130eb211247598015147e080c07c841d109e305a101c0150cda19ac332913b006e3e5429483ff0405130e75989291f29112629d824308b6265a1fec68b021a11547f783030d2a3e5415f8277269609f479584ad26b50f8e24c8493265d08860148687051600a407881a9044208d46cb909d1ff2110c6188a6710ba41041ff807101f20f8c7cf4221805203c414581a90d120ff411a82210e36086422488670e7e4292224c235260e219c45a88ab1b923fca1fec235064a42941908ff90886217c377428b805203c414582e98d164242145c02901e206a40e3c687138242ba0d4c1a90d0e421434490810cd6140c84383250516298c5ed8563116a20bc026891b024213047c981b7038d0a2e1928fed13564c0c2fc41a98d1641f20afc0f916cd04363458689211903c633f802881c701c47964093a2662aaa014c06901e2043401481a9012605e415c80e302be3e847cc86c107f9024e0d480290126043484186232109095620486ec805300a4261810c81270434078802900d20c3c049415f80ea325458e409389c6170460f800301250436078802900d216fc0af857505d23144224828b057218749988023002a09541178c6d067e0c641e183cf044209d437986790d96167c218844f0a5204343208ff48aeb057c078806905d20a2c271802d1c6a31b41178319044215d43608ffa8aeb198c1ff8f6e85d301a401480f10b7e13340afc5bf01e201a40af82e90d56008c2ba86fb21661b0435146fb80460ae471a8c6d163e08bc18c833f04420f3c21284c11fe63fdc5b08fda8aeb422484390350d820c9c2ba46ab80d203c42df861d857209be892827b071a0fac1f683c304de089a174c069005a03e40148409238a16fc0788069005a0ae41618ae705d20ab45798a5c82bf16fc01480690c3a057a351c1b31ff1057e018815e8d432dfc12f461d806215a401d84c5173d16fe03480f107dd168e15c8c6d163e356419f444988924292145c4e3051515d68439081206a42142b193c48aa3131c90c44cd8062277463644499f3e42cc820837b21550ff67c083e11f350fbe15c8c2f27fe4dcc670428ba112421c8408f930722420a078c0290b4603c20f6c45b0d2903c60d481ed005201a41f780f102f2) (q (ReplayFast.packedGroup 6 0x4b429141e18af603ec54e85b90bae07848e58ac28b470cdc03a8e5d208a42f419385e11c3510be193842e87ef310c85a41e188d611bc0f043378d06168c2be854b066e00c434182b91c6a31b435883f68b4700c434181a7144e168a20dcc8b1e990596017857d007615a420d8b9f0c5e059228fd2470a4107860a480fb0ba2148430381e082cb05942e8851e80ab102c0cf85870e86163402a85b500b1178e34482a08603185c11b87cc8593060c18090d50592014c7d4852f80ea136659886228603060c164840b1872014c7d480750d260ffc433869d20960c8c40d8ceb255a0a8c1b88ec7140200941c940538d12102c42984d90bfe0afc01586f5019e09dc27e8053011e4f92164c1830592430c86583010b3a3ea4263932f095a31f2180c38b023601dc29c42c98306432c0c18e010ede0b2486a832506023ea42638075064a2314311843507fe16f48af890910ce157c8b99307046e1a6c273c3b70e610c0601c81830b3a22341c58ec702364ab403b91348593103c2048183164e30e208cc6a5179900e603f81830072046480181e91ffe0c0458282c900ee17240c1807f001a17dc5ec42c98592400208cc039060214bc08c84e703d201fc006818318722a5a273c07f09cd046629781e900fe00340c185e30c2218643f0811922b21f5230cc07500ee3e0c07b811a823301fc00681830fc2456408c80f702362a842948b89089e1a5461c8fac8c2301fc00681831f4e0ffc43388830c6e1bfa2f1c52f0bc624a40f4807f001a060c3f091590faa453c41e8183023203dc08d85c9154214a43fc45e3830646f482480770b9201fc00681830dfe0c9415f859d06e245cc5b28883036e210428b91b101ce3cf2297c18314c601dc3f68867110601fc0068183187218dc86a4301807201fc0c1810f01fa14bc0f4891d0d3e0c0430880751f4a066c90d8a011f5a14a415187408603060c1808fa68aaf002400286ee890722cc898882d090514be08780fd03061a7c7d4830180ea1842164cbb52435046603f800d0bc500e603f800d0d26060c108803902323dc435283ff10ce4c1c5ec411980720b240c1876f0476046430c830102362a8429785c48603060c07b8f8307fe219c53c8a00823308ec191814319624ab403a807710ce21947d4882f22be237408c82fb05ee155c1808bf2807301fc006818300723a5434f8b0500ee1fb443389b717b11a7e0878ce701f900e601c82c983063b1c03f800d11120b22081c55d0646378c711810313a50b2661c8eca8073060c01c82c90c321d5c2e28aa0859308ec0c1810f14e6430c5fc82c9218e17543f5403984761a4c108826900721864297811b01ee01fc00681831112178e61c904e8a5f01fc00285c900ee2a8439e87ed0fba0004294852f0b2a23fc3fe88c9171210c422784a700861a7c2f1849e8c3301fc006818314c601dc3f68867136e30e486a4039847602943b7810f0646050c65880fd255a01dc4338801104a20bc8ea8941023a046422780d50c322e2429493671fce0c045f9838b0071251e2bf8c9b027614a4577409581f602524a0c143007d1a9e35383d0926b0c0c0b8493184660c0c604492980ee24a23dcc7b9238e2a820aec01101ce0572445c55917a9141e4458506925b0e2c08d492ba04205b480c47f99712113c21a84c10ff10aae65082aa8ddf1bbc0df492999ce046a492c5b7037522fe50b88bf0c0e06d248ec95d07c1241624c849324e5164e7a98f1d0b263d62471c30314f644fa430c001115a44fc4308abc919f129c4fc489b80564762145c6830515223620489288307060c3d2c2bf0b3a1cee13b865386e2179613e8381860a210a145c4670bc9060e641811b0306397414580f707020c0c39d832305ee21ec3298af08e77251c7c64381928e3dea145ce5d1906046c0c180f701f601fc006828b1ef23e2c1818323140220641518fd116d647da145c18303d23974641811b01ee01fc0068009000a1cec0f3828b1eee0e04141473b9eea3e1c181832314020bdc40c82a310fa2e5c7e146eda0c6241480d44c3846a0c8c5e64231861212ec3d241839906046c2618e5d0306223439d82310812251c33c86ec84631dbc11886eb113522360c18e5d0986320c08d828b0cea1024446809511c522363b7823100e2223244dc32511f61fcc597488d812a0d5c77f428b9906046c20486750516310c038881906ae3c0a145c6750ede08c43758559064a463c4799171195a0dc414589ac8dd7126c24c91c08307060c72e8c8302361bac44689471cba130c40a8fd4911b251c7e446eb99061bac08d418389863974641811b111a0a0c44d832303062bc244dc68308ce19d42048a0123ea3e3c10f86e712590a0e1418fca911b0e045f88e7b13c63dda1c0c32506060bdc43e912b165d08c619287ed0c46219c44182ff260e086c8b9823107660e04155887711191e9623a8c188dd71bac63188648dd70c9459744c39cba320c08d84c30dd6251c7e046eb9906046c375873b94022bc404a82a304fa23f47e746eb9906046c4a384a91ef5130e72e8c8302361bac1ab8e5d1df601c415884c28dd7320c08d8e0f06ae2bc404a827d1dfe3de40388cb28bb30c7440c4505a0be15fc8804411898e01d437280010d2a16f446484110a0904be37587a4818f102439d4095881a176497d80950716) (ReplayFast.packedGroup 6 0x59e862818921b5058603a830508061b040b08a67147a0c9481941618c46448a0adc06902b60c5c0b086c11fae2db47d7415b80ea056c3f786c120f641443d0907882b701d41918de319d60ffc3f0838f123e480c7f187ef1962206c360834f059a0a9c18290db21ba1d6453e87310ac21f3206fc48702b62efc2f980f90afa19cc2058703099e180c22092470daa0ebc06f8bc682b7056c0348167062f3e3c7c18f9105770c94182925082cf056c034807502ce0c9415d86c120a20c143b98b4d18223aba15dc99311f5059e3818167209e1d14430906482b701a4191815b02c21b047d78871060a3c140b2c0711bc5058619187ef11f601c43f9888510e218dc781415b80d201d41ff8867064632c410d822f05461f640dd93ff185e11bc3b484d507d61f2201dcbbf0a9a00bc07c857d007615a40b281db02b61a8c0b041c3897a3db2091c4bd1ee100ce2bd87e50e1e01fc09193cd0a4617ec15d8033099e1d844eb81c3079e1b8c24842bb80fe4f34387857b0a4617ec15d42b3828a0acc05a405b829e016a12dc3050ed5093e17d83ff110506263608188843f0c14061c0c31a5104b625692a280d30c3c09681ef00d104b60968fbb00d21b043f780710b663be400b8259246d0816205857b03c31c3c61c861100fe148a096c12d00d21c3c34681e0825b01a409681ef8d121c440f0c40b268d04b609680688313198c455854d177e113c260841717ba455a09ec8a7082904b6096813d0d1201d433d800116aa439c00d8413172904f603a83ff027a1a2448f88ff0312135c87d41898cf600044568b5515920a4412c8f51095a4a8c20a8ed9089e470c2a6822f20ba0c9c12f413d825a0adc87c406980d204f42bd868d08d60cda09ec06903c204f47d8812d1f6e3e8c7dc830503122af470d8243064e3a0c01b8f84831302542d9413d83c201a4388813d109242d209ec12d00d2078409e8075040a43941828ac11dae00942348abd045e1a249798189089614742b4856f03dd081638883ff11062454182916722ea48ac72f92e906e214a43d3879f040a0c6498e938f173508164249052827b42ec87b807502790786034812d03c23e8c7db8fb9081e0c143ac89991d06081410f8f84840b48ac127887a83c301a40f08204843f15f407c92fb0889081685e871107fe220c34480950bae41141938ddb1ff907860f08069040a15f403a83ff0fba220c2e8859122e9081638880750816081403f91e0840b1f7429185291af50786034812d217643dc03a812d027b0c145ba890120b101a609e868d0e1e01a40f087ab1f610786034813d0d1a1c3c0f087ab2169078609e868d0e1e01a4102821f025a0782102c6c10f56439a0f0c40b03c201fc10241e180ea1c3c2bd868d279a168c29185b9004a455c1ff84c110ba2b0c98f88f9062e118c29d8ece80d304f4346870f13e615ec10f81e11f0a3e8c7dd80690b46148c01285291d062a3c7b940698d1a15ec00480fb089a01a4260895483c301d409e870f0d1a087c20584030d8219c485f830500fe1c3c2bd85230a52101a09ec21f027a096c87d90bd1f7201d40f0830521ca2b0401d8ed683c33ee436081e084b704f410f825b08a61b0485f8fbb21ce01d401d8ed908e30c14560445384b6087c09e88fb10be100c7d88fa3007614ec741425b843e04f4096825b005e03e42be840b0d8242fc7dd8689160e28dc03a9257060a1d645608ed9257611c42368f510c060c4c2568c2484b7087c93a84031f46093e2e88f7283c301d433188c711561a24017857d08962efc22784c1082e2f74252413d849e04f40f0424fa0ba0adc7c241e1a1f60adc7dc413d864e04f485f84531f7504f619386c116aa198c44283ff22ea3e8a096c12d027a00c4341824e827b04b433b8683009604b4340813d04b6000446486830dde15345df81e108ce130484584c921cd1bbe82982590d6104f60968681027a096e03880751df23e1449f85b2827b23148af8681025a04f400088ad11921a0c54c829104b21bbc12d905d1ea215342568ce284b70eac2538440827b0a44162827906e20e1c17c82fd04b604f2358c01b03cd1a7603a85b2824b049434e4681825a19dc35886808ddf425479586c103991ac60388075230d1a06096868308161a0434fc70f268d1a76205894a8d0323148af829104f20dc497b82f9060e404a317c8050fb904b65c2812c8bd71c443fa42658bd6099223fc07108fd186603687a2822f03e408b431d863a1a72308c70d17a1036e33380da8bc319cc59945d781f22d1a2e8c30b18a500de07c80368b6b1d5c53141058d0a041227fc4ff1649168e38789fa890f1a04243454b80e22c521d5c6c1075511ae03f9266872f01fc1cb418383ea060a1a8c535146103661a680d8866f1c3c1a8421f861e04b485d8e5d1f6d04b6096870302cf059c341821e825b1a0c096857d0a96113c91c84c10be60cdc267846b1f763ec436088951c0e3be2235c075025a15f4341923909820cdc0f081a908d6439c85f830510c111ae03a88c083c315f407c85f30d0648e426786030ba2491c5e3412d866e1a0c0968fb1090e0cdc7d183051f0a3ee4193922b199e2334441827d045e22ac435412d866e01d40968c43217d04b603a86c10b4607840d485cd0e1e15ec3608683081a455c2608ac3089a11ac2378009153a))) (q (q (ReplayFast.packedGroup 6 0x5cc07f868d279e087c17e80df1fa61b0418b40df8026102c019821f05fa1a349e7817f0eb61b044c4832320ea037c61e417f82c600cc87a92b506fe10ac4418841118e05fc2648dfb20ad03fe02d80130816009401980ff02da05cc10f812500ee097c155832525763d942568c5720550aae17e840b004a00cc95d8f4b095a00cc155891511564a6c20c425f843e0bf417b887d11d224644c48689006643c4879825f10050aae092803321e243cc25a900e843f19ec94940ff82e6016c01990e100663efc03b840b02c2441c34693cf25aa442436080fe82e70aac02dc17300b62a9410f42a18a66402210fc779006605b403b802508164aec7b384ad18ae40b20e1d24d15be415a0b9c03300b64b541878173004a070c8648fa5216a1b0410f90c70d1a4f8c150421f86fe1b048b988850bc5070e0b981c300ee102c43986c121ce087c88687e508e64ee439c8628843f299c80f41c3843e3ec47e181c31f89087e0b98077043e1b0488790e7064a21c47ad88d71ae2153c11a87e52219087e43a817380ee00cc8848fbf21c21b041c7910701ff03fc830813fa39630f207fc077064603fa02dc173027e087c38681e90b92009420592bb151a016a10fc21f056604fc2e481730996058c0128033081642d461c839306e21ef42058c390bc20c742a789c5208d06e61c481b885670acc09f85c902e6058c0128033081630e442583928567087c09f817303063ec42e48163004a00cc2058c3907260dc4676831d20a5087e0b981630d1a0094019840b1872087c1c9413f82e61c34346840b23de05cc2658163004a00cc20582b321a60b2485c813f187224ec1c9846d06e21ebc37d8912856705cc2658163004a00cc2058183187224ec3de839308da0dc43d789130b720acc7da8ced20ae161c2f042b38d1a087e4b381b985720b020b9c1b902e611cc2f987a8837305cc0dc821f0a3a0acc3b7802503d2172420592bb0a6231dc54688d311b63ce469c8f411e8644ac48c88850eb24b9c192930714fa1cc48b982370aaa0eda28ec6890169087e0dc8173043e060c15985c903d20094019840b25764a3c2858a1111a212b46bd8f4c877b12b450842b38d120acc86390c5016a42d44448ffe856717240198183043e438c872830504d74a6c97340b585720b0c13580b4837305cc01981b921a60b2485c8691121e0b0c1598033059242e415c826a837306e40c1803302da0094205821f25763d2c56a900e843f009410f426b870a2fb20dcc0250066135410f90c282e700cc0b987e5004a1a0c2398a210b5218a20b9c26b154a09ac019802502e6412c0c183050186415a0b9c03302da01dc012840b02e643547d490d3064e06e416488312172153c1de844f257649b42568f3e82e71a24019818310c643cc0b98fd084d700942b0826b208e087c28e426b80ee09ac86390c51f4a1574509426b8d1200940c1830504d604ac7e1817321c909ae13590e28ac31a2401990c3220e441483084d524560c9c43e88e912321a8212fc22f04bd15361ff8fa88a3b414c0c1904689ab43840c190c28923407c887910d170e4322231d27522e245b48af842b0895114e2c68bc506be4de419e444ba17e43e44d48ed8888b1fb442e8d3281c701dc0714407a0ba38ac80a41a186160682019c05300650f3e03f8ac8839b01c40e6432b91f61fcc1959305100e32b21dad25d16a90ece03b90b2859b01c479d422186060be45a18c7282cf0c1c11041218646463c6568bcd0cc61dc447987d1105e44ac090821b076a0b340b343af895a32d48b0438f86fe34421a7c017051e452a18bc37f22c50aee1bf81708557192c31e42a79fba060c7ef4221860a3ff20f7cb8b1591070e360837f231d03fe0dc837f0b9a2d92034c90b16a900ee009865e80671a24019840b0d3e1a240198069042219ec02580ff00d200ec0f78689006619ec02581c301be1e220e1cf8f1f220c9436081c283df01a40198323131106261ff888e82d308349be820e807700cc0f7840b0d1200cc34f803a81bf19ec9c3829115324c9c9c2403b8d12037c03480330312100c36081690afa00bc51b803b02c2443a102c623260e0bf450d418980ea1a2420186c102d21534227926d095a2a644c483251ed505a6360907b02c30c944c440ff8522096433d868916d2104c3588b510155037e56e80688067037c34480ff00d2060c0b08f83009608440b48fad006608120b4c1831ace358c04a822100ee206c3118cb119d60b341d98167871e0d3c155416180d2058406f8183040a1a2407f871102ce05a43d5904682d301d404a822102d21a24025807f24f216e4676837117be09ea0b3c07500d2037c34480ff0306059c8278a6b0c45059e03480df012a08840b381698a9e1f120b3d3e3115a1a24025807f0e2249e40b4852282c32e1406f415b8d821c6a091c0711ded037e34481230e1e27cc2bd80df00d20f443d5807f0a4614a40ad81610d563e920b0c11f1526053a0adca5f00ea0ffc0ad86630d8230fc828415b87fe220c03a8b390f022f5c755412381be01a40ad857d005e28dc01d816102ce3eb47d783250d82048a0b3c0690a9a113c0b38235060a07f442c916d11d249d497886c11fb1059e0348fd505763f5a0b0c0750a9a113c01780f9081605840b384030d82437486487bb1d9a4aec7a284ad24d9) (ReplayFast.packedGroup 6 0x16c101840b006605b44a540dd806603240b680250816272402b80c901be00cc06e40df806605b4012840b13920094205803302da4aec0c18f3f00e212b43db40dd8306171437240c98076037406480570816037c080868d024a040c360910d0ce61e2c8f7410382061c94219821f024201c47ab8f5b1e1a164c3f285c706060c8c2a7928b0a19048609f87e507b6153c2c38120827f443437685c7027d0496081840b0b4204947ff90c5208e1f941918b76824b009420592bb0b42040c265812500ea051c3f284730a9e06fc7e28f75108e4d0a0a3d063064621c2092c40b0b421bb43f283db0a9e048626085df028e419a081c4cb004a00cc20590c3220a40643f284730606161c8308de300ea01c47df825f1ea9040606e805702021b0409290c9203e2cfc59083ff1f89040606480df01ba015c08081210206087e86482cd0f0a4312081c12102061fbc03a80711eae3d6c7ac8efb0fca171c1628325277a153c1684103820601d403880531df5040e37687e507b6153c26085df221e407c0819066824300cc6358f548203032406f803301ba015c20585a113fe040410890c32032070c56c4101a2e2457c08090c52216406c18192ea820345c48d186830fca11cc38f854f221e0cac83340df81ba032402b812101be1b0486480531f8a407c03a8a6681bf198c06f821f02020ffc61e805509823f1477d80710809087e06f840b0b42040601988f32256040486481ef8b8a1902090c0570192037406f8693081604944798663225604843f782cd00e208d45128f0c8243168408090471bee431c2ae83ff024104963608490820308d457f8a251fc1037e01990c3221208d436088fb171a406206ec0c900ae037c06e80250066102c0808013024a44140f7800f1eae406c07b85d500e2418c081910a8203060c10880330816135486287e51032153c59e8ffe81bb00ec34981830066102c0b98fff01ba060c54b40df80ae060c0648ae3004a102c03f89c9030601fc06f802508164aec1668a0105463ffc40d904711120c7486340df804a00cc20589c92185032602b805b0866032400987d31006262418c8323064a40e484e82db0e850326224802880af00cc080816d061e015c012840b01be1a3495d821f23ea003c00980c8843f0094205803302da4aec3468f4b23ea01c4256800f21ea403c00986c12172323c59040df806604040b6830f00ae0094205821f2576037c12d800f00260b0417b86830fca0f6c2a784c105aa01c425685df19a6405217bd01121f23d3429985c707790b06205803302da0094007801325762bc4500827d05821a0c3f2847307b61b9c35a86b904c646ea160d0111e9a42ec256872c84b70094205803302da4aec7a590f100e212b409283db0982403c12d90f50d8244b212dc03321723d2c256825a81bf0094205803302da4aec06f82c1001e004c34480c980a6382c16a80c9202a495485f42d5862e3ce2160c0df004a102c019816d15e2003c13e80130d1200cc9478167198e330442f891503fe4dc485e40df804a102c019816d25763d2c256800f201e004c85c825b21ea1b045aa888501bd096e578827d24b5087e1878033020205b402d80250816423c84992bb1e5601c4256825b2122215484a811b0026087a12dc12501e1087e019908f0866215484a810d023600cc847821f05fa2a7c1b94101861e015c12d810084bf06fc95d425ba0161a3420591f521ce1b040198b2d02964382080c30f0816040485a8013068d040680590e50066438408090e30fca07362a78847245d0406805830300664a6c12f40c98d82171c25683af25a6040202bc05b0582096c02b8053099601fc012840b06fe4aec0a780c9039a1b0417b8a8d0b72003c00982d5217d0bde36084cb0cca009449d846d24aa174c80a41cd804a102c03f92bb03990326012840b00fe4aec705830c80af27dc17b807f004a069402b80c884b7014c12d4317a4aa3c2a0e6c665039a053a12dc2c100fe199402d80250816096c360830f062e0de41bf92bb029e12b45468b7b0b72153c2268985001e004c85f437f8cca19ec01443798d8201fc3328025081607d401492bb029e12b492a90150a620c14578827d137d0dce48a9370862f3ec403a830d8cf60fda135c30504d5096e1878025081601fc95d8665029e073401990e50cf619cc85a90e32536096a180c3070ed50bde332805b0c9600a2064c30d1cc62394064875e85b7017c92742c180fe009420582c113920b66019830f21710b06012840b00fe199402d81f500524aec160814f0d8200cc18790e121ea12b457883050a920c4c94786d118450b060198025081601fc95d82d909824bcc227830f1e96199433188ab05810b66012840b00fe4aec0128033029e199447d8a7510be221445c90e085834dbc16d90e0856701d40388efe85570bf45b4426b8a6a097e41b8960847336ac17c4221a7c624841928d11071e1d649838a7d06f20dcc39882390601016e02d817f8d1219e420941738592060c869405b80a6016a07fc5fd0c0233fa06fc221201d016e06f8aa500b6004c0b980df01fe1a3420593cf0b9205fc3608a991eb6087c17e8d6d203d05fe02d817301be21cc07fc0ff0b92004c01a81610fa60b6410f82fd1ada407207fc5c9024a004c01990e321ca087c17e826a81bf102c02d80130066)) (q (ReplayFast.packedGroup 6 0x4c1c5ac87ef10ce01c48d381bf000600ac0178bb30a524c349b58f90837f08a48ec886d0a9e4d0c78b411980aa00c42018059019219d42338683004a1fbc0388119005600bc73e855d06550466114886d134239a2064c0310306032436081192246014c7ec807514ce40ca08cc6c1064a08540c180251dda08d40298e8f12224c1a064c03101920464015802f0fde01d47ea84c31f1d06ce9b585c70a52053696884a2823303240188059004a102c3f7807700e20464119814d1ed221b48178ae919f5053638d8a250646467400780191e2904667758235144a3a7a064c03108060c94012805314062f32018c059102600c202dc5090942153c0e2403180b6032401890f700a603747dc403180621a4402c80250066046426640c980b601640128ed70d2200c406486c102323bba064c05b004a3b5c018869103663a7a02dc05900aa053402d8003006200ac01781bf176614a40fb8055176614a40e68641019107de1818dc50f5a3e120e6c1cd127a274a0e6c55d054d071626081c4837f016c017802b006201540df8fb702563e120dfc05b005e00c40a6807507fe21740df816716e906fe29d905880b701640fb81e70032476490584c10a9e07340a68055061e088c0df818100b506fe3d6825a80b701548ec854f241613040f3801904463d4403880df20ba08a4233840b08660a2c0df8e3d00b63eec2dc81cf117e087a111d01507a63c2a10fc223109d07de0fb81cd029a01540128433043e0c0c112825b0606198c47d8463144a1dc48d3885f00b6090c18c832708963edc82c8b1b2685089603a8ac121f21b042e38689197d087e0fb81cd043e089412dc6c100a63eea112c0550cc6469c80a93430a9e2e047b9421f80ea00040fb81cd16aa40520fbc1cd00b200cc26641bf80ea06fa0e6c1f7061e016402a821f039a476210fc055060614d410f820380ea080a10fc05504d6014c7db420387fe386c4e9891513bd07de18780590866310c03b807100b62bc413e8f0b199e00644938590837f39440df912c823304643d5414d804a0534018802b005e3a0c7538075085e3a5a0e0c509094206fe29484a7109d06062e3814a829b053402c8055004a060413588131da9060618180c2829b00941878e9682330ae46948ae705ca0ab43cb827480b301542198059023200ac0178181038206fc1198183029a3f6483d80751961070602a84a9004a0c9410a81831d421b043f780751cf5046602c818300aa10cc0c08119037e12a4819814d8dca14ac25482330d82171c93a8b0d0cc645c48e787fd22da0c7c191831b234e236451191ff26860bfc17982cb0fc61f3c30b856711c249645c1814d03d600fa0dfc02509523a7a08cc325042a0c9402a81190d0644440c1802500d23a8208cc325042a0c940c1821100aa00942548ea10d8204620c0c0590306060488786c1004a3b741198a252039060602c8bf100b2009402981831dbe1b042018e8481933eec03a905d064e15742034059861e01540198059251e1b9202cc025061e015476790e500b200ac0178fb120a601d40e593112015016618790e501920154012818100b2439a0c4c075197d0166360868310fe198c07891a707fe4d0c3638fb10a9e1574237805920a50606205830500a63ec41f293b90ce6316c6458075121a04fa0a3c8db2685037e19393108193032470780548193032418790e300a63ec406ec07508e10326012830f00aa3b3c2548e9680ab0374019814701be060486a80550452300482580c91f5200ac4368b3102ca3cfa064c0df006603740a3818121aa0154600904b064601d45988e1a80ab00cc06e818121aa009476380df21a605cc11d90d71b9a198c5e688c70646412c61e84c10992032402a854c830300cc01280dd1d8e037c0a38181045206247d4802b10da3cfc038834283030c948698173047637345e6417f87064d7a0a3c03301ba051c0298fa8828f00cc06e8075028e37343f741478066037486180251d8e037c0a383ff10ce247c0bf816d056105fe01980dd21aa0c940fb4147a1a605cc11d8dcd239e1fbc151807102434d2c79f40df85b2037606e80530306009401980df02423a2206fc07517ae01d410880250066135c06f413f8e06182422041259cba3ed2090c7291fa503760198c4300ea0c3c06e410d86e24f6a081c303158104062c1844081bf3b4c0c18ee881bb014c7da40838a6a0c02031c08300c60702064c03308660894014405b821a00a2012c17f0049015e205868d279d009601980c902da009420589c901be00942058033019205b402d92bb01ba015c08086c1024212a408190311e2e1a2438193b90fca11cc03886730d6a1ce41a1903282431b042549008820712a42578f1682030094205803302da4aec08080250952040c03884ad0cc6215464786832061040e7898f170fca153c3bd41018cc622ac8d38101020601c4256885505421062081cf0903023d12080c8fb0fe6198c1ff91a7042212a457f810100e212b43448c8e82033bc478b8f07268601542a7845281bf00942058033019205b44e48025081600cc064816d2576037406f81010d8237347b3911f205a01c41818860820300cc331805305661fb206fc025081600cc064816d2576037402b80df0d8237347b3902d00e2299a06fc403006623ec42f80531f522b947bc405b8192) (ReplayFast.packedGroup 6 0x732082c33f011a0ae4079840d009a080441f8003004609ec1b88105043f1a5421982ca820b431c86281051d86116c116420181660134046833f27c623241008073031e14e486d4201831e43220e6d0512112232c86e40f3811a0cfc0d38201016607346e68075098e283c41f915721a600b42dc92cb2096087c86a80f306610736046833f040202cc41f802d0046150c0e6422d8ac61afc97b4201867e02cc026808d016a430a082c5ed250a411a05ac8a1219102ce05a8223016a025402680b5011a0cfc082868b0e22146418b807327c622dc46488ad0372131c21b80b31d9106e645688b714510416046833f00ea02cc0bf40b5820a38bc046833f009a02d4861831727c622dc3398703098e1a2c34a8aab089e2d5c7634105820a10440464105811a0cfc02680b500ea000445b8b3b020a431a05ace2f04020134046833f062e01cc9f188db03721a2c8618c93016a411a100ce2f011a0c5c039804d067e05fc0dcc4110a72434a0bfd0c50aa23b0a026c3b7011a10cc02681b902fe006433c84bb0612166429f924710721c14242417f83720134100867907a2095407d868b098a20fc1ed80030b321504289817e840306e4026867907a21a2c15c83ef04dd06e6141804d809a06e419f8dcd080506e60dc804d011a0cfc41f802d066a073400c8075098e06541de9219062e43741f290da839b3b341bd8ea4809b06e419f808d039a3b1c263807508121f8490c913121a619d440c90d5009a080482541cd8372023400c8e2f062e01cc0ca41b9867e06e41168ec71e7e02342638075067e1a2c219825b24320a8c8698255185e4ffc3a3862d039908b604684c700ea0cfc34584330fc244c459d84051e8a3b3486e825b2432436c12a82a3185e1d1c3e181cd845a1374001842283730234263807508120cfc21981b91d8e3cfc12d92190546434c3938c2f27fe12c461a41b9811a01d43f0913116760cfc71781cd062e251480340b38d16012c0118d29057231b405a81b904a20dcc059827480c70054204806287ef006425d92470b310f9e253854f0b72147a198c68b058a0ae419843e58d160ae491885e7066309ec1c3833087b7399c15c86cb04f61bcc52e838715e50f4e382814886630cc44f0814483c7131c0f141bd88b606f20e6c40903990c3e2458434832b131c9f188c915421724294849f15121a520c7c4c709910236046830f1f4e0ffc44182b904f60dc453782f8827f0f9409f40b98b721f7440287e1101e035c12d80b9091206dc0448195031d0efe2278084877b171c360807507fe455c49b84c105721094296827a871f1b04635408d861e02341c78f76876f008c41f408d856e01d4187808d204e0c0c200405d80ba02721c7c303071d0ebe49581e9202d0e3e15c8e6704fa2b3c421433f8572399c329827a84a70fec19f825286ff12d452282b4820701b408142018e060f9c339802d040248ec0a2829b0f610d1e26789b285ef006433c860e8463006418484bb046211e497785988207035c3be40c3860e325a059c295066102360d380c3061e040c7d380752182400434582b91402420417b90cb081a0cac0598ec500464a7c0dc8c6d1e7a09d418c8197095a09f404693d5101102ce7d393e3115a02cc61b812d029d0bde15c8a0121020bdc8004103861e040c86582838e22095634587aa82070c3c7d390010572280453789ed2101030e187838f04aa030c081825f1df9040e621807306fd030e1a3838f04aa1cd47e38f771d0e0c0c03881031f920a0c06f8f89005a030a1c9c5c910210e3e1c790170f5a3ef21c7c347071e1eb44838fc6868f0d1c621438f9cba3dda1bfce2f02350de604a811a86e700cc4b483e712a22ca427a4347806601d403b80951f310cae345804a863b0c9c29b431b918e469c03f800510f2172444040e9a44a03a20a6c07f000a0be48d488830a52231c0a643178d1600a204dc5fd0135027e310809e861b116c8e8430181ce004403042ff8ac632e4072404f8c8a193c2c4804e85ef1f6c86042f38a6a2b5a170c343219d0b6e3598eca85b33cec5d58fa485ab0c947d6417f82fe064a05ec06d19a2196405e42d19ffa14cc85a42cd8c02176a165c4570cc10b0603b8197095a20320eac1d507190ace25c84bb052e322c4b18464855b13dc2cd41e380ea16f40f19156824701d409142a78dfa207479442a1851209da145d3e320f909ae8df83331635097e00c84bb06120a5c170934a84b701b405e422588aa0892114c457044b23cc898843b26064d22111c6851551087e3f6888325ee0c9c2b183711b0e466a0fbc5c90bed073633c93a0817b035c05e87e083830c8c524855b090504ce803908702663d0a0dfc53f0d5104663ae90068193031c825405988b63162018c0531f6100ae01280590062060c064811900561b0477789a116260ffc7ec402b82320324018818300b201540df823300b601d40e0800300562ecc7ec8529038b23dc9b541c180e208a48ec886d0a9e3dac78a8ab92685016e00088db1192070400192ab1766129c294805a8383119c8ec920b0a9e13040e041bf845200940df807500e23a344288e76837f060c0128eef08ce1a0c74f83030fd2378c9a189331d59046602c80c908ce00c40c18025064a046436082151d420efc3ec411980620c94064818300b2015420181190466))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc205fc03f017e04067078fa4817f00fc05d80231f463dc429a88151f5a204c2fc8faa817700fc7d78f71017314d432040b38ab2242c0a3403f820200fc0598055219502ce01f8023017e3ff405980b905a242d485b8075081600941838ec1040627943ef90bd208a176485d40b9a16e01d47fe840b0a6a00941838ec1179e279483e90451b860e2c500802f0546463479c8001017202ea0c7c5c7000232fc46d88c90006220425140bf807e02fc03a818f0da643020c7c03f016602fc1ff891f10ce01d46fe876f0812063c8408aa10e7a22748678d11064a188c2aa930704361c6415284e6831f0e2c57881cd05c102fe0c780b30202171403a800111b6142c2dc8aa1023628041518af107161f84407840b039a068c0f48193036e02fc24a87ee839b1c343de89711871068e1a190c6831f01d4059802507fe000446d818f102a068c08d87e7068614d480341a39106219c50082a30c6e2f6c16d8216831f102c0b9c6751032204a05ec5c7034502ce05980bd020207ba05ece0f219102ce15b80b301921a2403a8f4520122a0400091a316de48bc2a793d71d9a23ec24a848f017902ce01f90d10d8202ca097c5b90b92046c1c5812f1401018e1c18da2807f04040118063007e42e403a817309b243520b9d0b902e619fc3868519056100fe0c78023007e104485a418f898e063c01f84110e96431a0c7c4c700c606048df854f08c20c641ff8bda830316e42e4892d0b8505fe8b88e5111de28b42a7839c807f018c01f81010812008c85c81730cea206429790d4807f00fc031802300ea22740c090bc807f018c01f80b18cf2193201fc0750162018c00088b7007e00542638b3b032a22740bf9197118500fe462915f000222dc0588063098e16f459d854f113a3b2c0e6817f007e376c0c741cd8e963d0a0c7c74b200d05fe3a5904e816b131c12d403f863201b43ee87fd01ae096c5028213036e24bc01f40638202018c263807502fe104405a417fa1863734507912d21a6129c2568441052e3cfa064c6790399018e0bf8023020203242638075080a42fc0318675031e3482031c67900c6073600c84bb19160a5c21884650dba181c1d287b280c719e40bf84c700ea101486d8023217e3d1430c8ecd08ee018c4ed900880c705fc2638075080a436c01190bf1e8a186476690510042005403a8695032a113c0e380632421063e3f087030d0e10d422786ad0c520a8c39b93fe82ff008c08080c90e4a42e47028e011b9a131c03a912d06a6198c47d91570bd2183445a87f3277613942cb86390ac90326064817f031e131c360874b21b905fe33188b5098e01d459d817e81931c4c2e090d51b9a434c263865516c207340648ec6839b420c0398dcd25962f9a0c0c7951ff905fe20290dc820305fc011818100ea1c4408081cd00660b8485b41e18e1e073634387aa82ff04040c086790626025415985cf036206a438885c107a200cc01184c702fe42f47fe90bb068a059c0cb8759158a2b34503876682ff040433c83d10302025415982a70e2217040bf90d9200e3d0c30c83071d96378c01b904e82ff04040c08679012a0acc0bf4181820219e41e8802300ea100c0c786c1068643720bdc5b9093d04161838622820300cc0118101216e05ec2438105012a4204388840d0a06477c3de86a7140e17ac0f089c30a9e15fc151851501e505ee0198101020a008c85b90cf0066025484083250e2201d46fe840d10e24ee479e90cd174a219c11041058066040415b90d08203040408284c700ea1c443438519106a0cda082c1010e221dbc2068023020a42d48638325277221c48628f3b00ea008c85a83251bee0b6434a85bd1a22188c6b8891f0d36157c11b84e6820b008c080840d0e224ee404a81a900e605ec0c080f9020a14e48264181881a02540d48711277205ec263840d0e224ee404a81a900e64f8c29c9139119243642a7832524f221c42dc8e27093d05ee03985392175041603982e90a724362080c10102f60414080840d0e1e4ee40c0418f8d8242fa0c0c4c700ea1b041cd90da82030414387868702010416201810502f71b0486441058806041436090dc820b100c0c0810500d601d43608f45095a315c8044105820a0c940bd840283030414201840d27720c940bd417f854e0d0a0bdc4c70d82436c22a93bb188222bc151914926964dbc7a2406b8e06199c64582971c0e01aa082c023217e1b0401188fb020a03ec1454105804642d42638075141e42ec1a9915707ce44b2080c51903c503ce8258033209102ce0c09000811b0f84375878d092a05ea026cbfd0be60402011c08d01e6013419f883f00463a0422b802d1f06002405982b904f60dc41168fad0e1e04147d786c104510416059837900ee03cc19f808d0166013434587110a3200040dc82231f5502ce19f804d1f52013419f883f005a008c7c180b31d0103ce026833f057203cc7d786c10fde4d2c09140f3809a0cfc7d2883f005a3e0c0118e8105060cfc0268fa901670cfc026808d155a0c5c2ad82b91c5e09ec7d783710b8e4d0c9cc8a4b11a6048c7d6913107ca44dc7d5404d811a0cfc079804d016620fc0118487043e01d40bf40b3857213140d3868b020a02cc41f8e63005a09ec1b8838704a6051412b82270632093a059c08d067e02cc18b93e3119220fc01684c7031e) (q (ReplayFast.packedGroup 6 0x14d4343867f03060b54885910d0d82184a16ac30b030614d411a8a4708862864887885b22da23bc93a87770e450b3634486870cfe1a2c94d82d5059a42d4872900b21c2438c168c30b256e4fba166c68b0cfe1a1c34482d505a21a2c33f86870d120b5494d86870cfe1a2c16690f3028e43c43ac830b13fa290a166c6870cfe1a2c16d90bb059a42f216dc6870cfe1a2c54d82d99e9a43dc2ac84ad19a50b5694d90e9216e437c87590ed201a0c2c3ac92e70ed6123c4ca42d1a01e404430d9012856b12d415a909285974a6c06e816705960be444188251156105c22a909120220ad47a642cd975e46cc9f742cba1ca402c8718759060e08e215bc455082e22b444282f9060e403c0b9c75d2025037684690df21d643b48068f49060e0dfa02dc2b7208a41540b9805b20b20094753805301ba3e1215bcb7302e705cc82e814b20a6415401990570d82171c54c8f1b22c2375c7ef41738296414c82a803320ae2a641488f1b15e212b481b85c926fd052e82a814b20ba411482980250066415c5438ea7005614c4182819d13d241620a5d0550066415c2e386c102963f7a02dc0530066415c7c2807500b62a1c360817320b90ace7dc80e51f0906e680681b92021047e08f8fb084ab40547a8905d0a6a0952156c7a726b909d6507848d1a4909ce7b9831d1f0909b60fa816684af3d2c5d58fb4845b0d4480642078eb6071a102d2b91e8907ae381867f109a1bc42c440ff82ee03fc0b485da83c70e9458b41cf91e62f34898912b045e086c4e382a3089e31c20dac2c7078e145a04fc027039e013c0da809f0bb501b628887ed1e2a01b47be41d38d820cb20d9c70704d905a6073801f09b6074a02ec1cf04a5001e54c81690366383c02e80071e1a01c43f789890d820c9480f8057203906ce0b4805d0066001c0128e9b0cf60a4412c80331e2240642568071182a04fc814416980ba0844043c2910cf60094019801b010e2da40b480aa80bb2a6401d867b03c6001c02e8f0f00e2000446d88c903660acc80b41b38812006c10290251872409c36081b280bb07ac0038e0f00ba3c320f5c207000e01742048f1518723c5c45086c10b8e3bc48b88c5d0f0d078e5b98291000e29b40f18cc520423a6480b83d1204a266c8118a0909ae409a0f1c29116e629b400381e300bb01c402e41e39cd63c342a18ef0817f0dc429e8307017d0586037862f2279001e54c8006817f225c17c87a711062a0c9b6405d852202fc17e8209045e0f6413b4007800e01c40b0400780ba0c1c148867b131202fc192865f04f2001c1b882f91106457c8d391710d82126c5b782751ecd058618380be81c72a8470d800102e24fac18f891703c61c8a02eca9900b9028e253822c80bb0c1c12b8b730146017407180710c460c1c0388de300e20c1c0198e1b08fe0c6488081eb08c1038e019840d1ea60ab40a7853d187217e47b0405d860e103402e8071017f4a240b8405d829e058418389f50e7e14f403b8bb90002231470d853908ae245c411805d0e41028e183803301461b0415b91031ec62a5485340a3860e1dc48b8831906460c94411915f014609641838033017e09cc15a842b2205028e05180e30fdd02fe0198f1f017e3d8212bca9905960254183867b052209dc13c82a306e20be48af91710d82111c12b42cb96e6025418382b78522197c13c801306e20be40b8915f00e245c4360849309323d6c9398e78853f19f49df929900c60c4206cc54b0fd9028e183853d24ea12f441993490c4a207c22a805d81b2042a00bc0a3002e0f7c14f84bb00ba0c220b4c16925b9028e14f8339014505a61fd92f902d10ace29880a6855b00cc5288f5e854f039c00f82c70196074451942a58b8e4dac8f1849c810f19f400d8467010e0d54314428b8a6a306c5db4283a6424ce4218425580e2279211bc2550aed028e00b8237014509d661c8f6484e73fcc81d80bf214909be0f4869884cb171c5b7425b955e18a48aa81ba84af00cc1e8911a84270d84109420b850e082c16f827283270f5c0c9818b0f8e0b3212ac6470c3e0dd2129cad1055a145a109c21304ed09463d986d682f712b45fb8575119205ea09ac1cf004e04d2127c7bd0e1a246c37c8a0709ba189c47c42058fc244ac10240a38cfa12ec14f83df25ea1b64051826c81d712cc075423789762e82116c3ab180e10aa111c06f0fdd0886617862d27fd087e25884750b3d00be01786890c560d1c9d692a6843b0874607421791e645c48d191311691084e13d8287070e0512026c6890099057600f815c840319e415941ef81ee22fa0f5c0330a09078e1ca82648347007c180402b83ea00aa07fc01101fd05e60bc80228337007c5b1416d8066066a0a3c1012171048e019816c8203138c01140bf81f2251a05dc1eb252900fe011803f1f4602fc05d8fa9012a3e4c03b81230cf20f440804123807e02ec7d480bf012a3e4c206871100663e9c9dc8fab00ee14e47d24105857a0a5439740bf807e3ebc01180bb1f523e8c36080bf0cf203241e8812302033dc40828fac817f008c01f8fa301763ea40198fa71f4a23cc331912b115602fc7d5845526de3bdc9a5811f05460f4416a821a817f008c01f80bb1f5210347d18487277201ac7d68ef7260e30849b740bb807e040401f80bf1f4e02ec2048679187219347d681230f2a) (ReplayFast.packedGroup 6 0x466119830b00ea2af2051c71d18921b04051823503060b4c7bf40a3989201a4536827d046a07ec42e91a710b244c447e82a315d60c8c18c86c10306001c3f68077093600a40518bc51416153c286809e8147060c7f5409f80aa0ab2034c67f0d0e0464092808d00d2028c04f8183025e0b4411a8a67144a01c403a86c102e63f640608f6a85a304bc181818322461b04319412f8606156431192eb016721f44419131234e0e7a04fc08d000e00fc03481250d0e19fc335809f21b216741b880b3235e04bc86d409f811a001c01f812500d2046434486870cda0afc2ce8371033e0b441c5809f21ba196c82742d1800e071c2e4934b0265027e1c580c701ee027a0cfd159129105ce36083b2813f285c04f40a38d1619fc3438119024a02340348007014640bc8038183076a40ca051c0070cca028c35280150c39028e1928559260e45ec4338865234e24246f687190e6501a604680070d121a1c05190252002060c03490268147023409281190d121a1c33f817305a2060c0519117223608d43608a2481471a240c180150cfe19b43328303170e4bac88c88830b8e469c1ff82eb0a163f248358529033e10c405190a285b31b0488c42d1823205cc00a8125011a001c34486870cfe19b401f90cf219a167489d8371007243442e386c1000e45cc5258883063646f20b9c08d05a219fc34481730d0e24e416c4173846a05ca16cc1831dc61ca488d42d18232023400381250d121a1c33f803f219e4334762823b17f241241688a17237a01dc27542d18d120234003867f219a3b1411d8687219e3cf403884ea85930c0c05cc59d183a29b2046c12501721a2c1648687011a42f433f8ffd059b0b6c85d424d8a6a0b42081c66b0cca1b7a046c68b0cfe1a1c08c808d024a0b2405c80b10cd60d1403881030b7a00042ac88db025e2dbc809410382321a2c33f808d01621a1c1a281031f72404c03888e2848f0b7c76b416b9f0a031c08d83931ee5040e09280b90592023408185590cd604bc5ea4103824a02e42ac82c9011a19ac375812f11ad02e604681190162046409282c9011a1a2c3448f49017242dc34390ed0cd604bc7a480710f1a4154063908d0726403205cc68b0d1242dc05c81030f4a3eca081c67f0d121a2c87590b71da2090c038866b0cca040c2279211025e0ff205cc68b0d120054768900d0cfe1a2434590eb216e090c335812f1431023609286890d1602e409281190d0e19fc345808d003200540b590fb071e3d3a0b5c16b0ab2091c35d8ed8848f1564123416b8ab243e47a685c700e2235a046c12502321a1c33f868b0cda1994046824d059a43e436087b902d60b62166c559059a3b64123c2470dd60162126d0f71dae43ec22d85c70d82228457a875b1f7209348a1905a811b049408c86870d16199404690fb0d8222843dc82171f720b7e126888c85b343e482c90910722067c7db408d824a0b2408c868b0cda199404682cd217d02362ac82cd0b7a02347dd905d033e4ad428682d5a34e2c8480a42cd8d822b1a055c27101560f146e542c996e6046215bc0c71f29056e19388dc817343bc05c900c824b056c08c812516e6051a092c68b02b60494536859d04fa0dc4422900e824b056c345812482b7001c343867f02b6447486a8183076a44820adc67f056e060c0ad8069223d056e0c18325170e056c81642b7800e434c0d08dcd0a210ad600390c10306440a156c6c12229068600382c882e708cc77041198d121a1c33f868b02e60ab400382b503420464814900503060b8208cc00705d2001c29882b70232400215bc235242a365c81241a18cfe199429e82b7059a060c254911f16aa1b0442f81a124ee233c91a42cd8a7a001c33f86e521a50ade29e80070d121a1c15b84a90bf2435215bc53d03060c041858235148e18fc50c85c722350ad633f868b0d0e1a240b982ad000e0ad48619105220e2e1c80c42b58cfe1a2c343868902e60ab400382b5062e430215ac67f0d0e1a2c3448173055a0b3400382b51aba14d415b42cd800e407486382d522150ade3d0901a856b184c00382b5218a060c360910c856b37b48ac88d2855b4a6c15690e52016437c87090e305be4fbc85a88d10616146a156c6e521d243cc878900f08aa290c45288a911d223bc9788e5f045e0c2c1ef814682e71a24343867f0d160b34003929b05be0ab4807900d02e64042156c68b0cfe1a1c34482cd05be001c94d82ad21d243cc8788a43115223bc72a42ad8d1619fc3438689059a0b7c003929b055a43ac8768f490eb20c1c2568994855b001c343867f0d160b6400386870d1619ac22a8baf269222a48d1850b1bda0ab487d8783056d0ab60038baf1152468c6f68f4f0a1616e447788ad104e0c1c97682ad05690b7e00390e52016437c87090e305b74fbc46888e701850b3634486870cfe0b3416f82db218243f418bd0ff05aa405a16fc2cd05be12a429e86870cfe0c5c86a85f921a50c5e3448687060219fc3438b4122390c06185853d148e18fc88942df8d121a1c33f82df20520ba6801902b204208d422a8a5717d10b7e34486870cfe14c416f90010232401216fc67f03060b7c170d2b920610b7e29886890d0e1e84357902485b70b3433f868705b63ffc80d87a120390b6e166867f0d0e0b6c8619105170e441a16dc6870cfe0b6c54b90c485b7))) (q (ReplayFast.packedGroup 6 0x220c48a85bd0d2a07fc221823f05f245d497487210b2e157c22c828104820ec42f8889e814f021408d80b10202102433c8c39068a01bc00a81671ffa404c80780b916ea06540b54081803e04040118085023601cc00a80b1081219e461c8711006e173c0258a3f068a059c0d8806f0102404c5ba8fde810304040b38313032e2b3404090bb0eb242f2040c341032e2afc1a687d1017207640538a8503fe110c0f283b9050209fc3f8824510ee1a5c1548acb0dc22ada039c01f0046009403980810202021408d80c504fa29b401f80d51d163ec206ac7110236059c06e869d01a90376875900d21da037429e875919160dc411c40d581aa3edc7b9877f1f71035626381710a7205ec1b8841a818b0404062934b19160afc1b8803f02ce210a062c101018a16741b88381137242d479c82c11ff9031601f854b02ce44fa053c85d10b64d448af82731f71020638887bd0d0e11ac1e886a7066e08dc2b585eb13860afc26e84f11286149404086cf0ca102063cf8271117501ce03480d508d61c3408080850236009418985492536384c040934b052e0afc15e82af0042153c00881012536477c0a8811f148201cc91180010142236c45684a70a121064870408182024a6c2a4870d035e03148ef808114da0afc053408180d2020412740c586260082040c70d23be053c09c8271018a244c25f86db05de0202062c14f0d9a1b0c55180c5010302041948be28273073413c40d582020214012816701aa167413c8c8b007e152c48640d582020c4c2a4929b02ce03544b6806906e20b2c9a58297072e19c43cd879318561b5c3738495184d035632e858f1851022e255803e810b0d5c080806b94020afc705805f988600fa011c1011d82008c27182c91d2d008e0118e5d1d05007e02f801f0cfe00e4760808b15523b5c3a48ed300563b442ac80b90b7a3a0a02fc8df004500860b3896c803f022c08b80250cfe2aa404581eb003e05e4042802100be0354002800d1c264ee462d806b04f209ec4d8826306c1017e0aa805f0f510356010813702760f3460782630679017e02f8924810b00fc0c1867f1552152494d8084811719fc3a94085862600fc0c1867f155200940f5865d060a30a200fc67f0ce62aa4381802502f2007c53682bf0b3a2f0c709827d052e28044e1822106e20e240838c5b028a046c0f5808525fe0d9c131844f001a06ec60785b7267a018409c80d5011601dc0b2818321be19743804165a16a30fc823408b82360e0404592a91e7d04ce38881bf0a45045e8fd847b0c5216bc3d4407b807201ea053c6c5138501ee0c18007007e0afc5008206807301ec01c8007030600fc36080a700a629b415f859d01622274800827d14020dc479e90cf038e45cc03881971106202c420913d091e05f2053c007030600fc0298a6d057e167415a827d052e28041b88f3d038e01c42568c3f2092029c865840d0e2203e48a193b9219a30547628afd022e44f486786431011029e2e48a8c807300e403d8183000e00fc15f859d14020dc40e38077014e227400383430e1205c2083cc5b0b81029e0038183007e0afc50081c700ee29b414b8107014e1f044438c2e814f001c86990c51e82029c1a18c3f0a52436464d904c820f001c0c1803f057e28040e380770d2606840838343187e14e48638117208d041e3498007030600fc15f8a01038e01dc10883430a721f8428390c6807301ec0b280390306001c2818069007e29b415f859d052e28041b881c70b9246bc08390c70ea64312083c183000e2274099403980f6140c0c18007007e00e453682bf0b3a0a5c5008371038e067c2e481070265059603d81e90306001c01f8a6d057e167414a829714020dc41c481c700ee17248d781071e86140425690d9077e49b2083c2bf140229b428180690e1a1ef44e182b10df21b2426084db122646fc2ee854f0c9e23e2051c6eb0ab2254a03dc0a3020e01ea097d3691a06110208cc2210f924ffa083c6c1000e041c01f811914da0afc2ce850100e212b414a90db24da4ffc22783c90109041e18286c1000e041c03a807700e20f8c08c80b91fae3e8478286730e060b1414b86d91a061b5a08cc03f12463d12083c007180600fc071cb710b3901ee03d80a30d82001c86890270606038c533886105b1038e03a80711f9a248c7b140a38d82028c03a80710936038c08c8325000e041c437887104fa33647a241198d8219e400380c91e2e3dac5588f0507a216747b383711521038e7e289231eb5028e1a180a3000e302c01f89910b39028e3608007203e4024819867907a20c14051902d1762038c81885bf1d41041e4388f1680f7014c00380550d8201ec04f80251c1e3b7c17a8fc480f71a2403d809f800e049203dc007013e041c234807b023240c4776823317ae126c50c41198066028a083c67902e61d0c2098033025e01ec2ff8119060a028c5a78eec813f00cc219809e80f7278c233812f00f63a840fd8c01181a3faa03dc07b08ce04bc18581070e8607ea083c46713c63abc18481651cf101ee0fd8c0108ce04bc119807b13c6117c55a854f0286226c08c407b8066278c233812f205a3ba483a830b0466050c5d8844310b221743ff882512823f9c083852900f62ecc00c8f6683f7119c0b9c02b025d04667f58f9102323aba097c0070bfe00fa092c053007d) (q (ReplayFast.packedGroup 6 0x3e4019805d009e402c7f78f7327c606e2027c05d018a1a74026840d0e224ee4011801f00660004456804f00de437c7d881ed21c501be062801f009a00cc01790eb025a3d22027cc8b15320dc449a803e809b0314011805d003e013c03d929b00de403c84790e100ee00bc87487df08fe43c40268f4a80df0314011929b018a008c02e8aa10dca422a018c03121bd013614b804c809f0314011804f0d8201bc044d0150952439a037c0230d82017400380d5154201dc0b290090a664322027c0c5007205aa01dc02f120a007a017c03b003d00b647f86b68047008c25b84b100de041c01784a70cf2102402e808b0112013c016815f011a403a016d00d0d16069c26282b9005a04044ac895f1b5e0202027cfef023604d41c2804e82bf01dc2e4914f03ee46dc24f84c702be30e4809415fa742138c7be408996e6022c01184b7096201bc08384bb094e017408d8101003e01dc46291a301122cac7a5408980ee23148d187dd100a065c0b0808904fa035c5368b2b1f69041e07c815f0ada04ca045c07b00df007c01a8023097612c402e859b011601bc00380230976017401f854b02c901be04680230976129c083929100de0174360909480df01bc00f8161032e1f7413e880514da022406b8118820f1b047a840d98d8243e2046c1010cf2006c09a829d041e0e84027c2b912bd00be01184b1096e19e40178347083e15c458340238cf210240118c99009e30e404680b580560492046c08d0cf210240278c39004610c400280031932007c01a8727141207ac12d821d027502360118c99009e19e4218810101b2060c00c801f011a09e413d859d04fa02d2046c04f01b2060c01184290cf2041c335808d253a173c93e84fb1cb6240a083c371009e19e420480d90ce21e4c2f286dc81b3013c33c80230862001400c842909fe102461c8c990202000c227801f006a00fc2ce82bf020e033c26084f3087e04cc03d90bd216e051c3758434809f008c64c810100ba19e42188019085213fc045803f02f2013c94888c52346036408f803302d64ad45b740d980ba008c64c86790862006421484ff0116040401f804f0232113c34a408b8b3a29b41d18172809f008c02e8c9901aa012603b81648047012401182d680931b0401180490a52017406a8101217e013c550816a809f008c024852900ba080494888b11ea1008e06c84090cf2012402e8171023630e4294808b00060014210802315760fac02785470b6216940ed813714da09f40bd404f95760174294801f006a181436e827d02f6013c2ff817d805600fa0bdc077036e077c2ce83710702051c2e48cca811703640b880690cf2017408d817b0f56167c2d6817d011505ee03b84090e4e0afc02f408b8b3e017408d8077003e00d40bd848504fa022a0bec4fd09e62242045c053011505ee33c801f006a1b6436e87050f5e0d1c2424171881219e400f8035003605c4148938510064bd422081b281b314fc2e7815f0e221eac33c8705261e1b6413e80d900ba07d408d807709550366382867907a21924148803f09a6167415f87910ded012603d80d900d219e441c853f0a8203e401980d90cd6007c01a867f0e0a12140a4859f0af2000c024852681b3007c003817b0cf2102433887110a8214fc41c817d01b62c4c02e801f006a1c140a48b9d01b105f600f8035007e2e741e9417b800e0174014852902f62a840038183007e068486981070b3905ee003805d005214a403b817b02ca37320bdc00727d60594900417980ba007c01a825f0a9505ce0da838c82e319ec09a93c7053a0ea20b2cbd7003d04d60168daf05860514197868b0586092411540b982ca0b9c6f7405d807204d405c805d007d02e609a8101017209f414b805d1c1612aa02ec0b9052e007c01a82bf00b902d61518e0b016a111487540b59c161fb442e8d331f6e02d47a640b9826a09dc15f803f04f20dc457881010072046403a80b8826b04d41628212829f0d941b4820c826b053c125836306ba0da409a800701ee09641488b6902762bc42a79291023216f408f803302d612a436090e682d71b0487a413581ee04d20b2cb0f271a37ba0a7c67b01ee09641488af104f208241b882fd06b60d943a78bbb000e046403a8170823f1b0487741198d823eea053c233060a1f2c5bc81fc810b1cec13d403b88ae0c3c4bd401f8072007c06280850076029c3608fbb021b397401f40dd86c20372082c279020a09ea06ec0bf04f5021601c808481ab06a40348028810b031400f8084818b2eec08040bfa7fe0f24397826303761d8c08c40b9926a4a42053c0390d82007c0538101059242fa053c101003e00e494840858d823b62039c4ef0109007e053801f00e6004c12e880280e7029c039801f000e0a4433d92f51d2e006c13c80bf1d9d029e00f80a724661342053c01f070a020414389ae80e7007c2778073010b020414c4073803e01cc125868b1cce0ae47178227051e09ec18c854b021902061c2871680e7007c01bc29114d9007e01c801e8047384c39783ed1125007e0118085023600940808073081219e40588c39003e42dc80690ed1e9201dc217805b006e0e4c874401f803e04040118085023601cc05884090cf230e4040834502ce029c05c90f3072642f205cc10101720b340a340b981720e4c70e8e2121e2095c7da875910ba) (ReplayFast.packedGroup 6 0x74416380ca80f3008c0c1829b01ce02942068409002201e444c8b170c1606ac0ae82a7028a1fec176816909a605240cd85c512ae06644c1409b8016039406d80a1007e039c06581d1140201bc19d80e7001a004404d40a181b60394037800b001a00440c180a101ce032c0e8833b0137026c06c85e70289028607280d70306036c072840d0cde102c3368011021203e405082a10289026e08381ad0135041e206866f0cda041a050c40d001a19bc33681ab031606341d180a10bfa041e2ed88ed0c3e1d5207cc40d0cde102c33681090306036c072800d070e064a072c0db00c60d8206fc01103f20a4c0f1827881b719b4017802881b306ac1ee8b1681af09ec89282770786215a04bc09701630d7c1ae81a2812f0f0c0088bcb028a0e8c58b408d86ca0d8c0d1408b80160f2c1e680ca810f0074201406f8cd219b404b8100809315740244039803a494a016c01d11e5006e016801d1f6a00547d8801b1f7601bc2988fb30c2605fc7dc401b805a3ed400a8fb10a62007401681c51f6900567b98015010e00947d94015805a3ed429a80150072022a00ac0150036022a043cf73003a00b47da917123462cac5db808c802b021c00a80b11f75005600e89e31f6619d400a802d1f6a085c7c240878cea102461c8086816302c4063869c8163007401680bd1f69028e00e9274811b0adc7c2408b9d0600b47da808b1ee6021c29a802d1f6a10240ce82311f76382c708408b803a3ecc0168fb51f6e0c343318559234e3ee444e8fbb04ca3dca043c01d005a3ed47b985351f72006c3098fb2803700b47da840b004a01bc7418fb1011619d434180871ee60c1c00d8c011f0a3f9c40f91f511a24dac7dd401b805a3ed47dc802b1b8a00fc7c2801b17f5022e01c8087805a3ed429a8f72807301bc7d88025003a3a0c01c8fb7010e0074346802d1f6a102c0e285531f7600fc38689b4810f00747db802d1f6a3ee401583f1007e46947c285c9127e3e52037c01d004a3a0c0168fb50a62022c03780868117007420e8ef880df0094741806f00562bdc01f406f80de3eec205819d003a00b47da8531010f27c47db406f805a4ae47da405d803a198a02cc0711de5015e182804c809f0074111404d803a18ca024c3271055010600e863a80770074639402d803a00bc7ca803b005a3ec403180410c6a00fa020c67d25320c449df403b803a00e670587ee805b0074331802d1c161fb2016c01d0072199c33580331f6600b47dc88f3123223ec4428663116a00bc7ca840d00763a0c3128f72807700742d08f850ac605d491583271f6e00fc13082fe8073007401680331f66198c45a802f1f2a03ec20682291d0600e42d082b308aa4ee47db4039803a00bc7ca80fb07763be2016c02d00fe0f42016c1e11f62121c7db80331f661c3c016402f803a1d6a016c01d0449008e0038183007d007e3f7801d818a007c0118039003a016a00fc04100a600b401d802f0072007c7da90e100ea20548798b750556015200fc01f0082014c205802d007600e4024869d0fda21740268057102a0674092853b21c501360208053005600fc0438049005a008c01c803121ca2f948454049807601042058af107160a4409c80b4808300b401d802f004600e400e801f20aa43a486f84090cf202c461c8f4921da01c406f900c805b00bc0118039005a383c874402d881e014c016803f0cf62a6412c8291027e00bc01c801f1c1e43c44e78f4a805b014c00f802f007201043398e0f1f6a43c403a83ff0fbe117442e802c808300ec2058c39005500ee01786c1007203140b580890072008c062811f003e1b040298119006a097c7a880d7202a00e401180c5023e00ec092801f0d82007482e8053023201d43ee87fd02862504020822f0486113c3ec80d88077031400f86c1003a00e482e8023023e014c08c80750fba1ff44628823052200ec87388bd252100ee01c80c50d822a647a8829104b219ec011811f003e103c4e7813f01b100be01186c1007200cc01780c521dd00be019840d004600e400f8711012a031484693b900ee43ac01790b70fda2174720900c805f00cc01c8023018a103438893b921d6007482a8095211a01dc00f8a9905223d244e788c50fba437c41187fd117a4032011c03b018a1b0401c801d004600bc4ae905c805f008c01c801d005e0d5c54c811b155a02c4829402f804600e400e802f20a63d1c2ad807112a500be33c84090072007461c895d0146416a011c6c10072007400f802320ba439c87a84090cf20f4487d8563005e4ee406d83271ea201c4203402f8d82007401c905d0cf20f4487d8563003e036489b88b3105a1b0401c867907a243ec00e905d003e056c9484023803e00e400e802320ae414c5438711012a02c433c93b9206e3c6c61c9059174a416c47f81bd16e64112011c01f0072008c870840d0e2202549dc908b21c601dc374845b243222dc26080e50d4e4392011c039003e102433c8023016230e47a590f300e21f5c5ba82ab028d008e33c8409003e00e404a8b73023601dc61c8a090fda2174011856300b21f5c85d40238072007c85e853b21ed007602e801d0046001c06a8049007d008e062804d00660074011805d0d821a7402790ef005e439a00ec04d01f21034011801f006a29b48a18291052e0072027c04d081a1c449dc80c50046)))) (q (q (ReplayFast.packedGroup 6 0x354094859d057e0b147918185017e087c2cd80ca81370c0c04d412d851a072208bc1012089041681b80fb20ad03e617b84bb19160a5c9a7846481bf037c8094031820e00c2072c02b0d1a07d401984330062041c0c08b2c81070a4433d9369025e0fcc1d38104802f19e425d8017216e039404190e881cb005c85b900d06160bdc294867907a243b407290eb0bea0fda041c821211a020c11685c721dd037654c8057216d028e096801e80d738bc0518357242601aa061c0711885020e041809521d1020e03c90df06ae3d243fb900c80f3030c0518b730202025403c889d060a00ac87690e9010607ac08b900d04b614d46e2820320aa163400d4083a1d6020c80640c3814601e444e809516e604040a390b7217a3ff44098083217501e603c80a399ce008a03cc05700f10186193806080f32dcc0808095113a01e4219803f028e07ac08b81671ffa096c760828b0b1a411203cc0a3005a01e44739131007e051c85d90bd018603742ac9137027501e607c90f121ee01e409ec087003501e603c806102120dc419385b918c903e6049808722be006c09f80f9123a04f209fd0f301f248ac76980c720ad04f60b1813b049a091a09dc16316b6223474b41398046005206ec56301b900560438014826f12b454c8f4a826b1bdc27086f48263167472e801a825b01dc7364039895a00e200ec01d18d504a600e871c810700740414127803a09d2036c01d00d9047e00e8320823700741524119803a0c32089c01d031d02f600e80bc822300740a64109803a222a083c01d031103fe00e8cbe81f300742a940ef803a04f2076c01d15b5039e00e934881cb00743b540df803a2b1a06ec01d02e9036e00e8a7481b3007432a40d7803a1f8a066c01d267d02c600e83f0814b0074692409d803a49da04dc01d0ee1025e00e912c812700748b8408d803a23d2045c01d22c9021600e849c81030074252406f9142006a000c00102a1019600e809280c7007410b4061803a48f201dc053003500a600e88a2804300748b44011803a23ea005cd43000319a45648001081a01bc204929b0626152401040018002004401d859d0bce020404b8153011a002c57c802880770afc073915b102e145a014c1a309da1024337840b0cda1ef41bb8ad30e99002e073806f001600340d184ed00764ed409d802901160cf201dc00b03ae23ac066401180220074288803f003a198c56d83ff1ef900a6005800d02a60d7409d4011802200fc15e808480230004008806300c200a401d8065131500ee031827704fa00ea04cc01d23a100ee17e803b007d01961998153016247ca014c06304ee0184000801100ca00a42c2857303be02640a9829302890266037800b001a1024205899f265a0ccc133402980160034337866d0052076c09b86470c6223e2014c023081a05dc3368029007e19bc0a9815506fa05148f888f90ea20eb41d181dd060a05ba032c27d00c2008c000840d00de002c00684090cde102c336801100ca051413383ad0746062c52d81910bb6193c3b6899f024e04a43a8406588120004005866f081619b4008833302a602c43a88573133e08bc00e88f1007d018607783f5004619a4008806105ca0bb404c40618022018c077800b00ca000403081550512102420582f1013a1c2c23e4063804619a4008806307ea03bc16e82e30133027404c860b04a1018e031803f028a368c1b88079803a45aa031c001002202c4199800102a60a8c189836f045e00748e740018022018c03c809b014a000418c88708003007420580b100461034204866f0cda1d441cc86571482176c26e8aa713ae23ec53480011302125c4bf40a5803a0044031807901621034005866f081619b40528751073229045538157047a08bc8e782a326950296008806300f202c404d803f00160d6c1af835d00ce035c05285a7060a0362052c0630022002c1af835d00ce113c18c80a5081a102c33680db0a9e162c43482a31601036e031835f002201e404d80b101ae0d6c06c8305007d035e337866d02610296008806300f202c404d802307e619bc33680a506b6035c1e08011013602941af835b01620fcc20580d714de03664b789650226256a06bc40b081a29042068409081615143d98a6f0e2a25ca052c0b1081a19bc205866d02120292058c00b0812102c1b5836d0eca1d8c4cf40a5881a002c337840b0cda1d441cc8a410b1616ac11e836314de25ac4b2811112b5026e206866f081619b404680b10ea20e642c584e906b102361b5836d034501e60508079209e060c06b4079881a01bc1a0840b0b1e018c03c80d9219e0c8c0c18975014a02345c7896a80f30074206840b22260c8c3f781cf00ea3f42031c01d081a01bc205809b0b1e0d0403c80630142035c06d91130646073a06dc40d0816036488d83230b8e03fc4bb40d98ab60c8c4ba40d7881a102483d906520e645fc7f440a1803a1442031c01d01b6103404d807900de0d04205858f007e02844ba871b003a102c05280d700c615643f780751f11018e206907100c6037206bc01d081a102c2b1855d08063f1a052c01d081a029406b84031fa1035e00e840b0ab6100c7e540a5881a102c8368f8f20f6228483940a1881a102c1928323038641b47c788a120f501e601180790142037c53b40a180f2008c1f480ec80f3008c073800b00f2) (q (ReplayFast.packedGroup 6 0x13c0f4802b034e005c018803c805700ec00b802b0baa1a3403f816d034e01040278055021e014c5648e0b0226405476c830704a900ee00b81a70082014c086801a805700c40d3801700821f4c01590bc806300c402780b100a900c63e98041009e0404010804721f2005c01890f70d1a00242e381070075011e00b80310082008408085d521ed00c600b804100421c940188101005642ea018c055064e005c0208021009e01fc01880251daa4044988807115923d32018c0170d22011c125807f0c7a00c4010804900e63bb2024c0310092005c34880470496008403990308093015400b8691008e08bc193804f0aba00840f4807f10524c440a1844f00e201240f8834f1ead00c602d80310201016e0278055064e157400b8041004240440128ed516be0baa018c04f00aa0c9c2ae85cb002e1a44023824b0042013c0f481a500620a64055909a802f010406a802100fe0024002801721d604040fa805b00c2479202dc0d50042005c020805b21d5018606a8021002e013c02a855d064e335c81140178082035402781e900aa01840fa810121be005c7a480710256035402781f5020201040f490df00fe00348768c3921de0c1409885c706e20442030c04101aa0024002883f0cbe42da018c83b07060a62010c0610012001401881e70042018c027850300aa043c04c865d0136028c1838cd705161af2051c0990136018c010804f006201fc00280de8133026403f8c8c81370154010806300c20024002803103ce3b448068143009e140c087807f06821974876858f064e01245278a6f029e0562030c031000a013c02a8061013600c48fd85290132002400281e70042018c027805500fe003485b83051b8a2064876409b815200c204cc0a3013200c40108063009e026c05480bd139601c479c409b813602640108063000a197c760409b8146013c02a809b00c6008400480050062079c80680a3009e01540a1853505e6207c468936a8137038404d40a3813200c40108063217e028c0548ed88147013c02a80a300c60024002803103ce0084877855b01c248ba051c0630042405204cc02100c6013c02a8099014602dc5db9014816f028c010806305a9028e04c83052582026e02a894f009d026600480050062079c0108063002e030c7a4403d8baa4392018c02100c6013c0f4850300aa01fc0068031165a30e404d855d21c900c6010804f03d2018c01e90df0a0601a40048030807b0154027855b013602640f4806300422a6401e8f468137013c0f480630042402c02a807f001a30e40e58cd68133018c010804f03d2019e85a80ed201500f60108063009e07a42818055165a01c49cc40218042026402e803d009e07a428183af07fe014c7ba403d80aa0c8c04d821b0432017411782a300aa013c2ad832303d2002400288b5105e10ec5458349023a113c26081b7016e050401e80d300ce3a1204dd12b0059026604c805513b6013a04cc02100aa0c8c003809b009e07a409290c08043026402a8b450041026602780f100aa00840e08009000a079c00380991d8a11ec0514099809e01540108323028632ba010c0f1001200140f38007013200848004099809e01542ad80988043008429491fb00aa002400281e70646085474c4021801200140f3802100aa038c19180070e5503c622780a3809e01545c4852901c601fc002842d094e00240f38323014601ec813936b11aa236c8db888503a60bec03a83711605038e02a91dd009d0356027891d00a9028e5c4852900fe0014216800903ce015402780a323ba01ec03f8005085a129c5c485290012079c00380d500aa0c8c02785370606220c70d91a700e24dac7b140d5809e00fc86882bf0236032e2608c2e814701ec29480070146032c02a8323009e14dc181888307fe274441291a702164dac0a08ee509da3f32065c4a70a52013c02a810f001200fc86885570236130405640a38a52001c0278055021e00242c08a590606130401f85570159018e0048005062a0402030c07f00c5013e02780418082015202dc0cb0201011e03f8009000a011a027c1a700c2016c6488ffd079e013c785405b80b6018407d830701460f3c83e803f00ee038a051c0fb014501860d3805b00aa01fc1e880ed00c2404a02dc05b01aa1f4c02a810f01fa2d4c228405b80aa0354191809b00aa1f4c02d80d58fa6051c0d380ed201d032e004800500fe13bc065820f243e13bc34781c881971a3c096405b819a317401f4059805e035202ac02f00b60154003805880b7069c02a80f700b6370c03f80c19592028a02dc1f500aa016607b80d480ab016402d8055000e069c829405b805e07a402d8055001200140038105062a047c4ce405f824e1fb202dc05f00ab030402c800900b601dc065904720be015401585c90d1a03fa065c05b00ee030402c81e9024603cc3ba8303019604040a540cb83060aec837405b8182016c091826e80b701642da80c120be00940808ea91fc224c402d40c180b2007c06080cb01da3f82065c01f00ee07a462680c1060601d408f8011133a221407882f901f60dc42ce8f8a8183016403b85b480f3001c834405f800e069c02d405980fe030402c805f065604e202fc05900f203f202cc0c101921f4c02f807500b10306002865f0196030407c40cb82020024002801d1e323c6c0c1801f00ee) (ReplayFast.packedGroup 5 0x41f2002c011001200140098677005e422c6409090802700240604011852229b400a4009803a003c00880090952004c7a34009802214d40078017051e2bc43208008802f00fc0248a6c8023003c008900b1e160a7c7fe401396e601ac0648f388023012457892b90011003e0fa8059001e3974673801a801f002400287a500dd001600280530279000e0198003000b007406e8f488007001400180370035000e0018039009e131c00780d921c5003e00286771412020a002c003009e019a001c039006a04f40018711000a009400b800f09a6136c51a400f8e22009415f8a6d113a167420680110f7e1e3c2dd800f015a109c081804a80231e7436486f6800b025415f859d0b721e64002854f0a1e07cc1bc8077002613040084013887a45340404011857e29b42ce8297004100163cc8711006200149a7801909a60082001c0090022217c02e88b5011a46dc01c813d14da16741b882bf006a000c2e0801308b604642a780170b72035c14b87b51722008637b834b019e03440138186802709f48089235052242ea001c00914da16741d182bf0cd6199c387802109821be41e4828507aa0e34069801301a2000c04882828043199c45a84c9087210f422780210b72144c63c80848043153c3878667104a29b413e8039005614a46f8802100aa158c07a901280ab01e47ef9235022d008601d80211e5500e609e840d14da01541478039003a39c202ac0551d2e01541648ec080ab013c01e800b003a3d1a027c087003629b415f804f00aa016c74b800b185e3c2c26080da80b7004442f827d0a7a48d404e84ad00910156027808700360afc0658064809f021c00d8a6d052e017402f805d1be23d32024c29705223ce2006c00d028d00160028132808f00148a14041800a4cd201ec005111900ee0028a1680730014935400b800a002a018c0050a4500ae0028520804b00142924017800a149a007c005001d004e002818c801b01340fa810104d90026002800d21ce00947a884ad00e2005c00490bf002600ac01990ef081a025c2638030804b005c00490bf001a439c015803321de009400d84c724822e8c87c4031a276006a00bc02b006643bc76c8017001a439a015c00d011243d2012c0050016005c76c4021881207ba00cc01901d500060028000802f115c00b80391ea1005e22b801726960a5c15f801b00ea03bc2538441243243e200bc4c71246006a006c00d003a3d42006c4f9217e00260769014800b013c2818055021e03f400b81e9034e00c4020802b21ca1a34010807f001a0024002802500762cb408380ff003601c40728f47216a0fe49df828f25ba03a4105403b8082))) (q (q (ReplayFast.packedGroup 4 0x171c7e2401181da4072005c00300460014005800f02123f0c450910e8017000c003817c800b001402b80130006001c01f8a6d0b3a0e8c029800f057e01ec0088ec700163cfc25680a5017e434a008c003000e01ec00892b91d9900460018007007e002c00e8204800b0014008800f013e000a008c0130006001c21984570022006c01f82bf00d229b403284c10dea008425681208043004c01a840f000e084461786cb21a61204134823b1759006e032802d08ae000c008801b005210542f784df046644c43ff912b087602bc0228043274e08642a785950c2a050408a82cf0632008405d807d003d00860098d77008236f200dc45701cd004622b80e70006029c001800715c1003e001800714de01340084009857e00240074019800a03b4748803d1fc1004e02b8012802f02840014015968a000a009c00300f6001c01f859d06e20afc8928093019a457c00984c1002a2c3c0ea8ad0802b001c00a4013805a44c4009843d0a9e024c8af8003000e00fc2ce8371019a29b415f840d002a011c02c8def0b1a023c02880b8802b29ac17c4013806600460018007007e40042ce83710115003e15f8ad1004e2c6409a400d80ba03b40364009902e094a002c0a7000703140028003001a00140018b7321c204dc947809c800b00240078005005e) (ReplayFast.packedGroup 3 0x5c00a800f0016000402e891d07fe3e3a000c00b0036005c000800d00050006000800301da029c74f400b8036005400780110016000c0c1859d06e2002400e800500310076191801f0ab602cc17d4009807a002200dc015001e004400b800b0006001c01f9087007a339c2ce90dd06e2171c4e6904f001300ec00440158006001c05a40118026005c00590ab002640ac001800721aa00444988ee68023004c001800721aa031c00a90728017002c00980050006001c861910716824062005c00b0022004c0018325121601a402982bf116e248400785591ad100460018005000e0044863400b8016000c0118005010e)) (q (ReplayFast.packedGroup 2 0x140048053001d00260098003000e00fc44e859d00120dc4005808b2005002e0018007001640244ed90508017171c0018007007e16741b889cd1fba29ac54840058026000c003803f00020014861907f024a339c536859d057e003c864837107060e1c2e389cd208e37bc58782e7098209ac0a240018022) (ReplayFast.packedGroup 0 0x2f00ae00040018007007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43674 : (runProg 6 (evenMask 217) (s43674,get4 s43674 0) p43674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h57 h58 h69 h74 h85 h89 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s43674 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3357,(R Z7206 u74 74),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z920,Z4903,Z920,Z920⟩,⟨(R u96 Z1655 96),Z5561,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2378 112),Z6373,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z261,Z3559,Z7402,Z261⟩,⟨Z1112,Z5058,Z1112,Z1112⟩,⟨Z1867,Z5728,Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z6734,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z472,Z3800,Z7739,Z472⟩,⟨(R u25 Z1313 25),Z5178,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨(R u112 Z2076 112),Z5958,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2866 u54 54),Z6895,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z650,Z4656,Z650,Z650⟩,⟨(R Z1490 u21 21),Z5338,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2232,Z6166,Z2232,Z2232⟩,⟨Z3121,Z7053,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3413,(R Z7258 u74 74),(R u65 Z116 65)⟩,⟨Z971,Z4932,Z971,Z971⟩,⟨Z1753,Z5614,Z1753,Z1753⟩,⟨(R u112 Z2429 112),Z6423,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3620,Z7454,(R Z298 u69 69)⟩,⟨(R u118 Z1141 118),Z5077,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z5752,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6763 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3857,Z7832,(R (R Z538 u3 3) u9 9)⟩,⟨(R u25 Z1373 25),Z5211,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2131,Z6004,Z2131,Z2131⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),Z6925,(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨Z692,Z4761,Z692,Z692⟩,⟨(R u96 Z1546 96),Z5365,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),(R Z6226 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3155 u117 117),Z7081,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3447,Z7305,(R (R Z163 u2 2) u3 3)⟩,⟨Z1004,Z4985,Z1004,Z1004⟩,⟨Z1797,Z5652,Z1797,Z1797⟩,⟨(R u48 Z2468 48),Z6568,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z332,Z3661,Z7522,Z332⟩,⟨Z1191,Z5116,Z1191,Z1191⟩,⟨Z1977,Z5799,Z1977,Z1977⟩,⟨(R u49 (R u37 Z2698 37) 49),Z6793,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨Z565,Z3876,Z565,Z565⟩,⟨(R Z1410 u89 89),Z5250,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2167,Z6062,Z2167,Z2167⟩,⟨Z3032,Z6953,Z3032,Z3032⟩⟩,⟨⟨Z739,Z4803,Z739,Z739⟩,⟨(R u32 Z1582 32),Z5402,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u37 Z2306 37),Z6270,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R u119 Z3252 119),Z7131,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z188,Z3498,Z7355,Z188⟩,⟨Z1031,Z5016,Z1031,Z1031⟩,⟨Z1844,Z5694,Z1844,Z1844⟩,⟨(R u112 Z2487 112),Z6670,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z377,Z3724,Z7590,Z377⟩,⟨(R u96 Z1235 96),Z5138,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z5867,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2820 119),Z6850,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R Z617 u74 74),Z4148,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1446 96),Z5278,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2208,Z6110,Z2208,Z2208⟩,⟨Z3086,Z7007,Z3086,Z3086⟩⟩,⟨⟨Z775,Z4844,Z775,Z775⟩,⟨(R u32 Z1633 32),Z5464,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2345 u101 101),Z6322,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3319,(R Z7178 u74 74),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R Z7214 u74 74),(R u65 Z25 65)⟩,⟨(R Z931 u81 81),Z4911,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5576,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2388 112),Z6378,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R Z269 u2 2),Z3589,Z7410,(R Z269 u2 2)⟩,⟨(R u85 Z1124 85),Z5062,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1873 37),Z5733,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6741,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3829,Z7753,(R (R Z481 u2 2) u9 9)⟩,⟨Z1324,Z5186,Z1324,Z1324⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5966,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2872 119),(R Z6903 u74 74),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z663,Z4735,Z663,Z663⟩,⟨(R u85 Z1507 85),Z5344,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2236,(R Z6174 u74 74),Z2236,Z2236⟩,⟨(R Z3131 u57 57),Z7059,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3422,(R Z7272 u74 74),(R u65 Z126 65)⟩,⟨(R Z985 u81 81),Z4942,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1759,Z5632,Z1759,Z1759⟩,⟨(R u112 Z2433 112),Z6442,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z303,Z3637,Z7468,Z303⟩,⟨(R (R Z1170 u21 21) u55 55),Z5087,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u37 Z1925 37),Z5771,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨Z2669,Z6769,Z2669,Z2669⟩⟩,⟨⟨Z545,Z3862,Z545,Z545⟩,⟨Z1377,Z5226,Z1377,Z1377⟩,⟨Z2136,Z6024,Z2136,Z2136⟩,⟨Z3006,Z6932,Z3006,Z3006⟩⟩,⟨⟨Z697,Z4772,Z697,Z697⟩,⟨(R u96 Z1556 96),Z5371,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),Z6234,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u58 Z3164 58),Z7088,(R u58 Z3164 58),(R u58 Z3164 58)⟩⟩⟩,⟨⟨⟨Z173,Z3455,Z7311,Z173⟩,⟨Z1016,Z4991,Z1016,Z1016⟩,⟨Z1814,Z5662,Z1814,Z1814⟩,⟨(R u112 Z2474 112),Z6580,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z346,Z3670,Z7530,Z346⟩,⟨Z1201,Z5122,Z1201,Z1201⟩,⟨(R u37 Z1992 37),Z5832,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u118 Z2775 118),Z6800,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z580,Z3880,Z580,Z580⟩,⟨(R u32 Z1418 32),Z5258,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6076,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3044,Z6962,Z3044,Z3044⟩⟩,⟨⟨Z747,Z4821,Z747,Z747⟩,⟨(R u96 Z1602 96),Z5410,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u37 Z2313 37),Z6287,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3260,Z7139,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z192,Z3506,Z7363,Z192⟩,⟨Z1038,Z5030,Z1038,Z1038⟩,⟨Z1848,Z5700,Z1848,Z1848⟩,⟨(R u113 Z2509 113),Z6713,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z382,Z3761,Z7598,Z382⟩,⟨(R u96 Z1242 96),Z5143,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),Z5871,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2830 119),Z6868,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z622,Z4212,Z622,Z622⟩,⟨(R u96 Z1456 96),Z5298,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2217,Z6116,Z2217,Z2217⟩,⟨(R Z3101 u122 122),Z7025,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4854,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z5499,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2350 48),Z6341,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3323,(R Z7186 u74 74),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3385,(R Z7221 u74 74),(R u65 Z62 65)⟩,⟨Z936,Z4921,Z936,Z936⟩,⟨Z1723,Z5590,Z1723,Z1723⟩,⟨(R u48 Z2404 48),Z6398,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z287,Z3596,Z7417,Z287⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5067,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u37 Z1880 37),Z5743,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u113 Z2617 113),(R Z6748 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z518,Z3842,Z7776,Z518⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5194,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2113,Z5972,Z2113,Z2113⟩,⟨(R u113 Z2936 113),(R Z6910 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z669 u69 69),Z4744,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1521 32),Z5350,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2240,(R Z6184 u74 74),Z2240,Z2240⟩,⟨Z3137,Z7067,Z3137,Z3137⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3430,(R Z7282 u74 74),(R u65 Z130 65)⟩,⟨Z990,Z4957,Z990,Z990⟩,⟨Z1763,Z5636,Z1763,Z1763⟩,⟨(R u112 Z2437 112),Z6534,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z314,Z3644,Z7478,Z314⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5095,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u118 Z1962 118),Z5782,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2673,Z6779,Z2673,Z2673⟩⟩,⟨⟨Z557,Z3868,Z557,Z557⟩,⟨Z1395,Z5237,Z1395,Z1395⟩,⟨(R u58 Z2144 58),(R Z6034 u74 74),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6939,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4778,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1573 32),Z5375,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),Z6242,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u118 Z3193 118),Z7097,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z178,Z3463,Z7319,Z178⟩,⟨Z1021,Z4997,Z1021,Z1021⟩,⟨Z1819,Z5669,Z1819,Z1819⟩,⟨(R u112 Z2478 112),Z6600,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3697,Z7538,(R Z350 u69 69)⟩,⟨(R u32 Z1210 32),Z5127,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2010,Z5852,Z2010,Z2010⟩,⟨(R u118 Z2779 118),Z6809,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z591,Z3885,Z591,Z591⟩,⟨(R u32 Z1425 32),Z5262,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2191,Z6080,Z2191,Z2191⟩,⟨Z3049,Z6970,Z3049,Z3049⟩⟩,⟨⟨Z764,Z4831,Z764,Z764⟩,⟨(R u96 Z1606 96),Z5415,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2328,Z6297,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7156,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3531,Z7377,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1070 85),Z5042,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1853,Z5712,Z1853,Z1853⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6718,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z403,Z3765,Z7612,Z403⟩,⟨Z1250,Z5147,Z1250,Z1250⟩,⟨(R u112 Z2058 112),(R Z5887 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6884 u74 74),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z632,Z4460,Z632,Z632⟩,⟨Z1466,Z5305,Z1466,Z1466⟩,⟨Z2224,Z6132,Z2224,Z2224⟩,⟨Z3107,(R Z7039 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4863,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),Z5508,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2360 48),Z6346,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3327,(R Z7192 u74 74),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3395,(R Z7250 u74 74),(R u65 Z68 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4927,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5597,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6414,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3616,Z7446,(R Z294 u69 69)⟩,⟨(R u118 Z1134 118),Z5071,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u37 Z1887 37),Z5747,(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2647,(R Z6755 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3852,Z7786,(R (R Z533 u3 3) u9 9)⟩,⟨Z1360,Z5198,Z1360,Z1360⟩,⟨Z2121,Z5980,Z2121,Z2121⟩,⟨(R u58 Z2962 58),Z6918,(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨Z677,Z4755,Z677,Z677⟩,⟨(R u32 Z1531 32),Z5357,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),(R Z6206 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3147,Z7073,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z159,Z3437,Z7297,Z159⟩,⟨Z998,Z4979,Z998,Z998⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5644,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z6548,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z321 u3 3),Z3654,Z7494,(R Z321 u3 3)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5104,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1968,Z5787,Z1968,Z1968⟩,⟨Z2677,Z6786,Z2677,Z2677⟩⟩,⟨⟨Z561,Z3872,Z561,Z561⟩,⟨Z1406,Z5242,Z1406,Z1406⟩,⟨(R u58 Z2153 58),Z6045,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨Z3028,Z6946,Z3028,Z3028⟩⟩,⟨⟨Z735,Z4788,Z735,Z735⟩,⟨(R u32 Z1578 32),Z5391,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,Z6260,Z2295,Z2295⟩,⟨(R Z3235 u55 55),Z7105,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z184,Z3489,Z7326,Z184⟩,⟨Z1025,Z5007,Z1025,Z1025⟩,⟨Z1824,Z5683,Z1824,Z1824⟩,⟨(R u112 Z2482 112),Z6648,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z357,Z3704,Z7555,Z357⟩,⟨(R u32 Z1219 32),Z5133,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2022 119),Z5862,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6817,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R Z612 u74 74),Z4032,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1432 32),Z5266,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2203,Z6100,Z2203,Z2203⟩,⟨(R u58 Z3054 58),Z6999,(R u58 Z3054 58),(R u58 Z3054 58)⟩⟩,⟨⟨Z771,Z4838,Z771,Z771⟩,⟨(R u32 Z1627 32),Z5443,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2340,Z6310,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7172,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3542,Z7387,Z247⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5052,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1858,Z5716,Z1858,Z1858⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6730,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,Z7622,(R u65 Z447 65)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5160,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2067 112),Z5946,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6888,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R Z639 u9 9),Z4536,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u25 Z1478 25),Z5322,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨Z2228,Z6146,Z2228,Z2228⟩,⟨Z3114,(R Z7046 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4877,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5534,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2364 48),Z6362,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,(R Z7200 u74 74),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R Z7208 u74 74),(R u65 Z19 65)⟩,⟨Z922,Z4904,Z922,Z922⟩,⟨(R u96 Z1656 96),Z5565,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2385 112),Z6374,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z262,Z3560,Z7404,Z262⟩,⟨(R (R Z1119 u21 21) u54 54),Z5059,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1868,Z5729,Z1868,Z1868⟩,⟨(R u113 Z2604 113),Z6735,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z475,Z3823,Z7740,Z475⟩,⟨(R u25 Z1315 25),Z5183,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨(R u119 (R u118 Z2867 118) 119),Z6899,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨Z651,Z4660,Z651,Z651⟩,⟨(R u85 Z1500 85),Z5339,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2233,Z6168,Z2233,Z2233⟩,⟨Z3125,Z7054,Z3125,Z3125⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3417,(R Z7259 u74 74),(R u65 Z117 65)⟩,⟨Z979,Z4939,Z979,Z979⟩,⟨Z1754,Z5618,Z1754,Z1754⟩,⟨(R u112 Z2430 112),Z6424,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z299,Z3632,Z7455,Z299⟩,⟨Z1148,Z5078,Z1148,Z1148⟩,⟨(R u37 (R Z1896 u33 33) 37),Z5764,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨Z2664,Z6764,Z2664,Z2664⟩⟩,⟨⟨Z541,Z3859,Z7842,Z541⟩,⟨(R u25 Z1374 25),Z5213,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2133,Z6006,Z2133,Z2133⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),Z6926,(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨Z693,Z4763,Z693,Z693⟩,⟨(R u96 Z1547 96),Z5368,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),(R Z6228 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3156 u117 117),Z7082,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3451,Z7306,(R (R Z164 u2 2) u3 3)⟩,⟨Z1005,Z4986,Z1005,Z1005⟩,⟨Z1798,Z5657,Z1798,Z1798⟩,⟨(R u48 Z2471 48),Z6574,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z335,Z3663,Z7524,Z335⟩,⟨(R u119 Z1192 119),Z5117,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u37 Z1978 37),Z5816,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u118 Z2771 118),Z6796,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z567,Z3877,Z567,Z567⟩,⟨Z1411,Z5252,Z1411,Z1411⟩,⟨(R Z2183 u122 122),Z6064,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3034,Z6957,Z3034,Z3034⟩⟩,⟨⟨Z740,Z4806,Z740,Z740⟩,⟨(R u96 Z1599 96),Z5404,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u37 Z2309 37),Z6272,(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨(R u119 Z3254 119),Z7135,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z189,Z3500,Z7356,Z189⟩,⟨Z1035,Z5019,Z1035,Z1035⟩,⟨Z1845,Z5695,Z1845,Z1845⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6672,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z378,Z3756,Z7591,Z378⟩,⟨(R u96 Z1236 96),Z5139,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z5868,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2821 119),Z6854,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z618,Z4172,Z618,Z618⟩,⟨(R u96 Z1450 96),Z5280,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2209,Z6113,Z2209,Z2209⟩,⟨Z3087,Z7008,Z3087,Z3087⟩⟩,⟨⟨Z777,Z4846,Z777,Z777⟩,⟨(R u32 Z1636 32),Z5474,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2346 u101 101),Z6324,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3320,(R Z7179 u74 74),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R Z7217 u74 74),(R u65 Z27 65)⟩,⟨(R Z932 u81 81),Z4912,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5581,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2389 112),Z6380,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3591,Z7413,(R Z270 u2 2)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5063,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u37 Z1874 37),Z5738,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6742,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3830,Z7757,(R (R Z483 u2 2) u9 9)⟩,⟨(R u58 Z1327 58),Z5188,(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5969,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u118 Z2879 118),(R Z6904 u74 74),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z665 u69 69),Z4738,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1512 85),Z5345,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2237,(R Z6178 u74 74),Z2237,Z2237⟩,⟨Z3132,Z7061,Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3424,(R Z7276 u74 74),(R u65 Z127 65)⟩,⟨(R Z986 u81 81),Z4946,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1760,Z5633,Z1760,Z1760⟩,⟨(R u112 Z2434 112),Z6444,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z308,Z3639,Z7472,Z308⟩,⟨(R (R Z1172 u21 21) u55 55),Z5090,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u37 Z1929 37),Z5775,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨Z2670,Z6773,Z2670,Z2670⟩⟩,⟨⟨Z551,Z3863,Z551,Z551⟩,⟨Z1380,Z5230,Z1380,Z1380⟩,⟨Z2138,Z6026,Z2138,Z2138⟩,⟨Z3009,Z6933,Z3009,Z3009⟩⟩,⟨⟨Z705,Z4773,Z705,Z705⟩,⟨(R u96 Z1558 96),Z5372,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z6236,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u58 Z3165 58),Z7089,(R u58 Z3165 58),(R u58 Z3165 58)⟩⟩⟩,⟨⟨⟨Z174,Z3456,Z7313,Z174⟩,⟨Z1017,Z4992,Z1017,Z1017⟩,⟨Z1815,Z5664,Z1815,Z1815⟩,⟨(R u112 Z2475 112),Z6594,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3675,Z7532,(R Z347 u69 69)⟩,⟨(R u32 Z1203 32),Z5123,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1995,Z5834,Z1995,Z1995⟩,⟨(R u118 Z2776 118),Z6804,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z586,Z3881,Z586,Z586⟩,⟨(R u32 Z1419 32),Z5259,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6077,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3046,Z6964,Z3046,Z3046⟩⟩,⟨⟨Z748,Z4826,Z748,Z748⟩,⟨(R u96 Z1603 96),Z5411,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2314,Z6288,Z2314,Z2314⟩,⟨Z3264,Z7143,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z193,Z3510,Z7364,Z193⟩,⟨Z1039,Z5031,Z1039,Z1039⟩,⟨Z1850,Z5702,Z1850,Z1850⟩,⟨(R u113 Z2512 113),(R Z6714 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z383,Z3762,Z7599,Z383⟩,⟨(R u96 Z1244 96),Z5144,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),Z5872,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2831 119),Z6872,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z626,Z4424,Z626,Z626⟩,⟨(R u96 Z1457 96),Z5300,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2218,Z6118,Z2218,Z2218⟩,⟨Z3103,Z7036,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4859,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z5500,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2351 48),Z6342,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3324,(R Z7187 u74 74),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3388,(R Z7225 u74 74),(R u65 Z64 65)⟩,⟨Z941,Z4924,Z941,Z941⟩,⟨(R (R Z1734 u2 2) u33 33),Z5591,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2405 48),Z6400,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z289,Z3613,Z7421,Z289⟩,⟨(R u85 Z1129 85),Z5068,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1881 37),Z5744,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2628,(R Z6749 u74 74),Z2628,Z2628⟩⟩,⟨⟨Z519,Z3847,Z7780,Z519⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5195,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨Z2115,Z5974,Z2115,Z2115⟩,⟨(R (R Z2942 u89 89) u122 122),(R Z6911 u74 74),(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩⟩,⟨⟨(R Z670 u69 69),Z4745,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1522 32),Z5351,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2241,(R Z6194 u74 74),Z2241,Z2241⟩,⟨Z3138,Z7068,Z3138,Z3138⟩⟩⟩,⟨⟨⟨Z139,Z3433,(R Z7292 u74 74),Z139⟩,⟨Z992,Z4969,Z992,Z992⟩,⟨Z1765,Z5637,Z1765,Z1765⟩,⟨(R u48 Z2456 48),Z6542,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z315,Z3647,Z7488,Z315⟩,⟨(R u119 Z1181 119),Z5097,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1963,Z5784,Z1963,Z1963⟩,⟨Z2674,Z6780,Z2674,Z2674⟩⟩,⟨⟨Z558,Z3869,Z558,Z558⟩,⟨Z1396,Z5239,Z1396,Z1396⟩,⟨Z2145,(R Z6036 u74 74),Z2145,Z2145⟩,⟨(R (R Z3023 u51 51) u57 57),Z6940,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4779,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1574 32),Z5376,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),Z6244,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3207 u122 122),Z7098,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨Z180,Z3464,Z7322,Z180⟩,⟨Z1022,Z4999,Z1022,Z1022⟩,⟨Z1820,Z5675,Z1820,Z1820⟩,⟨(R u112 Z2479 112),Z6630,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3699,Z7546,(R Z352 u69 69)⟩,⟨(R u32 Z1212 32),Z5128,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2013 119),Z5855,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u118 Z2780 118),Z6811,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z599,Z3886,Z599,Z599⟩,⟨(R u32 Z1426 32),Z5263,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2200,Z6094,Z2200,Z2200⟩,⟨Z3050,Z6992,Z3050,Z3050⟩⟩,⟨⟨Z765,Z4832,Z765,Z765⟩,⟨(R u96 Z1607 96),Z5416,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2331,Z6298,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7157,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3533,Z7381,(R u1 Z205 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5047,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1854,Z5713,Z1854,Z1854⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6721,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z404,Z3767,Z7616,Z404⟩,⟨(R u25 Z1255 25),Z5148,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 Z2061 112),Z5891,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6885,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z633,Z4464,Z633,Z633⟩,⟨(R u25 Z1472 25),Z5306,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨Z2225,Z6134,Z2225,Z2225⟩,⟨Z3108,(R Z7040 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4867,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z5511,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),Z6350,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3328,(R Z7193 u74 74),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3397,(R Z7251 u74 74),(R u65 Z71 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4928,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z5601,Z1749,Z1749⟩,⟨(R u48 Z2410 48),Z6416,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3617,Z7447,(R Z295 u69 69)⟩,⟨(R u118 Z1137 118),Z5072,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u37 Z1891 37),Z5748,(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨Z2648,(R Z6757 u74 74),Z2648,Z2648⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3854,Z7796,(R (R Z534 u3 3) u9 9)⟩,⟨(R u25 Z1362 25),Z5202,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2122,Z5990,Z2122,Z2122⟩,⟨(R u58 Z2965 58),Z6919,(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨Z678,Z4756,Z678,Z678⟩,⟨(R u32 Z1533 32),Z5359,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2249 48),(R Z6208 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3150,Z7075,Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z160,Z3439,Z7298,Z160⟩,⟨Z999,Z4981,Z999,Z999⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5648,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6562,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z322 u3 3),Z3656,Z7495,(R Z322 u3 3)⟩,⟨(R u85 Z1188 85),Z5105,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u118 Z1969 118),Z5788,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2678,Z6787,Z2678,Z2678⟩⟩,⟨⟨Z562,Z3873,Z562,Z562⟩,⟨(R Z1407 u89 89),Z5244,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u58 Z2155 58),Z6046,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨Z3029,Z6949,Z3029,Z3029⟩⟩,⟨⟨Z736,Z4789,Z736,Z736⟩,⟨(R u32 Z1579 32),Z5393,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u37 Z2300 37),Z6266,(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨(R Z3236 u55 55),Z7106,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z185,Z3493,Z7330,Z185⟩,⟨Z1028,Z5012,Z1028,Z1028⟩,⟨Z1828,Z5684,Z1828,Z1828⟩,⟨(R u112 Z2483 112),Z6650,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z359,Z3706,Z7556,Z359⟩,⟨(R u32 Z1221 32),Z5134,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2023 119),Z5863,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6842,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R Z613 u74 74),Z4072,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1440 96),Z5267,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2204,(R Z6102 u74 74),Z2204,Z2204⟩,⟨(R u58 Z3055 58),Z7000,(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨Z772,Z4839,Z772,Z772⟩,⟨(R u32 Z1628 32),Z5449,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2342 u101 101),Z6312,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7173 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z249,Z3553,Z7397,Z249⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5054,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1860,Z5718,Z1860,Z1860⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6731 u74 74),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3774,Z7632,(R u65 Z450 65)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5162,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2071 112),Z5951,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2840,Z6891,Z2840,Z2840⟩⟩,⟨⟨(R Z640 u9 9),Z4596,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u25 Z1479 25),Z5325,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨Z2229,Z6148,Z2229,Z2229⟩,⟨Z3115,(R Z7047 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4878,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5537,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2375 112),Z6364,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,(R Z7201 u74 74),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R Z7209 u74 74),(R u65 Z21 65)⟩,⟨Z923,Z4909,Z923,Z923⟩,⟨(R u96 Z1657 96),Z5573,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2386 112),Z6375,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z263,Z3561,Z7405,Z263⟩,⟨(R Z1121 u54 54),Z5060,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1869,Z5730,Z1869,Z1869⟩,⟨(R u113 Z2605 113),Z6738,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z478,Z3826,Z7748,Z478⟩,⟨(R u58 (R u25 Z1316 25) 58),Z5184,(R u58 (R u25 Z1316 25) 58),(R u58 (R u25 Z1316 25) 58)⟩,⟨Z2084,(R Z5962 u74 74),Z2084,Z2084⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6900,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z656,Z4664,Z656,Z656⟩,⟨(R u85 Z1501 85),Z5340,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2234,(R Z6170 u74 74),Z2234,Z2234⟩,⟨(R Z3127 u57 57),Z7055,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3418,(R Z7263 u74 74),(R u65 Z118 65)⟩,⟨Z980,Z4940,Z980,Z980⟩,⟨Z1756,Z5622,Z1756,Z1756⟩,⟨(R u112 Z2431 112),Z6426,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z300,Z3633,Z7459,Z300⟩,⟨Z1154,Z5083,Z1154,Z1154⟩,⟨(R u37 (R Z1897 u33 33) 37),Z5765,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨Z2666,Z6765,Z2666,Z2666⟩⟩,⟨⟨Z542,Z3860,Z542,Z542⟩,⟨(R u25 Z1375 25),Z5217,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2134,Z6008,Z2134,Z2134⟩,⟨Z2999,Z6930,Z2999,Z2999⟩⟩,⟨⟨Z694,Z4768,Z694,Z694⟩,⟨(R u96 Z1548 96),Z5369,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),(R Z6230 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3157 u117 117),Z7085,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3452,Z7307,(R (R Z165 u2 2) u3 3)⟩,⟨Z1014,Z4988,Z1014,Z1014⟩,⟨Z1812,Z5658,Z1812,Z1812⟩,⟨(R u112 Z2472 112),Z6576,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z336,Z3665,Z7525,Z336⟩,⟨(R u119 Z1193 119),Z5119,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u37 Z1988 37),Z5830,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u118 Z2773 118),Z6797,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z573,Z3878,Z573,Z573⟩,⟨(R Z1412 u89 89),Z5253,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2184 u74 74),Z6066,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3035,Z6958,Z3035,Z3035⟩⟩,⟨⟨Z741,Z4816,Z741,Z741⟩,⟨(R u96 Z1600 96),Z5405,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u37 Z2310 37),Z6285,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R u119 Z3255 119),Z7136,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z190,Z3503,Z7360,Z190⟩,⟨Z1036,Z5022,Z1036,Z1036⟩,⟨Z1846,Z5696,Z1846,Z1846⟩,⟨(R u113 Z2506 113),Z6710,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z379,Z3758,Z7595,Z379⟩,⟨(R u96 Z1238 96),Z5140,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),Z5869,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2822 119),Z6855,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z620,Z4204,Z620,Z620⟩,⟨(R u96 Z1451 96),Z5287,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2212,Z6114,Z2212,Z2212⟩,⟨Z3088,Z7020,Z3088,Z3088⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4848,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1640 32),Z5478,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R Z2347 u101 101),Z6326,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3321,(R Z7181 u74 74),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R Z7218 u74 74),(R u65 Z32 65)⟩,⟨(R Z933 u81 81),Z4915,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5585,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2402 48),Z6394,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z272 u2 2),Z3594,Z7414,(R Z272 u2 2)⟩,⟨(R u85 Z1126 85),Z5064,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1875 37),Z5741,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u113 Z2615 113),Z6746,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3831,Z7758,(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5190,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5970,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2930 113),(R Z6907 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z666 u69 69),Z4741,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1515 u89 89),Z5347,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2238,(R Z6180 u74 74),Z2238,Z2238⟩,⟨Z3134,Z7062,Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3427,(R Z7277 u74 74),(R u65 Z128 65)⟩,⟨(R Z988 u81 81),Z4947,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1761,Z5634,Z1761,Z1761⟩,⟨(R u112 Z2435 112),Z6446,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z309,Z3641,Z7473,Z309⟩,⟨(R u85 Z1175 85),Z5091,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1931 37),Z5776,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2671,Z6777,Z2671,Z2671⟩⟩,⟨⟨Z554,Z3864,Z554,Z554⟩,⟨Z1385,Z5235,Z1385,Z1385⟩,⟨(R u58 Z2142 58),Z6030,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3018,Z6936,Z3018,Z3018⟩⟩,⟨⟨Z706,Z4774,Z706,Z706⟩,⟨(R u96 Z1559 96),Z5373,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),Z6238,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3182 u54 54),Z7093,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z175,Z3460,Z7314,Z175⟩,⟨Z1018,Z4994,Z1018,Z1018⟩,⟨Z1817,Z5666,Z1817,Z1817⟩,⟨(R u112 Z2476 112),Z6596,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3677,Z7533,(R Z348 u69 69)⟩,⟨(R u32 Z1206 32),Z5124,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2002 u55 55),Z5836,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 Z2777 118),Z6805,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z588,Z3882,Z588,Z588⟩,⟨(R u32 Z1420 32),Z5260,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6078,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3047,Z6965,Z3047,Z3047⟩⟩,⟨⟨Z749,Z4828,Z749,Z749⟩,⟨(R u96 Z1604 96),Z5413,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u37 Z2315 37),Z6290,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7144,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3515,Z7368,(R u1 Z195 1)⟩,⟨Z1040,Z5035,Z1040,Z1040⟩,⟨Z1851,Z5706,Z1851,Z1851⟩,⟨(R u113 Z2513 113),Z6715,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z385,Z3763,Z7603,Z385⟩,⟨(R u96 Z1245 96),Z5145,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z5875,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2832 119),Z6873,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z627,Z4444,Z627,Z627⟩,⟨(R u96 Z1458 96),Z5303,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2219,Z6120,Z2219,Z2219⟩,⟨(R Z3104 u122 122),(R Z7037 u74 74),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4861,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),Z5504,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),Z6343,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3325,(R Z7188 u74 74),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3392,(R Z7226 u74 74),(R u65 Z65 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4925,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5592,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6410,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z290,Z3614,Z7422,Z290⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5069,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u37 Z1885 37),Z5745,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2645,(R Z6750 u74 74),Z2645,Z2645⟩⟩,⟨⟨Z522,Z3848,Z7781,Z522⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5196,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨Z2116,Z5976,Z2116,Z2116⟩,⟨(R u58 Z2958 58),(R Z6915 u74 74),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨Z671,Z4746,Z671,Z671⟩,⟨(R u32 Z1523 32),Z5353,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),(R Z6198 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3141,Z7069,Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z141,Z3434,Z7293,Z141⟩,⟨Z993,Z4970,Z993,Z993⟩,⟨Z1770,Z5638,Z1770,Z1770⟩,⟨(R u48 Z2457 48),Z6544,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z316,Z3649,Z7491,Z316⟩,⟨(R u85 Z1185 85),Z5100,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u118 Z1966 118),Z5785,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2675,Z6783,Z2675,Z2675⟩⟩,⟨⟨Z559,Z3870,Z559,Z559⟩,⟨Z1403,Z5240,Z1403,Z1403⟩,⟨(R u58 Z2146 58),Z6038,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6944,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4786,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1575 32),Z5380,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z6254,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3211,Z7100,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z182,Z3465,Z7323,Z182⟩,⟨Z1023,Z5002,Z1023,Z1023⟩,⟨Z1821,Z5681,Z1821,Z1821⟩,⟨(R u112 Z2480 112),Z6632,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z353,Z3701,Z7550,Z353⟩,⟨(R u32 Z1215 32),Z5129,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2020 119),Z5856,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6812,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z600,Z3984,Z600,Z600⟩,⟨(R u32 Z1430 32),Z5264,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2201,Z6096,Z2201,Z2201⟩,⟨Z3051,Z6994,Z3051,Z3051⟩⟩,⟨⟨Z767,Z4833,Z767,Z767⟩,⟨(R u96 Z1608 96),Z5417,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,Z6299,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7161,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3534,Z7382,(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5048,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1856,Z5714,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6722,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z405,Z3769,Z7617,Z405⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5152,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u112 Z2064 112),Z5895,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6886,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z634,Z4492,Z634,Z634⟩,⟨(R u25 Z1473 25),Z5310,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨Z2226,Z6142,Z2226,Z2226⟩,⟨Z3109,(R Z7043 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z883,Z4869,Z883,Z883⟩,⟨(R u96 Z1649 96),Z5526,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2362 48),Z6352,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,(R Z7195 u74 74),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3399,(R Z7255 u74 74),(R Z87 u74 74)⟩,⟨Z967,Z4930,Z967,Z967⟩,⟨Z1750,Z5603,Z1750,Z1750⟩,⟨(R u48 Z2411 48),Z6421,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3618,Z7451,(R Z296 u69 69)⟩,⟨(R u118 Z1139 118),Z5075,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u37 (R Z1892 u33 33) 37),Z5750,(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6758 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3855,Z7821,(R (R Z536 u3 3) u9 9)⟩,⟨(R u25 Z1364 25),Z5203,(R u25 Z1364 25),(R u25 Z1364 25)⟩,⟨Z2125,Z5994,Z2125,Z2125⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),Z6922,(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨Z679,Z4757,Z679,Z679⟩,⟨(R u32 Z1534 32),Z5360,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2255 48),(R Z6210 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3152 u117 117),Z7076,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨Z161,Z3445,Z7300,Z161⟩,⟨Z1001,Z4983,Z1001,Z1001⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5649,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),Z6564,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z323 u3 3),Z3658,Z7499,(R Z323 u3 3)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5110,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u118 Z1970 118),Z5791,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2679,Z6791,Z2679,Z2679⟩⟩,⟨⟨Z563,Z3874,Z563,Z563⟩,⟨(R Z1408 u89 89),Z5247,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u58 Z2156 58),Z6048,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3030,Z6950,Z3030,Z3030⟩⟩,⟨⟨Z737,Z4793,Z737,Z737⟩,⟨(R u32 Z1580 32),Z5394,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2302,Z6267,Z2302,Z2302⟩,⟨(R u119 Z3248 119),Z7128,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z186,Z3495,Z7331,Z186⟩,⟨Z1029,Z5014,Z1029,Z1029⟩,⟨Z1834,Z5692,Z1834,Z1834⟩,⟨(R u112 Z2484 112),Z6652,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z365,Z3716,Z7566,Z365⟩,⟨(R u96 Z1229 96),Z5135,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2025 u101 101),Z5864,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6846,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R Z614 u74 74),Z4124,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1444 96),Z5272,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2205,(R Z6104 u74 74),Z2205,Z2205⟩,⟨(R u58 Z3056 58),Z7002,(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨Z773,Z4840,Z773,Z773⟩,⟨(R u32 Z1629 32),Z5451,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2343 u101 101),Z6314,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3317,(R Z7174 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z251,Z3555,Z7398,Z251⟩,⟨Z1095,Z5056,Z1095,Z1095⟩,⟨Z1865,Z5720,Z1865,Z1865⟩,⟨(R u113 Z2558 113),Z6732,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3794,Z7734,(R (R Z455 u74 74) u89 89)⟩,⟨Z1307,Z5167,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z5954,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6892,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R Z643 u9 9),Z4604,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1482,Z5335,Z1482,Z1482⟩,⟨Z2230,Z6162,Z2230,Z2230⟩,⟨Z3119,(R Z7051 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4882,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5547,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2376 112),Z6365,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,(R Z7202 u74 74),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R Z7213 u74 74),(R u65 Z23 65)⟩,⟨Z927,Z4910,Z927,Z927⟩,⟨(R u96 Z1658 96),Z5574,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2387 112),Z6376,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z267,Z3579,Z7409,Z267⟩,⟨(R u85 Z1122 85),Z5061,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1870,Z5731,Z1870,Z1870⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6739,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3827,Z7752,(R (R Z480 u2 2) u9 9)⟩,⟨(R u58 (R u25 Z1317 25) 58),Z5185,(R u58 (R u25 Z1317 25) 58),(R u58 (R u25 Z1317 25) 58)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5964 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z6901 u74 74),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z660,Z4732,Z660,Z660⟩,⟨(R u85 Z1506 85),Z5342,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2235,(R Z6172 u74 74),Z2235,Z2235⟩,⟨(R Z3130 u57 57),Z7058,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3420,(R Z7264 u74 74),(R u65 Z125 65)⟩,⟨(R Z984 u81 81),Z4941,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1758,Z5625,Z1758,Z1758⟩,⟨(R u112 Z2432 112),Z6428,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z302,Z3635,Z7460,Z302⟩,⟨Z1165,Z5086,Z1165,Z1165⟩,⟨Z1924,Z5766,Z1924,Z1924⟩,⟨Z2668,Z6766,Z2668,Z2668⟩⟩,⟨⟨Z544,Z3861,Z544,Z544⟩,⟨(R u25 Z1376 25),Z5224,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2135,Z6022,Z2135,Z2135⟩,⟨Z3005,Z6931,Z3005,Z3005⟩⟩,⟨⟨Z695,Z4769,Z695,Z695⟩,⟨(R u96 Z1549 96),Z5370,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),(R Z6232 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,Z7086,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z172,Z3454,Z7310,Z172⟩,⟨Z1015,Z4989,Z1015,Z1015⟩,⟨Z1813,Z5661,Z1813,Z1813⟩,⟨(R u112 Z2473 112),Z6578,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z343,Z3668,Z7529,Z343⟩,⟨(R u119 Z1194 119),Z5120,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u37 Z1990 37),Z5831,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u118 Z2774 118),Z6799,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z579,Z3879,Z579,Z579⟩,⟨(R u32 Z1414 32),Z5255,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6074,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3038,Z6961,Z3038,Z3038⟩⟩,⟨⟨Z742,Z4820,Z742,Z742⟩,⟨(R u96 Z1601 96),Z5409,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u37 Z2312 37),Z6286,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3256,Z7138,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z191,Z3505,Z7361,Z191⟩,⟨Z1037,Z5023,Z1037,Z1037⟩,⟨Z1847,Z5699,Z1847,Z1847⟩,⟨(R u113 Z2508 113),Z6712,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z380,Z3760,Z7596,Z380⟩,⟨(R u96 Z1241 96),Z5141,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),Z5870,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2823 119),Z6867,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z621,Z4208,Z621,Z621⟩,⟨(R u96 Z1452 96),Z5293,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2214,Z6115,Z2214,Z2214⟩,⟨(R Z3099 u122 122),Z7021,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4851,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z5483,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),Z6328,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3322,(R Z7182 u74 74),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3384,(R Z7220 u74 74),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z934 u81 81),Z4916,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨(R u48 Z2403 48),Z6396,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z285,Z3595,Z7416,Z285⟩,⟨(R u85 Z1127 85),Z5065,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1879 37),Z5742,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u113 Z2616 113),Z6747,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z3832,Z7768,Z512⟩,⟨(R (R Z1355 u89 89) u122 122),Z5192,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2110,Z5971,Z2110,Z2110⟩,⟨(R u113 Z2933 113),(R Z6908 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z668 u69 69),Z4742,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1520 32),Z5349,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2239,(R Z6182 u74 74),Z2239,Z2239⟩,⟨Z3135,Z7066,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3428,(R Z7281 u74 74),(R u65 Z129 65)⟩,⟨Z989,Z4950,Z989,Z989⟩,⟨Z1762,Z5635,Z1762,Z1762⟩,⟨(R u112 Z2436 112),Z6448,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z310,Z3642,Z7477,Z310⟩,⟨(R u85 Z1177 85),Z5092,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1950 u54 54),Z5781,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2672,Z6778,Z2672,Z2672⟩⟩,⟨⟨Z556,Z3866,Z556,Z556⟩,⟨Z1394,Z5236,Z1394,Z1394⟩,⟨Z2143,Z6032,Z2143,Z2143⟩,⟨(R (R Z3020 u51 51) u57 57),Z6937,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4775,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1560 96),Z5374,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),Z6240,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u118 Z3192 118),Z7094,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨Z177,Z3462,Z7318,Z177⟩,⟨Z1019,Z4996,Z1019,Z1019⟩,⟨Z1818,Z5668,Z1818,Z1818⟩,⟨(R u112 Z2477 112),Z6598,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3680,Z7537,(R Z349 u69 69)⟩,⟨(R u32 Z1209 32),Z5125,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2009 119),Z5837,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u118 Z2778 118),Z6808,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z590,Z3884,Z590,Z590⟩,⟨(R u32 Z1424 32),Z5261,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2189,Z6079,Z2189,Z2189⟩,⟨Z3048,Z6969,Z3048,Z3048⟩⟩,⟨⟨Z761,Z4830,Z761,Z761⟩,⟨(R u96 Z1605 96),Z5414,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2327,Z6294,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7152,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3528,Z7369,(R u1 Z199 1)⟩,⟨Z1041,Z5037,Z1041,Z1041⟩,⟨Z1852,Z5707,Z1852,Z1852⟩,⟨(R u113 Z2518 113),Z6717,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z391,Z3764,Z7604,Z391⟩,⟨(R u96 Z1247 96),Z5146,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),Z5879,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2833 119),Z6883,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z628,Z4448,Z628,Z628⟩,⟨Z1463,Z5304,Z1463,Z1463⟩,⟨Z2223,Z6130,Z2223,Z2223⟩,⟨Z3105,(R Z7038 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4862,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),Z5506,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),Z6344,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3326,(R Z7189 u74 74),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3394,(R Z7248 u74 74),(R u65 Z67 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4926,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5595,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6412,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z291,Z3615,Z7444,Z291⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5070,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u37 Z1886 37),Z5746,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2646,(R Z6751 u74 74),Z2646,Z2646⟩⟩,⟨⟨Z531,Z3849,Z7785,Z531⟩,⟨(R (R Z1359 u74 74) u122 122),Z5197,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2119,Z5978,Z2119,Z2119⟩,⟨(R u58 Z2959 58),(R Z6916 u74 74),(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨Z676,Z4751,Z676,Z676⟩,⟨(R u32 Z1530 32),Z5355,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),(R Z6200 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3144,Z7072,Z3144,Z3144⟩⟩⟩,⟨⟨⟨Z158,Z3436,Z7294,Z158⟩,⟨Z996,Z4974,Z996,Z996⟩,⟨(R (R Z1787 u3 3) u33 33),Z5643,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2458 48),Z6546,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z320,Z3651,Z7492,Z320⟩,⟨(R u85 Z1186 85),Z5102,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u118 Z1967 118),Z5786,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2676,Z6784,Z2676,Z2676⟩⟩,⟨⟨Z560,Z3871,Z560,Z560⟩,⟨Z1404,Z5241,Z1404,Z1404⟩,⟨(R u58 Z2150 58),Z6042,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨Z3026,Z6945,Z3026,Z3026⟩⟩,⟨⟨Z724,Z4787,Z724,Z724⟩,⟨(R u32 Z1576 32),Z5381,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),Z6258,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3234,Z7101,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z183,Z3488,Z7325,Z183⟩,⟨Z1024,Z5004,Z1024,Z1024⟩,⟨Z1822,Z5682,Z1822,Z1822⟩,⟨(R u112 Z2481 112),Z6646,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z354,Z3703,Z7551,Z354⟩,⟨(R u32 Z1218 32),Z5132,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,Z5857,Z2021,Z2021⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6816,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z611,Z4024,Z611,Z611⟩,⟨(R u32 Z1431 32),Z5265,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2202,Z6098,Z2202,Z2202⟩,⟨Z3052,Z6995,Z3052,Z3052⟩⟩,⟨⟨Z768,Z4834,Z768,Z768⟩,⟨Z1624,Z5436,Z1624,Z1624⟩,⟨Z2334,Z6300,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7162,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3540,Z7386,(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5050,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1857,Z5715,Z1857,Z1857⟩,⟨(R u113 Z2552 113),Z6729,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3771,Z7621,(R u65 Z443 65)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5158,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2065 112),Z5930,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6887,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z638,Z4496,Z638,Z638⟩,⟨Z1476,Z5312,Z1476,Z1476⟩,⟨Z2227,Z6143,Z2227,Z2227⟩,⟨Z3113,(R Z7044 u74 74),Z3113,Z3113⟩⟩,⟨⟨Z894,Z4873,Z894,Z894⟩,⟨(R u96 Z1650 96),Z5529,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2363 48),Z6361,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,(R Z7196 u74 74),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3412,(R Z7256 u74 74),(R u65 Z115 65)⟩,⟨Z968,Z4931,Z968,Z968⟩,⟨Z1751,Z5610,Z1751,Z1751⟩,⟨(R u112 Z2428 112),Z6422,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3619,Z7452,(R Z297 u69 69)⟩,⟨(R u118 Z1140 118),Z5076,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5751,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6762 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z537 u3 3),Z3856,Z7822,(R Z537 u3 3)⟩,⟨(R u25 Z1371 25),Z5210,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2130,Z6002,Z2130,Z2130⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),Z6923,(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩⟩,⟨⟨Z690,Z4758,Z690,Z690⟩,⟨(R u32 Z1535 32),Z5363,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2259 48),(R Z6212 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3153 u117 117),Z7080,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3446,Z7301,(R (R Z162 u2 2) u3 3)⟩,⟨Z1002,Z4984,Z1002,Z1002⟩,⟨Z1796,Z5650,Z1796,Z1796⟩,⟨(R u48 Z2466 48),Z6566,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z326 u3 3),Z3660,Z7500,(R Z326 u3 3)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5115,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R Z1972 u101 101),Z5797,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2680,Z6792,Z2680,Z2680⟩⟩,⟨⟨Z564,Z3875,Z564,Z564⟩,⟨(R Z1409 u89 89),Z5249,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2164,Z6050,Z2164,Z2164⟩,⟨Z3031,Z6952,Z3031,Z3031⟩⟩,⟨⟨Z738,Z4794,Z738,Z738⟩,⟨(R u32 Z1581 32),Z5395,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u37 Z2303 37),Z6268,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨(R u119 Z3251 119),Z7130,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z187,Z3496,Z7353,Z187⟩,⟨Z1030,Z5015,Z1030,Z1030⟩,⟨Z1843,Z5693,Z1843,Z1843⟩,⟨(R u112 Z2485 112),Z6668,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z374,Z3719,Z7588,Z374⟩,⟨(R u96 Z1232 96),Z5136,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z5866,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2818 119),Z6847,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z616,Z4144,Z616,Z616⟩,⟨(R u96 Z1445 96),Z5277,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2206,Z6106,Z2206,Z2206⟩,⟨Z3077,Z7003,Z3077,Z3077⟩⟩,⟨⟨Z774,Z4843,Z774,Z774⟩,⟨(R u32 Z1632 32),Z5459,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2344,Z6316,Z2344,Z2344⟩,⟨Z3318,(R Z7175 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z256,Z3557,Z7401,Z256⟩,⟨Z1107,Z5057,Z1107,Z1107⟩,⟨Z1866,Z5727,Z1866,Z1866⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6733,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z471,Z3799,Z7735,Z471⟩,⟨(R u25 Z1312 25),Z5173,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u112 Z2074 112),Z5956,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2865 u55 55),Z6894,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z644 u9 9),Z4624,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u25 Z1485 25),Z5336,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2231,Z6164,Z2231,Z2231⟩,⟨Z3120,(R Z7052 u74 74),Z3120,Z3120⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4891,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5548,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2377 112),Z6366,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,(R Z7205 u74 74),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43674 ok43674)
