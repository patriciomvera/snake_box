import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s34439 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3424567) (lf 115459861659686) (lf 286731)) (node (lf 10773132750418941878306) (lf 138546921832515) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 118211393151111) (lf 1080963974583681078) (lf 118211393151111) (lf 118211393151111)) (node (lf 16242229476) (lf 78074452492296) (lf 16242229476) (lf 16242229476))) (node (node (lf 9887797112474236461066) (lf 3408241) (lf 9224317901636362715206) (lf 9887797112474236461066)) (node (lf 59926403915789) (lf 6641539521041959993372) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 17247862817) (lf 5436465225) (lf 5436465225)) (node (lf 16175145169) (lf 9396125708) (lf 16175145169) (lf 16175145169))) (node (node (lf 10403111059) (lf 702645107102547992) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 9297969747952281223198) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 945844441963970574) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812360920) (lf 747687700647411732) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102815008792731) (lf 1080958476085649452) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 1080956278002286632) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 1098968479837356068) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 111060741619734) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3375433) (lf 1044926380263669798) (lf 13355786375)) (node (lf 1324087979945549858) (lf 9150404794865009737744) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 128107668906183) (lf 9298140900131284402234) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 909818393321062408) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3375481) (lf 1044950569519480914) (lf 1171471)) (node (lf 1450159) (lf 7822194192156302082076) (lf 1450159) (lf 1450159)) (node (lf 14027399313) (lf 10805641224) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768852) (lf 738668406630416398) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1252047979033067543) (lf 1080947480969371672) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825655833) (lf 837756400565698590) (lf 3825655833) (lf 3825655833)) (node (lf 9076798001593970114710) (lf 141300532297748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138555311210682) (lf 884756) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 51129237069845) (lf 1116991671687995444) (lf 51129237069845) (lf 51129237069845)) (node (lf 499761) (lf 9150404811357684154414) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 17248600134) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 747682207786909722) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92918464454791) (lf 3391829) (lf 137452242026566) (lf 92918464454791)) (node (lf 57727649128487) (lf 8043483061248158040088) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495254456089575501) (lf 1135017065716875336) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 9150666052579048063176) (lf 945866981549686792) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96217938911367) (lf 3539325) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583703057) (lf 9297996768450533867548) (lf 7583703057) (lf 7583703057)) (node (lf 981902380739747986) (lf 725162012774154252) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298262528114529304756) (lf 90169483231246) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7896026202252887867526) (lf 1080949679992627228) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622809) (lf 1134993975972691998) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 1157533965952270358) (lf 16711885013) (lf 16711885013)) (node (lf 14093889002893577470046) (lf 127550597431316) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 52228882915351) (lf 954873077803057219) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105521) (lf 8043618184630142189620) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 1157552660871446598) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 9224263834251578359834) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7379382255801213173892) (lf 3260771) (lf 16375513196) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 7379517368183718068248) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912858300559) (lf 9298140915524447191126) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314408012) (lf 84671790792716) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 82208726765350394861289480) (lf 783705503086960656) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 134702859460773) (lf 1134992876461064220) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269854716114) (lf 141296640294924) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9150697582724241866934) (lf 909835985910022158) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7969822190145161576584) (lf 783718698635870248) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094009373) (lf 9150422822457658785832) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139035) (lf 1157533966220705818) (lf 138003542139035) (lf 138003542139035)) (node (lf 3227907) (lf 9002758787979561713686) (lf 3227907) (lf 3227907))) (node (node (lf 8191075032088930599054) (lf 1117005965339246659) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 116561924391044) (lf 9150503894947532996662) (lf 116561924391044) (lf 116561924391044)) (node (lf 1810641) (lf 141301337915474) (lf 1810641) (lf 1810641)) (node (lf 3309863) (lf 127554355527716) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 135251071254566) (lf 1204357)) (node (lf 99517413531813) (lf 6862891436130552741904) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789254) (lf 8043681238323460374586) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2007269) (lf 9126969352) (lf 2007269) (lf 2007269))) (node (node (lf 95117487743109) (lf 3506545) (lf 1126008766681940038) (lf 95117487743109)) (node (lf 90673421238059478307602444) (lf 7600770212876601507868) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436448785) (lf 1157502079175065608) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 909835985775804428) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 756688304778575896) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322663) (lf 8043600158137004769310) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631447) (lf 1107974028549603342) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056315) (lf 1107975676205760532) (lf 2056315) (lf 2056315))) (node (node (lf 102815008776339) (lf 918829986595848227) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341871) (lf 7822230229749414133804) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 11140382753) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 1044917584170647574) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3539273) (lf 1098969576329019430) (lf 11208417415)) (node (lf 127005338443943) (lf 918813497277120528) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638143177) (lf 1116994970625966138) (lf 15638143177) (lf 15638143177)) (node (lf 62129453998121) (lf 9076545756577952743432) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603750411) (lf 3473785) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819226767) (lf 8043564128240474112028) (lf 12819226767) (lf 12819226767)) (node (lf 12470404365078758056002) (lf 1157540562082611208) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 136905641320629) (lf 111060204027918) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118207768879251) (lf 83571339976728) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825541145) (lf 918821193858514974) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 10805411860) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084845) (lf 111063962533908) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569877) (lf 900819985864507427) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564857) (lf 8855337970971087274030) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 2105546) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 108861986488346) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110512261111943) (lf 3490139) (lf 16376217716) (lf 110512261111943)) (node (lf 89464347826477860678582280) (lf 6715326495137909162008) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912724082829) (lf 1117004866230616140) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579047833768) (lf 1107996568135319560) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 783713206245908614) (lf 3441023) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16174686383) (lf 918820094346887196) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 1157515273583230988) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 91268994875406) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 13745439023113) (lf 756691603313459230) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414197357230645274) (lf 9150368779262130241576) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 16711884953) (lf 1157552657650221078) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893308837950) (lf 6125057705276382412822) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 34636696838159) (lf 1135017065582231619) (lf 34636696838159) (lf 34636696838159)) (node (lf 680003) (lf 9298086853637220974644) (lf 680003) (lf 680003)) (node (lf 778333) (lf 1107994370789785670) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 9002956948562189631514) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7379454317793767399556) (lf 3211625) (lf 137455329034356) (lf 7379454317793767399556)) (node (lf 8560118009301034123428) (lf 9150404799263056248856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439695047) (lf 9298276023513268551766) (lf 122609439695047) (lf 122609439695047)) (node (lf 16174932143) (lf 909817294077853708) (lf 16174932143) (lf 16174932143))) (node (node (lf 82209907429036952849055752) (lf 900799095143686160) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134152768102564) (lf 7379454321087469649950) (lf 134152768102564) (lf 134152768102564)) (node (lf 52232641470535) (lf 88520215658510) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440393833) (lf 9002902898769591320590) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 32437673631771) (lf 954855485616971816) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107373) (lf 9298059825442386935848) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 88521021685786) (lf 138003676356811) (lf 138003676356811)) (node (lf 3318163) (lf 13557219350) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1117009263874179139) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 9150512902146787754038) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 141302814310504) (lf 2105561) (lf 2105561)) (node (lf 3506473) (lf 137449960325156) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 11074084997) (lf 3522881) (lf 9076689888258703278118) (lf 11074084997)) (node (lf 125906229502117) (lf 6862900443329807499280) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 8043708259921224646714) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 82472499068936) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 3309941) (lf 1108000970611015762) (lf 95118293049477)) (node (lf 11611185293) (lf 9150296715071022415900) (lf 11611185293) (lf 11611185293)) (node (lf 14027448525) (lf 141296371138568) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 945866981818122252) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243039680132481045) (lf 810731500307120152) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1107989974287311014) (lf 7527109338470707314718) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068487) (lf 88521021014036) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732002907) (lf 945847186716147732) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 837756402579759250) (lf 981880382318559267) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325087) (lf 8043618180232095678508) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 1157533967026012198) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 9224470997635414523926) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3490125) (lf 9224471006431507546150) (lf 1122313)) (node (lf 1035927981531660455) (lf 1116971880881782800) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560262142083443769480) (lf 9150512912042392404040) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 115457848393736) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961448981879765196810) (lf 3219847) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3288719405) (lf 7896026204447548293148) (lf 3288719405) (lf 3288719405)) (node (lf 120410953392339) (lf 1157559253780561928) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205973) (lf 6051207674188580175886) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 118207768879239) (lf 783712101566103580) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639145) (lf 8043744273325080887326) (lf 12416639145) (lf 12416639145)) (node (lf 8120901705) (lf 141303753916436) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672121417788) (lf 1107994367903711252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230797) (lf 1080963973643681827) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548473) (lf 963865986225324078) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 17248878696) (lf 6376054863) (lf 6376054863)) (node (lf 3408153) (lf 10335649818) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001325701) (lf 3408225) (lf 14093746258) (lf 92919001325701)) (node (lf 128104447402149) (lf 6641584554839210524696) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027432077) (lf 9150666037728258162766) (lf 14027432077) (lf 14027432077)) (node (lf 68727060930667) (lf 7305550241306580729868) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927837191354310790) (lf 684626310546522128) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879653521) (lf 9298122869240100470812) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632852) (lf 17248124940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684412239320891446) (lf 108861181181966) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 84628054252200188107194376) (lf 900806791724818462) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845889723) (lf 7379517376979811090472) (lf 16845889723) (lf 16845889723)) (node (lf 12765696389844770185298) (lf 1125988427595989014) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1056889) (lf 738672809508896790) (lf 1056889) (lf 1056889))) (node (node (lf 86441664234464075638292494) (lf 1080976068271767587) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 15369674953) (lf 8043618185729653817398) (lf 15369674953) (lf 15369674953)) (node (lf 1056857) (lf 1157562556476244038) (lf 1056857) (lf 1056857)) (node (lf 3227941) (lf 909818395200110628) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1155085) (lf 3457387) (lf 111063962845254) (lf 1155085)) (node (lf 8560118009301034107016) (lf 9150548914451132366872) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122609439694991) (lf 1080983765792981082) (lf 122609439694991) (lf 122609439694991)) (node (lf 131956832059566) (lf 8560036924712169029644) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 97316510998665) (lf 963849490866135056) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772698647) (lf 8043555122140730982430) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 725164211931660302) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 1098989369283215374) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738724379) (lf 92367432777763) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058205) (lf 9150512894450206359592) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 1107974029354909722) (lf 138003407855771) (lf 138003407855771)) (node (lf 3449251) (lf 135249997512726) (lf 3449251) (lf 3449251))) (node (node (lf 270353) (lf 1117010363385823299) (lf 270353) (lf 270353)) (node (lf 1468220762355195970) (lf 8855401025763917086774) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 9445732885817342951584) (lf 1157562558757945448) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457325) (lf 945866983428735012) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1351813) (lf 3227975) (lf 1107996570148585510) (lf 1351813)) (node (lf 1026919682631049348) (lf 774698309201002512) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564270279) (lf 9298122885732774887482) (lf 14564270279) (lf 14564270279)) (node (lf 1892551) (lf 90169080578056) (lf 1892551) (lf 1892551))) (node (node (lf 918820095555379332) (lf 3252619) (lf 1126027463748436072) (lf 918820095555379332)) (node (lf 1360121175547961382) (lf 6862945485923151052828) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14027432137) (lf 1157509775756574728) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 9002956940865608237068) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47830836387863) (lf 918817891967852568) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220062870) (lf 8043618172535514284062) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8191327264458147414166) (lf 141298384551956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13946297033705294348346) (lf 13288128532) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 981886983952621714) (lf 837768491234181172) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 860289795624386718) (lf 1080958477025542188) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16980353243) (lf 1044926383820439590) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 9076536759274302636058) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926082057) (lf 3195219) (lf 127556637229126) (lf 40134926082057)) (node (lf 1384489) (lf 6346382606463792283672) (lf 1384489) (lf 1384489)) (node (lf 14631403723) (lf 8855419050058031251528) (lf 14631403723) (lf 14631403723)) (node (lf 136905372803273) (lf 135249057988616) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96216999387271) (lf 3416479) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288702993) (lf 7822257242551085383708) (lf 3288702993) (lf 3288702993)) (node (lf 120410819158163) (lf 725157614727577612) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513108) (lf 84671925010446) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 118208171532423) (lf 927827290380328988) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622745) (lf 9298140884738121613342) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 1157515274254319638) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606975676) (lf 13556875284) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 990895282853224588) (lf 954865381221621818) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515697) (lf 1135002772065714222) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 16510099574) (lf 6375989279) (lf 6375989279)) (node (lf 3522841) (lf 909835986715328538) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110511187435657) (lf 3514795) (lf 15570141288) (lf 110511187435657)) (node (lf 128104447402121) (lf 7822194189957278826520) (lf 128104447402121) (lf 128104447402121)) (node (lf 1504253957957607494) (lf 1135020364251758670) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 68727060930637) (lf 891789696731086860) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361898509) (lf 711647908310794256) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 9298140883638609985564) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206611) (lf 1157540562351046668) (lf 134705007206611) (lf 134705007206611)) (node (lf 135805189939383) (lf 9530343438) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119309428007049) (lf 981871586225709086) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107771) (lf 819747499614322728) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 1157516374034399258) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105585) (lf 91269531746326) (lf 2105585) (lf 2105585))) (node (node (lf 87421577519247) (lf 1135019264605519939) (lf 87421577519247) (lf 87421577519247)) (node (lf 14295867525) (lf 8855337975369133785142) (lf 14295867525) (lf 14295867525)) (node (lf 1827025) (lf 141302815080552) (lf 1827025) (lf 1827025)) (node (lf 3162407) (lf 9076545771971115532324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42333143965709) (lf 3260781) (lf 8560235114981610897478) (lf 42333143965709)) (node (lf 1523884) (lf 1134990677437808664) (lf 1523884) (lf 1523884)) (node (lf 13893165199) (lf 1135039055949430896) (lf 13893165199) (lf 13893165199)) (node (lf 62129722695729) (lf 108861046964236) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7674566190327676371080) (lf 1116971880478695440) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424633159703) (lf 6715425577628246376478) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 10805690382) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775456473) (lf 9224317870850037137422) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404368998033204142090) (lf 900814488306475052) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091037) (lf 8855419032465845207080) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675162) (lf 1157516374705487908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 9002902903167637831702) (lf 3383707) (lf 3383707))) (node (node (lf 1319057) (lf 131949851967523) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 9150566945342316298294) (lf 113812943986823) (lf 113812943986823)) (node (lf 194620672196642) (lf 141304022384748) (lf 194620672196642) (lf 194620672196642)) (node (lf 3506479) (lf 1107996570014367780) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 548875) (lf 3359035) (lf 127554489745446) (lf 548875)) (node (lf 1315075283132653602) (lf 7895891089861657165840) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1035945575865450695) (lf 9298276005921082507318) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16443580645) (lf 909805199181332488) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270329483274) (lf 3441009) (lf 1044943972449714246) (lf 9887797121270329483274)) (node (lf 11068316686594672459788) (lf 6715326497336932417564) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7583965263) (lf 141303619682337) (lf 7583965263) (lf 7583965263)) (node (lf 16175145137) (lf 134149814779916) (lf 16175145137) (lf 16175145137))) (node (node (lf 14161207443) (lf 702645109250031640) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 6863008537417445982238) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 1044923633766301710) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812229816) (lf 11006148628) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102814874558611) (lf 1116987273641484332) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309023) (lf 9298275998224501112872) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 1157559255659610148) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 1098989369820086294) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134610055) (lf 3424585) (lf 9003056034351061729318) (lf 10134610055)) (node (lf 1324087980348203042) (lf 819734305474789392) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 128106595147913) (lf 981886981804605498) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 7748380183268449107976) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 3408249) (lf 1098993765584830546) (lf 25840603766799)) (node (lf 12819226791) (lf 8043555121041219354652) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 1157533965012746248) (lf 16174948497) (lf 16174948497)) (node (lf 1675407239156768820) (lf 747675606019375118) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1252047979033116695) (lf 1116976278525206552) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639543) (lf 8043681222930297585694) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 17248632852) (lf 1777753) (lf 1777753)) (node (lf 1135045111048782010) (lf 16375513108) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 33537051025421) (lf 1135006070465912884) (lf 33537051025421) (lf 33537051025421)) (node (lf 466993) (lf 8043618181331607306286) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 1654817) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 9002758790178584969242) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110510650499207) (lf 3424597) (lf 14094516306) (lf 110510650499207)) (node (lf 57727112241161) (lf 702645113209454616) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495245659191222284) (lf 963882478899740748) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9150666052579048063144) (lf 1044946173352017928) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113810124955783) (lf 3359103) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879702701) (lf 837755301054070812) (lf 11879702701) (lf 11879702701)) (node (lf 1089988771796639890) (lf 1157507577001721868) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298276040562678857908) (lf 7305649321597894688782) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7896026205551489900678) (lf 1116978477548462108) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9150418326558640242840) (lf 7379481348182792060968) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368537) (lf 141300801388566) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577470014) (lf 84672461881366) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 34636696870927) (lf 981894675969933379) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105505) (lf 918833288486420532) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 108862456561734) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 1044946174559977498) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7379454313395251101828) (lf 3309923) (lf 16509747308) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 7600878297068635340824) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448519) (lf 981902374967394390) (lf 14027448519) (lf 14027448519)) (node (lf 13429788193594314407980) (lf 9224065668171392303116) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 82209907356971112272592904) (lf 783705504496336912) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 103366442524836) (lf 6420223629252828135454) (lf 103366442524836) (lf 103366442524836)) (node (lf 1761367) (lf 1157559254048997388) (lf 1761367) (lf 1761367)) (node (lf 1117028512710705334) (lf 7748524301755060109326) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 972878685320454280) (lf 819747495654899752) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 7600959370658021179432) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 141300801421338) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 9076545764274534137878) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104918) (lf 1135020364117164099) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125358017413252) (lf 918834387998048310) (lf 125358017413252) (lf 125358017413252)) (node (lf 2105565) (lf 1108000967859552338) (lf 2105565) (lf 2105565)) (node (lf 3326247) (lf 11006738468) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 137450094542886) (lf 1204359)) (node (lf 95119098552453) (lf 8043483056850111528976) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575865442438) (lf 8855337977568157040698) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16443547813) (lf 891787497707831304) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293082253) (lf 3539313) (lf 1044950575827714130) (lf 95118293082253)) (node (lf 11879686309) (lf 7895918118056491204636) (lf 11879686309) (lf 11879686309)) (node (lf 7583965257) (lf 725157614459142152) (lf 7583965257) (lf 7583965257)) (node (lf 16846332147) (lf 7748524300655548481548) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 774702703288090648) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322647) (lf 9150404802561591132190) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164807) (lf 1125988427059118094) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979499) (lf 1125990074983677972) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 120407194820755) (lf 918829986596020270) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341855) (lf 9297969755648862617644) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 11141390374) (lf 8389369941) (lf 8389369941)) (node (lf 3326221) (lf 9003056025554968707094) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3391821) (lf 1107976775717978150) (lf 13355901063)) (node (lf 127005875314855) (lf 9150548910053085855760) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270217) (lf 1135009369135480890) (lf 14564270217) (lf 14564270217)) (node (lf 66527500509225) (lf 9224119709167897591816) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43432789794827) (lf 3506553) (lf 43432789794827) (lf 43432789794827)) (node (lf 1564847) (lf 6862999529118679597084) (lf 1564847) (lf 1564847)) (node (lf 1522263958689046594) (lf 1044923633363648520) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 134706483601589) (lf 78072573493262) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 87421443301511) (lf 711654505380560924) (lf 87421443301511) (lf 87421443301511)) (node (lf 8120639529) (lf 8043708244528061857822) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 17247862804) (lf 5973385289) (lf 5973385289)) (node (lf 68727329366109) (lf 945864778902454292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280084) (lf 900819985864613942) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 9150485876150976970798) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 14094180434) (lf 6376087631) (lf 6376087631)) (node (lf 3293463) (lf 13557252122) (lf 3293463) (lf 3293463)))) (node (node (node (lf 84122371432581) (lf 3539291) (lf 16510435446) (lf 84122371432581)) (node (lf 89464347826477860678565896) (lf 6862900447727854010392) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14832738507) (lf 1135019264740130892) (lf 14832738507) (lf 14832738507)) (node (lf 9150666052578913616040) (lf 1126010966644834312) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927828394321764486) (lf 3473791) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879686313) (lf 8043708243428550230044) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158293) (lf 747686058225090572) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440148023) (lf 747675610717143054) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 31337759301653) (lf 783713199668355102) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107355) (lf 9297942731852075089960) (lf 12685107355) (lf 12685107355)) (node (lf 1794139) (lf 141297311383574) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 90170020102166) (lf 2105473) (lf 2105473))) (node (node (lf 52228882882575) (lf 109959619084323) (lf 52228882882575) (lf 52228882882575)) (node (lf 14295867593) (lf 1080962875072053300) (lf 14295867593) (lf 14295867593)) (node (lf 778329) (lf 1157560357452955718) (lf 778329) (lf 778329)) (node (lf 3490079) (lf 1044919783193903130) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006739467) (lf 3260777) (lf 137455463252086) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 819738703521300504) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893198023) (lf 1117010363788755030) (lf 13893198023) (lf 13893198023)) (node (lf 15503843503) (lf 91268860657676) (lf 15503843503) (lf 15503843503))) (node (node (lf 79724190736521) (lf 918813493921603600) (lf 79724190736521) (lf 79724190736521)) (node (lf 134153036538020) (lf 7895963155152276619294) (lf 134153036538020) (lf 134153036538020)) (node (lf 65427317907539) (lf 141296773791758) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528306077753) (lf 9224263827654508593166) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 50029859676187) (lf 1080956277062393896) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107357) (lf 900812292907139112) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 141297579819034) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 115458787917846) (lf 3326211) (lf 3326211))) (node (node (lf 270367) (lf 1135023662652096579) (lf 270367) (lf 270367)) (node (lf 12027664488512367419458) (lf 927841587252805686) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1777825) (lf 1099005863232700520) (lf 1777825) (lf 1777825)) (node (lf 3522857) (lf 909835987386417188) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1122437) (lf 3547567) (lf 945866983562952742) (lf 1122437)) (node (lf 1026919682631073957) (lf 7895918111459421437968) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99135754527527676485877768) (lf 7896161328929044070458) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 6125012661583527231496) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093893) (lf 3342709) (lf 1126015369120530514) (lf 112710479093893)) (node (lf 12684992653) (lf 9297870667660967264284) (lf 12684992653) (lf 12684992653)) (node (lf 14027448521) (lf 725162012505718792) (lf 14027448521) (lf 14027448521)) (node (lf 16846315731) (lf 1044946173620453388) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243039680132513813) (lf 819738699561877528) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1107989974287310998) (lf 7600896314765679738910) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122609976533143) (lf 141297579147284) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727731871803) (lf 1044926379994693652) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981871590655615122) (lf 1080959575597277230) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819292335) (lf 918828890439909420) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 111061815795750) (lf 8389369885) (lf 8389369885)) (node (lf 3326223) (lf 6125057707475405668378) (lf 3326223) (lf 3326223)))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 9224480013630762303526) (lf 22541666230281)) (node (lf 1035923583082487942) (lf 1134986279391297552) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410416455883) (lf 8855401035659521736776) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608430249) (lf 127552476479496) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593097067841052682) (lf 3277179) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3288719377) (lf 9150404801462079504412) (lf 3288719377) (lf 3288719377)) (node (lf 133605092925651) (lf 1157560353292206088) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641074869) (lf 82472901722126) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782161559) (lf 810733699330375708) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 9150548917749667250206) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 137449758998548) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792886373586534460) (lf 1126008766681628692) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990879889489084556) (lf 1080963973643788342) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1548465) (lf 9150666020136072118318) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 2105452) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 134150754304026) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110511187370117) (lf 3440993) (lf 134154512400466) (lf 110511187370117)) (node (lf 97318121824393) (lf 6715371531134182948888) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738445) (lf 1080977168723214414) (lf 14832738445) (lf 14832738445)) (node (lf 62129722712141) (lf 909805199449767948) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1187857) (lf 684626312694005776) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 963856090620674076) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262711230484) (lf 891801246301208588) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1684415537855774774) (lf 13557153806) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 101715094462601) (lf 927828389891956766) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845856923) (lf 7896026211044618059816) (lf 16845856923) (lf 16845856923)) (node (lf 12765570287955625000986) (lf 1157562553255018518) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1056881) (lf 9002749780780306956310) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550798358) (lf 1080976068271767619) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14295834757) (lf 9150422830154240180278) (lf 14295834757) (lf 14295834757)) (node (lf 106390194915959185433296928) (lf 115462277578785) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260709) (lf 7748380198661611896868) (lf 3260709) (lf 3260709)))) (node (node (node (lf 15944059559947) (lf 3178861) (lf 1098989373041311814) (lf 15944059559947)) (node (lf 12550791341) (lf 963853891597418520) (lf 12550791341) (lf 12550791341)) (node (lf 13893197967) (lf 1135026961321525338) (lf 13893197967) (lf 13893197967)) (node (lf 16107815086) (lf 747674511205515276) (lf 16107815086) (lf 16107815086))) (node (node (lf 114908697043081) (lf 963849490866397200) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424767508503) (lf 6862972508620426952734) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 747686058359308302) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445145505848) (lf 1107996568537972750) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50029859659787) (lf 783720897659125804) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091061) (lf 8855401018067335692328) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 1125988427864424474) (lf 138003407790235) (lf 138003407790235)) (node (lf 3482023) (lf 137449020801046) (lf 3482023) (lf 3482023))) (node (node (lf 1319071) (lf 117656200593443) (lf 1319071) (lf 1319071)) (node (lf 1468220762757849154) (lf 9150548930943806783542) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 876611) (lf 141303619682412) (lf 876611) (lf 876611)) (node (lf 3506477) (lf 1044946175231066148) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 9597689991) (lf 3260743) (lf 1126010968658100262) (lf 9597689991)) (node (lf 1368103) (lf 9297969740255699828752) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 963872583295090746) (lf 15638012103) (lf 15638012103)) (node (lf 1892519) (lf 909817293809418248) (lf 1892519) (lf 1892519))) (node (node (lf 918828891648401540) (lf 3277175) (lf 135253487173740) (lf 918828891648401540)) (node (lf 1360121175547961358) (lf 7379454319987958022172) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 16174948557) (lf 738678858701897736) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 1044912086612508684) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47832447000599) (lf 918817891968114712) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 8855274911780210950174) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 1318932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067032763) (lf 1654804) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1286173) (lf 918833285130903604) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 1116987274044571692) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 1157559255793827878) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 9224110711864247484442) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188989886728896521) (lf 3277139) (lf 13288439878) (lf 1188989886728896521)) (node (lf 31338833174565) (lf 6715317487938654404632) (lf 31338833174565) (lf 31338833174565)) (node (lf 14631420107) (lf 9298239987019668127816) (lf 14631420107) (lf 14631420107)) (node (lf 136905372803241) (lf 137448081276936) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113809185431687) (lf 3441021) (lf 113809185431687) (lf 113809185431687)) (node (lf 7583703085) (lf 8043618171436002656284) (lf 7583703085) (lf 7583703085)) (node (lf 133604958691475) (lf 1157503178955145228) (lf 133604958691475) (lf 133604958691475)) (node (lf 9298276040563618513076) (lf 7305604285601620901902) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6715326495144419672198) (lf 954848888547205148) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711622837) (lf 981871588641816606) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 1157516373765963798) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606779068) (lf 134153975529492) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1302559) (lf 981886979388497978) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 7896026217641687826484) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 17248993398) (lf 8523603999) (lf 8523603999)) (node (lf 3195163) (lf 7748524308352129875994) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110512261177481) (lf 3539297) (lf 134155988795496) (lf 110512261177481)) (node (lf 97318121808009) (lf 774702707247513624) (lf 97318121808009) (lf 97318121808009)) (node (lf 12322848423588720590862) (lf 963886876946251860) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727060930605) (lf 111060069810188) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175854089) (lf 711647910458277904) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363716799950966136868) (lf 981870489130188828) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443416787) (lf 1044923633632083980) (lf 16443416787) (lf 16443416787)) (node (lf 1117028513516142806) (lf 134149948997646) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 828750302635278472) (lf 1116979577060089886) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094074925) (lf 7379535391378320605224) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439131) (lf 10805788698) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 7305658333195195957270) (lf 3162371) (lf 3162371))) (node (node (lf 105014031999119) (lf 112158642372643) (lf 105014031999119) (lf 105014031999119)) (node (lf 15369609349) (lf 9150485880549023481910) (lf 15369609349) (lf 15369609349)) (node (lf 2105567) (lf 17248632940) (lf 2105567) (lf 2105567)) (node (lf 3211559) (lf 108862657576996) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217707533) (lf 3309933) (lf 945864780647383110) (lf 42334217707533)) (node (lf 1523886) (lf 6198817663272125448220) (lf 1523886) (lf 1523886)) (node (lf 14966972559) (lf 1135043453995942008) (lf 14966972559) (lf 14966972559)) (node (lf 13577380161132188794928) (lf 13557137420) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7674638256168252850316) (lf 1134986279256612880) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437260579666835849238) (lf 6862999530218191224862) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 135804250415315) (lf 17248141326) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456441) (lf 10066509844) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10404369013426366930954) (lf 918828887084392492) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341815) (lf 9150566937645734903848) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 11007172644) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 9076689879462610255894) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 131949851967555) (lf 303139) (lf 303139)) (node (lf 127008023060679) (lf 9298140897932261146678) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 1157562559697469558) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 1126010968523882532) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 141841429446666) (lf 3350935) (lf 11140956198) (lf 141841429446666)) (node (lf 1315079681179164706) (lf 5829873768000938803216) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 963883583378350214) (lf 1116992771602710582) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1908965) (lf 738665108095533064) (lf 1908965) (lf 1908965))) (node (node (lf 9887797121271134789642) (lf 3457393) (lf 9003056051943247773766) (lf 9887797121271134789642)) (node (lf 11068532865974057410572) (lf 6862900449926877265948) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436465169) (lf 141303753916449) (lf 5436465169) (lf 5436465169)) (node (lf 16174948529) (lf 135249326424076) (lf 16174948529) (lf 16174948529))) (node (node (lf 14161240211) (lf 711652306357305368) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 7600878300367170224158) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976631495) (lf 1157552657113350158) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302006923448) (lf 111061680554004) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407060603027) (lf 1135001672419401772) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341879) (lf 1116985075021316136) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 1107975679092113444) (lf 6241869901) (lf 6241869901)) (node (lf 3195149) (lf 1107996569074843670) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 9076843010646034153510) (lf 11208351879)) (node (lf 100617059377319) (lf 8043618164838932889616) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638077641) (lf 9150666026733141884986) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 747672312182259720) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789811215) (lf 3424633) (lf 9224471030620763357266) (lf 43432789811215)) (node (lf 11745419407) (lf 774704906270769180) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 111059801481224) (lf 1728595) (lf 1728595)) (node (lf 1675405039931916340) (lf 9529622542) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 87421443301523) (lf 1134990677302861848) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 9150485867354883948574) (lf 3825639449) (lf 3825639449)) (node (lf 5973401685) (lf 141301337702420) (lf 5973401685) (lf 5973401685)) (node (lf 138004951417018) (lf 16509747220) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 51129237069837) (lf 98964502642723) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 9297996778346138517550) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 1654945) (lf 14832738461) (lf 14832738461)) (node (lf 3293461) (lf 9076545766473557393434) (lf 3293461) (lf 3293461)))) (node (node (node (lf 92919001325703) (lf 3539285) (lf 15570911336) (lf 92919001325703)) (node (lf 57727112224777) (lf 6198817661073102192664) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285802504204) (lf 981896877409255500) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 8855486620552901755048) (lf 111059802095624) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198697607) (lf 3383707) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879702697) (lf 8043681221830785957916) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970819895442) (lf 725164211797442572) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2023543) (lf 7748371179367729233934) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 1134992876326379548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1531963) (lf 8043564134837543878696) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 945844442500841494) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186634616894) (lf 9002704744784033169430) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882915343) (lf 1080973869248479299) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 7822347327737772490804) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 141300532609094) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 1098989370088521754) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7379454317793297612932) (lf 3342691) (lf 16778215532) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 7896026202248525037592) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858267791) (lf 9150666042126304673878) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749316948012) (lf 6125057699778824273932) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 82209907429036952849072140) (lf 810727102260609040) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1098981675520925860) (lf 6715371534432717832222) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106587207) (lf 1107974028415385612) (lf 48934106587207) (lf 48934106587207)) (node (lf 1112522164304265398) (lf 8560181040999756775438) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269787) (lf 900812289283219496) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 7896107275837910876200) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 945844442769276954) (lf 138003676356819) (lf 138003676356819)) (node (lf 3285391) (lf 9224119716864478986262) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843104910) (lf 981901273039798339) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125358554284164) (lf 7896134305132256542774) (lf 125358554284164) (lf 125358554284164)) (node (lf 1810593) (lf 1157560358258262098) (lf 1810593) (lf 1810593)) (node (lf 3424553) (lf 134151425392676) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 9798992004) (lf 3473729) (lf 7748524314949199642662) (lf 9798992004)) (node (lf 125905692598437) (lf 702640715162943504) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 8043699252721969889338) (lf 1646665) (lf 1646665)) (node (lf 1876133) (lf 111059801374728) (lf 1876133) (lf 1876133))) (node (node (lf 112710479126669) (lf 3178869) (lf 115462277791826) (lf 112710479126669)) (node (lf 11879686285) (lf 8043492070646436053020) (lf 11879686285) (lf 11879686285)) (node (lf 5436416017) (lf 1157503178686709768) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 8560181039900245147660) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 783709901133471768) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 819742002056183838) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 88520752545812) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979483) (lf 11140382740) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073901723) (lf 954858784151855150) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 7896026213243641315372) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 11141128230) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 9224416954439885979670) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3440973) (lf 1125991174495895590) (lf 13356032135)) (node (lf 127004935774343) (lf 963849493550907408) (lf 127004935774343) (lf 127004935774343)) (node (lf 15638012041) (lf 918844283602698312) (lf 15638012041) (lf 15638012041)) (node (lf 1621357445551554600) (lf 108860778528776) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863536651) (lf 3539321) (lf 43433863536651) (lf 43433863536651)) (node (lf 1433743) (lf 8043591149838238384156) (lf 1433743) (lf 1433743)) (node (lf 1522266157712302146) (lf 1157552656710696968) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104933028053) (lf 1107963581577723918) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 100615985504407) (lf 711654507528044572) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639513) (lf 7896161313535881281566) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 141303619682324) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366077) (lf 1044943972181000212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280076) (lf 918834384642424867) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 8855401021365870575662) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 17248698450) (lf 8523604059) (lf 8523604059)) (node (lf 3326231) (lf 115459056353306) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92918464454789) (lf 3318163) (lf 16778870906) (lf 92918464454789)) (node (lf 101716168335525) (lf 7895918115857467949080) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980237) (lf 9150539936938691559502) (lf 13758980237) (lf 13758980237)) (node (lf 8255283307) (lf 6124958620587021942796) (lf 8255283307) (lf 8255283307))) (node (node (lf 927837190414786694) (lf 3506559) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879686289) (lf 7896161312436369653788) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230546) (lf 1157516373094875148) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826975031351) (lf 9076545759876487626766) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84628054252200188107210772) (lf 783713201077731358) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845873339) (lf 783718702595293224) (lf 16845873339) (lf 16845873339)) (node (lf 67626206978131) (lf 1107974029086474262) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056895) (lf 909817294748942358) (lf 1056895) (lf 1056895))) (node (node (lf 52231030431767) (lf 109959619084355) (lf 52231030431767) (lf 52231030431767)) (node (lf 15369609417) (lf 1135006070600597556) (lf 15369609417) (lf 15369609417)) (node (lf 778321) (lf 1126008766681628705) (lf 778321) (lf 778321)) (node (lf 3178789) (lf 9224416956638909235226) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1812045835) (lf 3309929) (lf 945866985710436422) (lf 1812045835)) (node (lf 8560118005452542083208) (lf 8043618169236979400728) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 113813078204559) (lf 1135024762298269782) (lf 113813078204559) (lf 113813078204559)) (node (lf 16108011726) (lf 7305658327697637818380) (lf 16108011726) (lf 16108011726))) (node (node (lf 97316511015049) (lf 927820693310300176) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098981675520925860) (lf 8043537107742221467678) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 52232641470487) (lf 725162012908371982) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955258445950943320) (lf 945866981952339982) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 32437539397643) (lf 1116985074618228776) (lf 32437539397643) (lf 32437539397643)) (node (lf 16980091067) (lf 918826691416653864) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 1098966830100152346) (lf 138003407855819) (lf 138003407855819)) (node (lf 3350935) (lf 10067214358) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 116556688949315) (lf 270365) (lf 270365)) (node (lf 12027664488512367419458) (lf 954863185017077814) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2105553) (lf 1157559260223012968) (lf 2105553) (lf 2105553)) (node (lf 3375405) (lf 7748524313849688014884) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 11074117765) (lf 3162439) (lf 1044946175365283878) (lf 11074117765)) (node (lf 1026915284316102788) (lf 8043492064049366286352) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12101532535098593320968) (lf 8043735281518988918842) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 15638257831) (lf 84671522357256) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552966797) (lf 3211639) (lf 127556905697384) (lf 112711552966797)) (node (lf 846773498580074636) (lf 711654511487467548) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948559) (lf 1157507576733286408) (lf 16174948559) (lf 16174948559)) (node (lf 1126035163149394130) (lf 1098989369148997644) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1237015) (lf 837753098071392280) (lf 1237015) (lf 1237015)) (node (lf 1107986675685179542) (lf 7822257243650597011486) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804116066455) (lf 90170758299668) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827243630683) (lf 91266713174036) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 981886983952629915) (lf 1135002771931029550) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 9150548925446248644652) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 141300801519654) (lf 14832853205) (lf 14832853205)) (node (lf 3375377) (lf 90170288537626) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133852274697) (lf 3457359) (lf 13557612614) (lf 40133852274697)) (node (lf 1035927981128999046) (lf 5829873772398985314328) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 119860593524939) (lf 9150548940839411433544) (lf 119860593524939) (lf 119860593524939)) (node (lf 136904835899593) (lf 9127690248) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961593105863934074890) (lf 3375485) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 7583703087) (lf 819740902544556060) (lf 7583703087) (lf 7583703087)) (node (lf 118211795902611) (lf 1125988426656464904) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664461493) (lf 909809597630562318) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488019) (lf 837755297094647836) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622839) (lf 8855419026968287068190) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 725164212468531222) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245789) (lf 115462277578772) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990895282853224602) (lf 1135007169977540662) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548449) (lf 1080959576537169966) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 16375881844) (lf 6376054815) (lf 6376054815)) (node (lf 3473689) (lf 135250265948186) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261111941) (lf 3473761) (lf 135254024044626) (lf 110512261111941)) (node (lf 101716168335497) (lf 7895963151853741735960) (lf 101716168335497) (lf 101716168335497)) (node (lf 990906280989769868) (lf 9298276019115222040654) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68726792478797) (lf 9224011624975863758860) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9346855575561) (lf 702640709056036880) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686353) (lf 8855419025868775440412) (lf 16174686353) (lf 16174686353)) (node (lf 14564368595) (lf 1157533965281181708) (lf 14564368595) (lf 14564368595)) (node (lf 136905775308983) (lf 115458251046926) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119307280507017) (lf 954849988058832926) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004373065261210) (lf 8855256902879259574312) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12765696389844770185242) (lf 738678859909857306) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 2105597) (lf 9076536757075279380502) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614550798350) (lf 1117004865827602467) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15369576581) (lf 9297996782744185028662) (lf 15369576581) (lf 15369576581)) (node (lf 1827037) (lf 115462278226002) (lf 1827037) (lf 1827037)) (node (lf 3309861) (lf 8560036937906308562980) (lf 3309861) (lf 3309861)))) (node (node (node (lf 24740957888523) (lf 3195245) (lf 1107996572296069190) (lf 24740957888523)) (node (lf 12483674284) (lf 1080947481909264408) (lf 12483674284) (lf 12483674284)) (node (lf 14966972615) (lf 9298276037806919712880) (lf 14966972615) (lf 14966972615)) (node (lf 15436726446) (lf 9076545758776975998988) (lf 15436726446) (lf 15436726446))) (node (node (lf 114910844559497) (lf 981863889644314640) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638307581975) (lf 7895990176750040891422) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907479) (lf 1157516373229092878) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955257345633878072) (lf 945833994321805326) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50031738740763) (lf 810742495423397932) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 9150548923247225389096) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 1157562553523453978) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 909835986446893078) (lf 3514795) (lf 3514795))) (node (node (lf 1319069) (lf 1117024657037197379) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 9298122883533751631926) (lf 118211393167559) (lf 118211393167559)) (node (lf 876579) (lf 141303753916524) (lf 876579) (lf 876579)) (node (lf 3440943) (lf 111061681143844) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 10134560903) (lf 3293511) (lf 945847188461338662) (lf 10134560903)) (node (lf 30239724216359) (lf 7379517363785671557136) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 8855419042361449857082) (lf 13490512009) (lf 13490512009)) (node (lf 16577781959) (lf 91268592222216) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828892453707908) (lf 3309943) (lf 1108019662308687988) (lf 918828892453707908)) (node (lf 11879702695) (lf 8043537106642709839900) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 747686057956655112) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 9224416948942327840780) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832447049751) (lf 927825091356811288) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 9150422816960100646942) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 2105364) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 138555311407322) (lf 14093533204) (lf 138555311407322) (lf 138555311407322))) (node (node (lf 15944730714125) (lf 954862082686738484) (lf 15944730714125) (lf 15944730714125)) (node (lf 516153) (lf 1135001672554086444) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 1157560355305472038) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 91269800181786) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188989886728962057) (lf 3293523) (lf 134153707094086) (lf 1188989886728962057)) (node (lf 22542605918217) (lf 6862891440528599253016) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 1080973870188331080) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 909835985507368968) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938927759) (lf 3473789) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288670225) (lf 8855274910680699322396) (lf 3288670225) (lf 3288670225)) (node (lf 133605361377491) (lf 88520081440780) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618382004) (lf 9224065669270903930894) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7895918115861830975622) (lf 963856087936163868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 1080950780444147742) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 10805755926) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609204125884) (lf 135253487173652) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 17044242358287) (lf 1116994970222878778) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105529) (lf 9297978767246163886132) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 17249026170) (lf 14967070935) (lf 14967070935)) (node (lf 3244315) (lf 8560181047596826542106) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110512261243017) (lf 3162467) (lf 135255500439656) (lf 110512261243017)) (node (lf 128104984289445) (lf 6715425574329711493144) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912858300615) (lf 1080980467258097748) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722466349) (lf 82472767504396) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175837705) (lf 756683906732064784) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025198314593222676) (lf 1080949680932519964) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443449557) (lf 1157552656979132428) (lf 16443449557) (lf 16443449557)) (node (lf 1117028513516142774) (lf 135249460641806) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 972865490711134344) (lf 1134993975838007326) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074909) (lf 8043618178033072422952) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 17248239642) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195139) (lf 7748380190965030502422) (lf 3195139) (lf 3195139))) (node (node (lf 122606218043535) (lf 112158642372675) (lf 122606218043535) (lf 122606218043535)) (node (lf 15369674885) (lf 900819989488533558) (lf 15369674885) (lf 15369674885)) (node (lf 1826977) (lf 141303754604662) (lf 1826977) (lf 1826977)) (node (lf 3227943) (lf 13557334052) (lf 3227943) (lf 3227943)))) (node (node (node (lf 42334217805837) (lf 3342701) (lf 9002956972751445442630) (lf 42334217805837)) (node (lf 1417261) (lf 6346391615862070296604) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 141296371245064) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161131920359472) (lf 115458116829196) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7674638256168252850312) (lf 79173293203472) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437512781245968597014) (lf 7896017198347805163550) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 119311441748119) (lf 891801246435426318) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 10334978068) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10404369013426501148682) (lf 927836086473351212) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341791) (lf 9150666016837537234984) (lf 4228341791) (lf 4228341791)) (node (lf 9224362949183415074970) (lf 1044925284308811812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 945866982489210902) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 1135043453861691459) (lf 319523) (lf 319523)) (node (lf 118210990497927) (lf 981884782781349942) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 6124949611188743929864) (lf 1990885) (lf 1990885)) (node (lf 3424565) (lf 108862791794726) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1106053) (lf 3375425) (lf 134151559610406) (lf 1106053)) (node (lf 1315079681447600162) (lf 6715317483540607893520) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1035941177416278150) (lf 1135007170112225334) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638241445) (lf 747672307484491784) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720901) (lf 3482023) (lf 9224416980828165046342) (lf 86321394720901)) (node (lf 11068532865973856010252) (lf 7379409283991684235292) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7583965261) (lf 725156514947497992) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011328954544) (lf 137448349712396) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 115459056910483) (lf 711652308504789016) (lf 115459056910483) (lf 115459056910483)) (node (lf 105015642742935) (lf 7896026205547059920926) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068499) (lf 141296774512654) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854496202495295672) (lf 1044925280483049492) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073885339) (lf 810743594935025710) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 1134999473530830888) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 1157560355171254308) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 1126010967584358422) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3490121) (lf 9224416963235979001894) (lf 13355835527)) (node (lf 96218610196615) (lf 9150485859658302554128) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027399305) (lf 1080966173606936634) (lf 14027399305) (lf 14027399305)) (node (lf 66528037642281) (lf 9002758780282980319240) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863553039) (lf 3449251) (lf 43433863553039) (lf 43433863553039)) (node (lf 1433767) (lf 6862972507520915324956) (lf 1433767) (lf 1433767)) (node (lf 50033618231379) (lf 111059802267656) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 891790796242714638) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100615582834835) (lf 1134990677303123992) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639541) (lf 8043699237328807100446) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 141302814277652) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 16778215444) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 98964502765620) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564861) (lf 837765196658720814) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 1654913) (lf 16980353181) (lf 16980353181)) (node (lf 3211543) (lf 9224119719063502241818) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110511187370119) (lf 3440987) (lf 1654892) (lf 110511187370119)) (node (lf 57727649128457) (lf 6641539518842936737816) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027432139) (lf 1080976069211586636) (lf 14027432139) (lf 14027432139)) (node (lf 9150634525732254580904) (lf 1098989368880562184) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198828687) (lf 3408255) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702673) (lf 8043699236229295472668) (lf 11879702673) (lf 11879702673)) (node (lf 1089990970954113170) (lf 738678858970333196) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 69827109511255) (lf 9002749776382260445198) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1253401) (lf 85770363232284) (lf 1253401) (lf 1253401)) (node (lf 1414197357364871227) (lf 8855220874082240544808) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564270233) (lf 1157540563022135318) (lf 14564270233) (lf 14564270233)) (node (lf 14093889002893577273406) (lf 9076491721079005593622) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 52231030431771) (lf 1117002666804314179) (lf 52231030431771) (lf 52231030431771)) (node (lf 581699) (lf 9150512901047276126260) (lf 581699) (lf 581699)) (node (lf 14966972575) (lf 1157559257941311558) (lf 14966972575) (lf 14966972575)) (node (lf 3359007) (lf 1107996569343279130) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7379454317793767399558) (lf 3178857) (lf 135256305746036) (lf 7379454317793767399558)) (node (lf 6789194545579406164104) (lf 8043600154838469885976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448463) (lf 1080981566769725526) (lf 14027448463) (lf 14027448463)) (node (lf 13429788191944845393964) (lf 90169349013516) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 82209907429036952849072136) (lf 819734300642795536) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134153036562613) (lf 6862945487022662680606) (lf 134153036562613) (lf 134153036562613)) (node (lf 48934106587159) (lf 1125988426924900364) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 891790798793261070) (lf 2039929) (lf 2039929))) (node (node (lf 17044376608779) (lf 918826688061136936) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685107381) (lf 8043681228427855724584) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 1157552657918656538) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 108861718052886) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627843072142) (lf 1080980466318344259) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125358554316932) (lf 8855364996966898057270) (lf 125358554316932) (lf 125358554316932)) (node (lf 1777873) (lf 1157562557281550418) (lf 1777873) (lf 1777873)) (node (lf 3457321) (lf 135250937036836) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 9463472261) (lf 3506497) (lf 891803992932794406) (lf 9463472261)) (node (lf 99517145063557) (lf 6715326490739862650896) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 918836587021303866) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908967) (lf 1044909887320129544) (lf 1908967) (lf 1908967))) (node (node (lf 112711552868493) (lf 3277173) (lf 1098993771356258386) (lf 112711552868493)) (node (lf 12684992677) (lf 8855148809891132719132) (lf 12684992677) (lf 12684992677)) (node (lf 7583965201) (lf 88519813005320) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 9224263826554996965388) (lf 16846348531) (lf 16846348531))) (node (node (lf 46732801187861) (lf 783709902542848024) (lf 46732801187861) (lf 46732801187861)) (node (lf 855785096552431766) (lf 7379535385880762466334) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804116164759) (lf 141297310679060) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979451) (lf 891803990382395412) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 120409073868947) (lf 963865983540641827) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 819749698637578284) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 17248337958) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 1098960780235997206) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 9076897053841562697766) (lf 7305658333200028598407)) (node (lf 819750800968704134) (lf 1080943083862753296) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107132035209) (lf 8855365006862502707272) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361843598065704) (lf 13557104648) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 43433863667727) (lf 3187075) (lf 43433863667727) (lf 43433863667727)) (node (lf 11745419407) (lf 810733703289798684) (lf 11745419407) (lf 11745419407)) (node (lf 1522266157846519874) (lf 141296371859464) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 139104933028021) (lf 1125977980355641358) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118208171548823) (lf 774704902311346204) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 8043735266125826129950) (lf 12416639157) (lf 12416639157)) (node (lf 5973385241) (lf 135250735710228) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 1098987168514752532) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736230924) (lf 981884780365135907) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 9150548926545760272430) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 15570575464) (lf 6376087583) (lf 6376087583)) (node (lf 3375385) (lf 127553684439066) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110510650499205) (lf 3375457) (lf 127557442535506) (lf 110510650499205)) (node (lf 92919941079177) (lf 8043492068447412797464) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793849485) (lf 9298113889528636407886) (lf 121509793849485) (lf 121509793849485)) (node (lf 199019792793707) (lf 78074720927756) (lf 199019792793707) (lf 199019792793707))) (node (node (lf 927837191354318991) (lf 3539327) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16174686381) (lf 8043735265026314502172) (lf 16174686381) (lf 16174686381)) (node (lf 12544200349672429731860) (lf 10805673996) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1684415537923154006) (lf 9224119712466432475150) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 84628054252200188107210760) (lf 810734798842003486) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325083) (lf 7822230227550390878248) (lf 12819325083) (lf 12819325083)) (node (lf 67626072694811) (lf 1157560354231730198) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056893) (lf 8560027923010472411158) (lf 1056893) (lf 1056893))) (node (node (lf 86440483642843358226989070) (lf 963882476215304227) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 13758963845) (lf 7896044233139708969014) (lf 13758963845) (lf 13758963845)) (node (lf 761945) (lf 1126008769299300422) (lf 761945) (lf 761945)) (node (lf 3195173) (lf 91270471270436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1812062219) (lf 3342697) (lf 1044946177512767558) (lf 1812062219)) (node (lf 8560118009301034123400) (lf 918817895323631640) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14966972619) (lf 9150666044325327929434) (lf 14966972619) (lf 14966972619)) (node (lf 16108011694) (lf 909818393589497868) (lf 16108011694) (lf 16108011694))) (node (node (lf 114908697059465) (lf 954842291477438480) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 6862963501421172195358) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 1157507577135939598) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943288) (lf 1044946173754671118) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 50029725442059) (lf 1134999473396146216) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685058221) (lf 8855364989270316662824) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1157559254988521498) (lf 120410684874907) (lf 120410684874907)) (node (lf 3416479) (lf 134150485868566) (lf 3416479) (lf 3416479))) (node (node (lf 270361) (lf 1080981565829988387) (lf 270361) (lf 270361)) (node (lf 1468216364308684866) (lf 8043744286519220420662) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1712289) (lf 1157560359734657128) (lf 1712289) (lf 1712289)) (node (lf 3391789) (lf 8560181053094384680996) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1155205) (lf 3211591) (lf 111061815361574) (lf 1155205)) (node (lf 1026919682362613892) (lf 6715371526736136437776) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027399367) (lf 8043744288718243676218) (lf 14027399367) (lf 14027399367)) (node (lf 2023655) (lf 6125057697579801018376) (lf 2023655) (lf 2023655))) (node (node (lf 774704907479523460) (lf 3228023) (lf 1099005865984163944) (lf 774704907479523460)) (node (lf 1433647) (lf 6641584557038233780252) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 725164211529007112) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 1107996568403755020) (lf 2007157) (lf 2007157))) (node (node (lf 30238650343447) (lf 900803493190197272) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 7896044219945569435678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 91270269943828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243499579) (lf 1107976775717404692) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981886983818403986) (lf 95665967710243) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819226783) (lf 963864886713696300) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 1157540564095877158) (lf 14832853197) (lf 14832853197)) (node (lf 3408145) (lf 7748371185964799000602) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926016521) (lf 3162451) (lf 115462009143366) (lf 40134926016521)) (node (lf 1035927981531652230) (lf 6198808653873847435288) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13826097355) (lf 963880279876485192) (lf 13826097355) (lf 13826097355)) (node (lf 136904835899561) (lf 134149546344456) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961593105864873598986) (lf 3391869) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3288703017) (lf 7600896313666168111132) (lf 3288703017) (lf 3288703017)) (node (lf 133605361361107) (lf 1157562552315494408) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664330421) (lf 6125012664882062114830) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 918820090991370268) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622761) (lf 9150566932148176764958) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 738678859641421846) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606975708) (lf 127556905664532) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8117414157133615939724) (lf 100064014286883) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 1116988373556199470) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 17248977012) (lf 8523604047) (lf 8523604047)) (node (lf 3490073) (lf 137449289236506) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92919001391241) (lf 3490145) (lf 137453047332946) (lf 92919001391241)) (node (lf 128105521160359) (lf 6641602569237720039448) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 1117005965742243918) (lf 1695823) (lf 1695823)) (node (lf 68726792478765) (lf 9395404812) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 26939175854093) (lf 702640711203520528) (lf 26939175854093) (lf 26939175854093)) (node (lf 1482805) (lf 9150566931048665137180) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 945844441829752844) (lf 14832804051) (lf 14832804051)) (node (lf 135805995245751) (lf 127552879132686) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119309428007063) (lf 963857187447529502) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094124061) (lf 9150404808059149271080) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 747686059164614682) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 9224110709665224228886) (lf 2105593) (lf 2105593))) (node (node (lf 86441664369572614550765582) (lf 1117004865827602499) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15369674957) (lf 7600959378354602573878) (lf 15369674957) (lf 15369674957)) (node (lf 1827033) (lf 115462277963858) (lf 1827033) (lf 1827033)) (node (lf 3326245) (lf 9002758795676143108132) (lf 3326245) (lf 3326245)))) (node (node (node (lf 24740957921293) (lf 3244397) (lf 1126010970805583942) (lf 24740957921293)) (node (lf 1425580) (lf 1116976278928293912) (lf 1425580) (lf 1425580)) (node (lf 122609439662223) (lf 1117024657439916144) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974385) (lf 9224119711366920847372) (lf 1974385) (lf 1974385))) (node (node (lf 6493974569610265067656) (lf 1080943082922860560) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 65425170161687) (lf 8043564129339985739806) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426780905495) (lf 9529729038) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554793) (lf 9002956941965119864846) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10404224882845128286218) (lf 837764093187670060) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091053) (lf 963862687690440744) (lf 16980091053) (lf 16980091053)) (node (lf 8191345281055680184474) (lf 747687708901818404) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3547567) (lf 7748524306153106620438) (lf 3547567) (lf 3547567))) (node (node (lf 1319065) (lf 1135039055815114819) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 963870384271835190) (lf 127007486189767) (lf 127007486189767)) (node (lf 548899) (lf 137449758998636) (lf 548899) (lf 548899)) (node (lf 3457327) (lf 1098989370759610404) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 11208302727) (lf 3342663) (lf 9076743931454231822374) (lf 11208302727)) (node (lf 1324083581899038754) (lf 7896026197850478526480) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 128107132035271) (lf 9150566947541339553850) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 7305658325498614562824) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980976582788) (lf 3342711) (lf 1126035160329830518) (lf 7527046286980976582788)) (node (lf 11879702671) (lf 6641602571436743295004) (lf 11879702671) (lf 11879702671)) (node (lf 16174948553) (lf 1157516372826439688) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 9224470992137856385036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252047977422454807) (lf 981868287690825752) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825655849) (lf 9297996769550045495326) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061472918) (lf 108862456250388) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138555311407290) (lf 15570108436) (lf 138555311407290) (lf 138555311407290))) (node (node (lf 33537051025429) (lf 1080962874132160564) (lf 33537051025429) (lf 33537051025429)) (node (lf 516145) (lf 7896026214343152943150) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 13288874054) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 8560036932408750424090) (lf 3522833) (lf 3522833)))) (node (node (node (lf 84122371432583) (lf 3342675) (lf 135253218738246) (lf 84122371432583)) (node (lf 57727112241189) (lf 7895909108658213191704) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162573) (lf 1117002667207360584) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835670185) (lf 7748524298456525225992) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198713999) (lf 3506557) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703081) (lf 9150422815860589019164) (lf 7583703081) (lf 7583703081)) (node (lf 1089990970954121427) (lf 141296639574028) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9150688575524852891828) (lf 6125057700878335901710) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7896026205551489900690) (lf 981870486714081308) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16711622825) (lf 1116979577463177246) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 17248206870) (lf 14564368585) (lf 14564368585)) (node (lf 69827243728959) (lf 137452510461972) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 34636696870935) (lf 1135009369000796218) (lf 34636696870935) (lf 34636696870935)) (node (lf 1450145) (lf 819754096684089396) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 1157540566243360838) (lf 14967070927) (lf 14967070927)) (node (lf 3277083) (lf 9002902905366661087258) (lf 3277083) (lf 3277083)))) (node (node (node (lf 6198790635083801870468) (lf 3195235) (lf 137454523727976) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 7896017195049270280216) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448523) (lf 1135023662786642004) (lf 14027448523) (lf 14027448523)) (node (lf 68726792233005) (lf 6125012663782550487052) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361882121) (lf 774698305241579536) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702591025317) (lf 1116978477951549468) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 88520082161676) (lf 16443482325) (lf 16443482325)) (node (lf 1117028513516011702) (lf 137448483930126) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 972878685320454294) (lf 774711499381112872) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107765) (lf 8855274917277769089064) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 891801247240732698) (lf 121510733373595) (lf 121510733373595)) (node (lf 3219847) (lf 747680008763654166) (lf 3219847) (lf 3219847))) (node (node (lf 7010483411371519295630) (lf 963883575726948387) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 125358554317000) (lf 7896125297933001785398) (lf 125358554317000) (lf 125358554317000)) (node (lf 1810649) (lf 1157552661676752978) (lf 1810649) (lf 1810649)) (node (lf 3260711) (lf 115459727441956) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9887652997286160605194) (lf 3285391) (lf 9076743949046417866822) (lf 9887652997286160605194)) (node (lf 59927477723173) (lf 6420178592157042720796) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465229) (lf 141302814277665) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279994892218925104) (lf 127552744914956) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7674638256168252833928) (lf 79173293465616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93696104730989123407757334) (lf 8043591150937750011934) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 1157533965415399438) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 891797393312530452) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 87421711769747) (lf 954857684640227372) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341883) (lf 9298239969427482083368) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956382669815962) (lf 1157552658589745188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 1044946174291542038) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 136347898544195) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 9150666024534118629430) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 76974940848136) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 13557350438) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p34439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bd445287710f32476465691bd1962288c30182c10d861ae48e685ff052a082432151d98eae30145f6852d0eaa301c34c874b0dea22a43b987e7114a1dc43cc87591802473c32c8be30cb62e3c1e083b723aa473414a83cd085a07fc6f6824b0d8608245ac51cd80e2023c51181f12399475e195832d16b2017453551d5857e0b045ac805b1445474e2f483c3077a058a8e8c75918021d5460383cb17c619648e7ccaf085a37a28e6c48f01d1472e1af8732a3932ad404a81b8a38f0d942c986f50e66471645191c3917222da8e0d1bd144600cc8dfc16314d546f62f683c30782023c07f51b7a36e2efa8ddc69b1b6d46e63aa8c070eae30145f686991b6d46de10482eca36b1ddc3dc51b384120b8a698cd310dd2349a5f5cbeb0b722c328d8d12b114546be457885ca35b17a41e183bd02be00740b151ab8bc60f0c1db81b8a3530edc1d787bb06a94676349919ca34f08fc5c051a58c2e19b28d1c7590eaa19b42ff871ea3431864205519f83b2064a3bdc8af0ef546763aa871d0ae21eea3f1c7e321e743cc1f8519b8a1a102a8ccc1050019465e16c8206a32b0b2c1048266a3271d4429385a90ba54646293875106460e0436583a50de6457c405518f875e176c0f24183830600328c6c1f50369462e2e9874522aa213a8c4c37103ea06140da518583ea166c8c251878d1618028c2c5bf0be1460e29f84e0a303124c2df917722d217c4219917f8a7e0f9a343c759093e1a1a8bec22704cd45ee3478312a2f31d6434351778b2a165c1f35175886611f28b9c809074945a624991690be145c626084c30d2615ea8b7c43308a9201e40383a4a2db0824138516b8d121b728b4c41908f9459e1fc800c8dbf1b7c2ff86e2a2cb1a3c36d51638eee216a8b0c225061d457e3b888a4a2bb0e94141880911721fba8adc1f50b4a02540db51599172210242bc77510ae174a418c5d708f91fce2c7865f051211143f988591061455e3f888871179201e4039155918a230a8a9c4330aed1e9e45887a6a2a322e43fd514f84de00b421847bd91321ef28a6c60507c9452e2528106999318fc3834cc785960dbc1048cc9198e0f128a4c1f7227617a41e251478c7e1ae23fec1af05ba1f0c45387fca28b1a3c300514384120dbc17251418c2a18020adc1f702b544fe2d1873ca27b07cc0fb8a44a27707dc0b041df83e60e440ef4819816e13b440c51398c32180289bc6170c0144d605b87dd8fba13b644c879089cf13b427385d2a267185c3725131918a200a897c74d0e9144b63a78593074a06bc404912b91721f02894c7530cfa0e9444288871019449e45c8880a24b106c20151238522025a890c60b0c0121ce4578872a23f437410f511d90be17e288dc7df0f5321fc3d451198bc6176c1e183af031615e408181e2a22f007487f511587820edc00c801705292d7e2f683c30782023c07d4b5b8eb21d5c5b08b5b0c4a2d7a86bc69121ad440e88183eea227213440e5111a19e1f62887c7610f7943ee3ac875721f51db63b687e2a21b1f8c1f990f38eda207a3ddc21b0eb21d5c3aa85e30bb61eec34786170e3a435c33686db0a9615dc22b84e308d643ca87ec75f078e205c1f950f39b5a36845cac3c921e51eee10d87590eaa178c2ed83c3077a0ebc1888b950bf617f4336866f0e3a1c7c22b82970a960d1415681e51b76357467d90fd00de15dc8868d3f037a05f405b87bb0f1f22c43c7510d8bda176c2b6810308fa442e286802b0289361e11c8243047e32cc6c38011042944261e381fd216d441e1e381fd0eb21d5c3208643081a08e41f79105843e440e40e884d0fc1440620684111966004c1f147638ec6001287fc013001943de3ac87570c5218ac5ff4b958eaa36ec5ca868b0e3a43dc6d490fd88ae152c2b6846b1b5a368487ac3c921e943de3aa8b950d161c742a587570d7236ec0fe87590bd2176c33686730c32183c14b8da11b620f1c87b856d1b5a145c27784af10721d7c3ed8817043e0fc487dc6290c56319287bc5e30bb6136c2bb4b958eaa2e546d686930e3a15b46d450ef820600325cacdb71b762e5487784a50bc6176c2a590f70aed2e562528dbb0eb21d5c3aa85e90bb619b433985ff0c32183c38f8da10a2e36c413984ef0dd231945ca8c6921f3196c6d950f78792115c2358da121eb13bc879c3f3095e43c640b88b1107143be0fe87590eaa1c742ff866d0cde0ab467d8da91aba01bc22b83c91b7611ac6d084ef21711d6e3ad80048faf1db43eb50ed802e11341f344ad879212b2875c06d217943a61de83b705cd42fe00290bf040d1e8645787a082f701b40ce817aa1cf0074006483d909a20f2872c5f9095a2184871c87f1075438627083e4a1bf106c32050dd8bf21f6c458885ea1b708fc11050d9802e003286bc757077a0ebc36d86dd0a1e0c3a86ac10d1a59434e0ce8112a1a321842fc50cf915e1f32866c2e30d751e0e45787828ec322643b050cb808603f2864c0eb003603325dbc6cd176d315e3658c56a18f009c00650c58ec20012861c7570a161b6a3b4c5f910c61d9e3b4876700094306011800ca17f1f34457875aa17b067404250bb8036003285cc3f3216f205c3af875d8eba001285ac85f216722c440b50b18a1a131a857c8b10fb542b63ac90ab854e19ba854c1fd044512a61e484a8a14f122c15f86290cf9) (ReplayFast.packedGroup 6 0xb5c6d8860713b627743ac8c47077a0ebc328875f0d7617fc344868d0c86094418881cd0bf20b5c3aa87570d7a277462488610eca20ec2648dbb1be636b23afc759188e1d5462586510eae3124193835f0d360b5c6d8860703fe276c4ee874b05b61fec3b788a30dea14c461680190bf2085c319885f0ebe205c3ed875718921d54625869b19060d7c6d8860713b627743ac8c470bda0f0c1e086430c8208e41318251081a03fc6cd8a29043e0884160919107e2106c6e34df38d9612aa42ec85d0bf132c6514803317ed30163ab8c490eaa312c1de83b70d2e1a6c1768bc298031f0445c87b097fb1dcc4424bf782c629ba5f1c3bd076e1a5c1764bdd804a03f25dfc535238d2e3e1de83b705d92d6600782948c97066c13e865b00ee027c67046498c9617ec3244aaf8dea29ae20a8a239152209644388248d8718946d846bd8d8617f435e4881821a042c557482f802a00323f3c0bd17710e861e083bd04d209bc00890ba839b1d643ab87550e96301c6008c0507422f7424585310c4a07345c782bb0cb619fc4418771104610543f38071105e29ac1d08bdd0bda0f0c1e08031006a03fc51147e78eb230041d08bdd09161d5c60286250eaa301c0e68b8f0cb61d2c15d867f11021dbc3f787e71be61a6c5df8363077a0edc1448ab583fe0bb20e6c7e70eb230043ab8c0507422f743128755180e0ef41db8bfd0d362efc0e68be30cb237a417682118eb21d5c10882090c9507363ab8c05105e29ac19681ef07422f7429887591802122c5fb8b5900e202540478ab514460b048e687970f321e6c3b787710ee61f043d9880d10aa07340a74b5997ee1d5c6028755180e2ff434d8bbf105e29ac196875918020e845ee86250a62122c1e083b7052a07fc104841516b220a415f824b0eee1faa5fec757180a20bc535832d0fce1d6460083a117ba1894298848b0eaa301c3a58df30dea19644548be30ee6209420a8bf7905e29ac1d08bdd006200d48de8a22905f1f9c5fb882f0bd2178c1e183bd09c2057c8d6911521dd2fde3f3875918021d5c60283a117ba18943aa8c070bd20f0c1de83b7171e196c6f48df30d362efc176816317db1814009826304291f9e3ac8c010eae30141d08bdd0c4a14c42458755180e1d2c2f485e307860ef434b87e70c0619042ff86bb17da2e3c15d865b06c619fc44088830ede1dc445b88a50e661bd42c98587065a2ad45fe8a6b2312474a5f6c7e70c061d5c3aa8759074219042ff86bb0c960ef41db91b28fcf1d646008755180e1d5c60283a117ba18946f4865917c61a5c3f38beb889a37623f3c75918021d5c60283a117ba18946938755180e37a432d8b8f0bd2178c1e183c1077a0edc14a8cdd03722ad40ce8d670fce29ac0b1815f161b040488b47e783fe1d646008757180a0e845ee86250a621d2c19681090dea2efc45482090ee62d643f382bf0072092a417c75918021d5c60283a117ba18943aa8c0717da1a6458691151b6e2e3c417865b1bd12c361f2914d0c1237b2417c7590eae1d5430186b90bfe19021d0c757180a1d646008755180e47045f1865907422fb434c8df30b1f1d5c3aa83bd076e182436183e700320b8a1d0c5ed196200c42f48b0d0862188c3ac8c0123822f8c2438755180e19642c78757180a1d2c1de83b717ee01c4222882b105e1dbc3b98881117a19fc1d082bb057e1ccc5c78b590d2e1a6c8db4b0d87a61d646008755180e47045f186591902121c2c78cb100621d5c602874b07820ef420d8b0d1bd2189c5ac827104de188411b8bf700e211148df882b0ede21442e98beb23930a4404d4beb8bda0f0c1e080fd017e02f45f54bf7a3822f8c65880310bda0f0c1e080ff23a2288a586c75918021d5460391c117c6196465880310bb60f0c1e083bd076e0ebc013802b07fa079c8a48d4b17ee2c3408c8a6aa3831d6460091c916b232c40188755180e17a41e183bd1b66196c8e08b8ea3ab040400651c9a39236ca8dfccb100621d5c60285e907860ef429a91bea3931d646008755180e196c5c791d9196200c43ab8c050e9617a42f183c3077a0edc1e58bed0d3214b42c591d50c461bd4451876f1082134c0b18a6b021647228eaccb1006217b42f483c1077a10c48e7c26f005a18848dcc2a7046d32c63ab8c050eb230043aa8c0707820ef48e786230c4e2d648dc8caf04e2196c32c860d171e2f8c10483cb177e1b0c34d8cb0a3731d646008757180a473c3138b590eaa301c3a591d500ba016c5358a2303de123c8dc8be30cb2474403880e90f3a1dd4444867aa3a31d646008755180e1964670807923bd46e63ac8c010eae30148e7862716b2016c511805d14d6475c8ea91d107960f348ee91b9171e01dc8efd1ab156946e63ac8c010eae30143138b590eaa0f041db82952372082436151dd8eaa301c3ab8c0517da1a643ac8c0107820edc6708ce30cb61b0c5c791db84120a528e8c7591802123c3ab8c050a6a07bc3aa8c0700e203a43cb87990f361dbc3b887730f821fbc3d9880d10aa053c0e68ab5012a2e3c32d83630509073608a8755180e1d2c2ed83c3075e164c1b285d3035a0e940e6816503c62c328e7d1d923a2473a8e9d1d3222e057a8ecc757180a17a41e183bd065a475c8df51cf8eae30145f6852d0eaa301c34c87591802473c32c8be30cb62e3c3a583c1076e)) (q (ReplayFast.packedGroup 6 0x1d5463c83c1077a46240188035006630f45c08d9b0c46464413381811732026c3bb869923670f2c62e47778eaa1d6463c836303fe1d5c63b8dc714ea0cb429a80710e961bd4451876f0fde0a0a0c0c031077a0f043ac80331702464413381ff006a30f46cd86230eae31dc19685350eaa31e43a58181232a2f2c34d877705b946463ac85db07860ebc0128029044e33ac0f38bb501462cf20c0c7550eb231e42f183c3077a0edc1b2835f06b22b745e58c27036a46540c08025044e2cf467580a3176946260f7815101d21ecc4538798a2db17b42f483c1077a09bc21882daa2a31d642f485db077a0ebc28f8317229f319c08d81cca24f1d642f683c30782100401083fd18a603f461e8a2f006a029464650d58eb217b41e083c301fa28bc85ac5db090a1224629804d1be7113423e4dc7a35a37146e38de98eb21d5c63b8129024e378663381cd0dbe1b2c6dd4dc7801a17a41e183bd001e058a6e2c3c3077a17a40af4d078af21c243974cb189e2319a657c32d0de20544641c8ab190321643db4b298c522ca263ec383074931261b281ae97271a6c8e54b6b8eb22dac3128b9296d71d645b58c3c988f0f041de916c8693189c1a44c458bda0f0c1e080bb01f5310e3d988a710a530b63b9879a825717a42ed83c3077a0ebc095913b0036079a607c7c703a92256458889494df17a42ed851b14de36ea602c7570c3a1b725fbc757077a0ebc18783110d12187428a86da97bb0f041db8099052929be3ac875714dd1d966e28de109de37d2045c7590eaa022c3b28c78978703fc5174b938c562e025b6c60b042d2dae3138b6a965300dc6564ac994ee1b2c5394a6f8f2a196463b87f18d96319a3cac7570eaa31ec3658c6c8ecb19745ce475f817202ec339408b8eb2022a16dc7590eae192463b8a75170230f431580391959022e32c865f173101363f8875f0d2e0b6c311808b0eae31243ac8c470e9601348d68a6f0a6a1bd4452877111061d943ca8a2910c30b04401c48f0cf91d9616d875f0c061d643b2404d85b61d7c301808b0eb21d543ab83bd076e013432187fd8bfe433217ec6cb1a9d0136026800d0fe20b6c3af86030d2e022c3aa83b707820134311875718921d2c2f485db07860ef417186bb0d121a2c34683e3083610b428b826702c6310c10d8a6f0a4e1bd445087790ffe1ff40e6811b0d960bf23fec3bd076e0ebc189822502020d5413d47f181161d5c62483bd076e0c9c1718bc28fdb1a6c86a47958bda0f0c1e083bd00822f7413347778dea1fec45c88a28ebf1d54625808b0eae31241de83b705ca46ec5e1467f877a0edc1714275885a0f8a044c759188e1d5462583b70782022c14a90f91725013616d808b0eaa312c3ac8c470eae178c1e183c1076e09d404482951726196c6708caf03722b2403b8a29009a013c324408984ea0b6c311808b0eae31243aa8c4b0eb2311c3a585e907860ef4038800f180a32bc63e81630cb629bc5c98535065a022437a8a29115a0b0424780e90c971ddc3cf4275802e00c41de83c10116192c5b68267000e1d546258759188e17b42f183c3076e0a5407f8b931452196c670807701aa2b2468381b7054a09d40c080c88c9700c42f685e907860f041de801701fe32c21f5c01d061d0d260198cac85b71d5c6248759188e0b6c5b686271b610b6e045875718921d6462382db07820ef41388269003e0d243618c2c86930edc1e0808b052a003c006807100621d546258759188e178c1e1805b145202640f882c1091e03a43ca8779100606d40b28183030a303c62283590e260d2216dc08b0eae31243aa8c4b0eb2311c1e083bd1726196c6f486250c4e30b45b6827100b60154514864b1592026c8d5408b8eae31243aa8c4b0eb2311c3af801501162db431382db1726085432d86071bd10b6e148875e85130fac85a85f881171d7c03881ff0eae31243aa8c4b0eb2311c3a5808b185a14c4245862505122e4c1048bc30d360d7c19386f511461dbc3fd82da85130aec32d8363051219fc89387ee8117022c02d886081171d5c624875518960ef41db808b0d2e1a6c1738bc28b93008c07e408b8ebe005403881ff0eae31243aa8c4b0bd20f0c1de8c831452022c564809d0b260d941048bc3064e17240848bf68b9307b43fe408b8bda0f041e180fd01421d7c03881ff0eaa312c3ac8c470e9617a42f183bd076e022c5c982bb0cb60d8c6408caf05121fb43f887790ee61f1c45e81631a5606d43998a6f029205942e48d4b03a207645944c8381a621863af801523911d7e0ff875718921d546258759188e17b42f485e307860f041de83b70ebe188c3128627185a2db44ee8a29190607c4430820917860d7c0dc8ac91b8e10c413786212159371e193803100ba29bc29a810902a20b748a887b09b3717b42f483c1077a01248a748618eae31243ac8c470ebe1894616862716da277451487551896178c1e183b71726196c670807710c1320e3ab8c490eb2311c3af8625185a189c5b689dd14521d5462585e307860edc34d8bc30412083c5c9864b10c127762f683c30782016c07f486183722b2241dc3530f751d963ab87648ebf36c430387570eb2178c1e183b703722b243af87658c1e190a3afc75f178636c43aa8c4b0eb2311c2f683c3078208241078263172603fc3258a288ebf36cc3ab87551896) (ReplayFast.packedGroup 6 0x1d2c1128bb5070e0ac48ae42ff914e1eca09ac181077a0ebc17f87ff062604d486c47ff830243643ac83af0bb60f0c17f80e1061a078c0b286c50eae31dc6e38a75065a14d40f780710eaa31e43a5817f020a2b743bb859306ca1a5c0d691b10de10bfe07087591b8e29d43ab82ff0c3e1b7434486910eef1d543ac8c790eae31dc2f485e3077a0edc17384e10eed0bfe0e6818105fe43623f6cadd0b2604246248c0102990dee40583a485ff1d5c3ac8c770bd2176c1e183af05fe1b2c63381370a3604140f142ff8eb2371c53a85e90bb60bfc08081051a9e146c3f642ff8bb60f0c1d782ff03c505fe2f183c3076e05fc0da42ff822a038410d87570eb231dc6e38a75065a14d43aa8c790e96178c1e183b7075e22040da869715ba1bc42c983651142228c3bc876f0ffe22dc17f872f06f61c24123c355184d03860c087590eae31dc00b80e1001a091c59e8135026e3782123c7550eb231e41db80e1002e060400681010bc60f0c0da8add06ca371c53a88810d2e04543ab8c77065a14d40f7874b07820ef41d790b50ede1ec440488a3029e1bd437880310c461b141378311170207341238c7ca16b1d543ac8c79076e038400b8181001a04042f183c3036a2b741b285931b8e29d44408697020607bc038874b0bb61f0445b81ad0e5e05ac384857918e122063aa875918f21d5c63b85e90bc60f0c1de83b70206040417384e1036a2f2c62e88810d3634b2070c01703021d646e38a75077a0edc070800d216a453c1738c0f8eb21d5c3aa85e90bb60ef41d7860b181e0c3c35c81cd0236319c25a8519180a146a8a7c7590eae1d545e5914f0c16303c35d514f8eaa1d6463c8757237631da85ac7590eaa31e43ab8c770cfe2f2c34d8db71b8e03843ac8a750cfe1d5c3aa8c0f19df182435d4c0f8eb217a42ed83bd075e1a2434683170a36453a3f6c11b18cd1dde62e87ed179503863ac80e10c3219b42358d428ee7063c21d475f8d2e0b9a143c6190cdd03863ab875918ee371c53a832d0a6a07bc3aa8c790e960ef41db875f0062053c3db87751156038431186f504831a5c34d82e7179503863ab875918ee371c53a832d0a6a07bc3af8031029e1ecc3b888530f621dbc3f787c10bb60ebc1e180e103ce2cf46778d411a760f041de8d49048209a48d38d3884831d5c3ac8c771b8e29d429a81ef00e21d5463c874b03fe0a445cc836305060a1c15c8241011628bc5c0804d00b6023461e8add081e164c0d681c50ba51d7e3ac85db075e0f0c07081e7167a33bc6a08d3b1b8e17b41e080fd22da1d7c3b98a2f0c0e0a5c052860f220d03861568759176a1dcc05087570eb231dc6e38a75065a14d40f78071006203ac0a78a2f0f660acc3b8879901c11dce3af829104ed1d7e64a8d3b0eb20f041de82671a7208f45c041818eb2371c53a81810ebe1d5c3ac8c770bda176c1e183c1077a0ebc07e801d003e010c02081e716d6192459e90b51a9106063ac87570eee060402487730c1e1e5e30286408ee71d6451787770302012461e848d003e00c41e083bd04d207fc3ac8dc714ea07bc038875518f20a445cc836305720a0c07487ef11721e5a116c7590cdd06063bb875907820ef40c085b904de089c116866e8b731d643ab83c1077a183c320860722fa19ba0c0c77703021d64517875718ee371c53a832d0a6a07bc3aa8c790e96178c1e183bd076e366c31191670142008c012919118a612148de8bb501822cf42dc8773073e0ae45cc919517961a6c08486f515ba22840da877902ca303a3b9c7570eb231dc6e38a75065a14d40f780710e960ef41d780e50f321dcc3b88383236d46f63ab875918ee371c53a832d0a6a07bc038874b077a0ebc15980e50f321dcc3b88381236f22940e686f30d8a0c5a8c8d167004a02843bb8d9b0c461d646e38a75145e06043ab8c77065a14d40f780710eaa31e43a580c3018a2cf45da838705661dcc07280e10b9a12240a4804d03ae0f2c3e38c5d0ef21a6445086f48ee71d5c3ac8c77065a14d40f7875518f21d2c1de87990f361dc43b988a5101a1bd41d2869b06c62f2c8ca8b98a2cf1d646e38a75145e1ddc86a85ed1b3618cc00385db07820ef4893847d0cde1134113809b0522099a893c7590cd9435600580070eb21d5c2ed83c307820ef41d7802b004e00b40f3826f04ce2cf43098607224e190463391670232314c0528cee8eef1d64517800b000e371c53a81ef00e22e0401982bd0eee0b6c12487710f3203a407084850142314c8b390d484930af401987570eb231dc196853503de1d2c2f685e90f661f94452814f022a4644218862304921bcc10d86c522a1464600580070eb2176c1e183af22ce009c6298c8d03ce029459e47778eb228bc5c082bd1b8e29d4019875718ee0cb429a81ef00e2176c1e183bd075e006c00e8021003e079c59e877701d21e643b887b3029e42d608b830f03991dde3ac85ed216906063ac8a2f0016001c6e38a750bda176c0c0877709121214246804d18a630f48b39191170200cc648801b1be5464600387590016459c0248d9b21aa18cc062866e83031d5c3ac8c771b8e29d4196853503de1d2c1e083bd05660af415c8bb517022e64113818102a232443db801d00421dd468788ab0522454413486c50c461bca3bbc759145e001c3ab8c771b8e29d4196853500e2))) (q (q (ReplayFast.packedGroup 6 0x42c53a815f03ae445a0c0c7590eaa31e43ab8c77077a0edc120818083a31d6403c8a2f008600320c0c127025e10b4028876f03a20f440088031116e1f043aa875918f20d942c981ed0eae31dc3a585e30bb61cbc38482dd030229d429a8211035632bc0b286c50562348c26d857908710b760708cd084231d64026812f024e004407085ed07860f040ce8079145e03ec021800d04220a0e23984368423358c0808d4283a300443aa875918f21d5c63b8c5d0d3214b40e888410b26134a0e8c75902160842098c60d07c904be09380110eb204bc0e8813117960424108ca75235a00340ebc3c3077a17a46f4815e83a3049c00880e10eb21d5c63b8b6b0c92352466e801d033a47546b34131824e00440ff80510ede22dc3f787550eb231e41b2859301c21d2c2f685e90bc60f0c1de83b7075e08245cc8131003643a434b872f0e661c24045808908aa003413b827906aa04040c7815f087602fc03041318eaa1d6463c836501c217b41e183c101f628bc03b82b9050504be3ac875518f201443b7875718ee0d943fd81ff025e2f2c098821104122dac69341318eaa1d6463c836500a21dbc2c9812703da1f040d581650022183410a824f1a3246a413c412f8d360c9c16e412780a21dbc3aa875918f21d5c63b812f0d362f2c098812701c21d642f683c1078603fc517875518f2164c0f680510ede1f04097875718ee1a6c5e58131189201e404480d9236504c63ac80d918ba17b41e083c301c203fc517882b0eaa31e42c985e9077a04c40b18a750796013403c848903a21112097c75900a21dbc06c8c5d0bda0f041e180e101fe28bc45b87c10eaa31e41b285930e9617a41de8733025e058c53a8109179604c41e5804d00f207460458c890412073e0198b8082631d641e183bd0bd2058c53a8109179617b41e080e101fe28bc61e82db01ae082403b8b98825f1d642f683c10786038407f8a2f0eaa31e42c981ed189201e404483cb024f30f406dc7590bda0f041e180e101fe28bc2f483bd02c6324401a8a7481b31d64420875518f2164c3ab8c770d3214b426980538eb217a41e183bd0216014a06bc7590bda0f041e180e101fe28bc2f483bd191200d4029c16314e901463aa875918f20d940f680e10eae31dc2f683c307821ec445180d71796014453a8535065a053c0a68031021603fc62e8a2f006600d45c08c3d00a607fc1048b9900ee0ae41e5804d09121fca029c74b07820ef41db82ed04e21a5c31186f480a317a41e183bd02be228c07087570eb231dc3a585ed07860f0406d8c670a4e014451780ff03a2015c02c8b810c920cac66e8d270de6067406c40518eae1d6463b80db18ce014c19580511701014e3ac80d71796036c63387590e96228c3ab8c770a4e17a41e183bd076e058c093801100a60bb434b86f4824f46b41de87570eb231dc293874b076e003409382e70d2e1bc2028c3c3077a17a40b191ad0eae1d6463b852710a21d5463c859303da1d2c02e8051187a12342e985b5167a049400640db8eb220243aa8c7906ca07b43ab8c770e9604bc094813302622cf40e6832307060e943ac87c903da03843ab8c770bda17a41e183c1077a058c06d81d7145e015c07d81d10c9202846938cdd033a073a0ebc759057a2e04028800c81b71d6402c805d145e0af45c040d790121f243d887550eb231e41b281ed01c21d5c63b874b0bda0f0c1e08327026a29d417e85cb0a4e14c46338c3d1b8a04bc0998b3d039a0e0c1d281d7014203ec51780db0eb217a41de839f057a035c5c081d700ba2cf4097913a81b71d643ab8c7705fa14c461e852718ce172c3d8813514ea0c9c40487c90eaa31e41b281ed01c21d2c661812f02662cf40e68383074a075c15e80db1702017464441d180ae01645b540d990a21f243aa875918f2164c0f680e10eae31dc3a585ed07860f0436581cd025a2cf42da85d303a2028406c80fb145d049e3ab8759024e31da17ec7570eb231dc193875518f21a6c3a588a30de21bd43d8813514ea17a41e183bd02c6057c02982fd024f04a40938c670d960732029c05300a22daa17ed1ad001906063ac804d07c601e402c8a2e826b0c9c0f6853502120532070c7550eb231e43ab8c7700e2371c53a81ef0a6a0cb40708bcb05fa1fb417e80170eb204d459e81811b8e29d40f785e307860edc0da816503061ffc0068c27116a06141be877918e21f1c2d781d28fff1d543ac8c790eae31dc0708bcb0d360d7c00b81810e96060c0068c27030a31c42c387130e5d0bf63aa875918f21d5c63b80e117961a6c00b8135167a06046e38a75065a14d4038874b077a0ebc08a8119022e319c0e683130d8a1b5c37888a30ede1f043f88add05fa00340828cef0eed1fc60f785930212312217ec5e307860edc0da42b19a6234b2070c0e1002e0ef41db90e905c6182c148821481c3005c3ac8135167a03840c08dc714ea17b42f183c307820ef41db82e305ce07fc305824f04122e6415881cd022e0bf411b87b30ffe1fc409d8101036a025c15280fc8fff1d5c8b547f18eae1d6463b85e90bb6353c28d87f08f671d5c3aa84db0d1a1ae217ec759026a2cf46e38a75039a045c07081810eae31dc3aa85e90bb617fc310861f0d72136c28b8c6702860bf2158c7550eb231e41b18135167a03843ab8c771b8e29d419681ef00e2) (ReplayFast.packedGroup 6 0x35c2f185ed08aa01346b183b70782022c14a80110d8a1d5c63b81d714ea14d402881150eaa31e42c981ed0e9617a42ed843f03a2174c08284f50a36319a06dc1ed01b5035e02881150eb217a42ed83c3077a0ebc0b281e3167a05ac0e78c708187014c02881150eaa1d6463c83650b261d5c63b874b0bd2178c2ed83c3077a0ebc34c852d018605940f18b3d02d631c42bd85770e12129439788bb0ee2210c268810b0301030e3ab875918ee1d5463c8051022a0d942c985e907860ef4093405380a204543aa875918f20d942c9875718ee17a41e183bd00a6059406b803101863174093c18101bf14b40f6832d0216036e0a88c010355030e06b80530eb2030c638856f00a2036c08a87590bd2176c1e183bd075e004c006801b0042079c28c8b3d18ce04640c040db8ade15cc08a87590bd2178c1e183bd075e44640af84e1167a036c53a40d780a61d640618c710ade15cc028811507820ef41db83af229229d406b91190eee2cf406dc609022e04640e68c670626036409340d78eb2014c0b280df18ba0f041d783b7077a014408a9149018631c42b7875701ae17f42ff812b05b6036c320800d003209c2095c75900a6059406f8c5d02561d64029816501be317406b875718ee0f041d783b7077a014408a914914ea0cb429a85ed0786038407f8a2f018631c42b785730eaa31e41b2859303da1d2c0a4803303562e043e0876f1146084431186f50de61a5c36286948423366c1e9800c81bf1d5c3ac8c7707820ebc1db83bd00a204548a48a750a6a1d5463c83650b2607b434c810b03561f0c3b8884309a5035e3ac83c1075e0edc1de8051022a452453a85ed0786038407f8a2f00a6030c638856f0bd2176c06b800d01b604ac0198b811b364354319851901be319c08c8b3c82571d642f683c10786038407f8a2f191201e41e5808881b71d641e083af076e0ef408a914914ea17b41e180e101fe28bc2f485db187a0b6c01a90d5195214646588ca281af1d641e083af076e0ef40288115229229d42f683c301c203fc51783d3187a00d4644807901b60222061c75901ae16a46338051022a17a42ed85ab18a60ebc1e185af167a079c236851900a6152c08280c281af152c06b40df8bb604541d783c303ce1d643ab85e90256009c0128a750a321b6c8a840c38bb6014408a83af0786014c0cd819303ce10e421d80c301b6003206bc05302ca10ec06f80d6825f0c8c1c083a481af014408a80e10eb217a41e183bd02be32fc06b8a7481bf014408a87590bd2176c1e183bd076e057c53a810902162f2c62e82e305ce182c355860109b603640e6811b18ce0ffc28c40d9877a0ebc187861f0625014e02881150eb21d542ed83c3077a0ebc0f18b3d00a631c40b581d714ea045c0e680d91aea45ec38e40d98eaa1d6463c83b7075e1c24389824681af1d5c3ac8c77065a14d43aa8c7906ca164c0f680e10e9617b41e183c103561f043b787b110a205442e9803101be2f0a029c051022a1d642f483c3077a06043ac8053025e31740858d1280a7036402980d683af014408a8dc4839f04bc0c0c15f14e9035e06b800c825f1d641d785db00a204541e181e3167a1d5463c875718ee1d2c2f485e30a6a0cb408c811718ce0734258851b0af21b1436c86d70e121804097869b1796183433f412f86ca164c39780dda38a1bc206cc759075e176c02881150786078c59e8169184e0edc1aa856d020d014e3ac83af0bb6014408a83c303c62cf40df81ed0eaa31e43ab8c770e9617a41de801901b2317434c852d02be014c53a8031022e042c65781cd0d8a0c4a06cc759075e176c08a83c303c62cf43ab87550bd2178c1de83b702be29d408c8c67096215e428d84e10d1e0f7486640538eae1d6463b83c3077a014408a85e902be29d419685ed0782038407f8a2f0eaa31e41b281ed0e960364029876f197e324440480dd0749036e3ac8013079e0f6461e8c5d00a6036a06bc759075e176c02881150786078c59e81bd01c20f041de83b7025e035c0268437188a28bc03c8cbb003600948a48c8904ce073c53a40d78eb210cc06b8c52825f01440de80e1025e32ec0ce8cea825f04543ac83c1077a0edc1d7801b004e00948a48a7522da046408b91510c0e319c0e68611024f1b5c30040d78eb20ebc2ed8051022a0f0c0f18b3d02ce07040de80e10bda0f041de83b701ae22d445b88bb0ef21dbc3b8883310a2049c00d802501fe45241338a2f14ea2e0412482da824f1d543ac8c790b2607b407089fb13f21d5c63b874b0bda0f0c1e080fb145e121400285d308b61dac293853121e5035e3ac80e10eaa31e43ab8c7707820edc06b82951732049c5c78bcb0d36360c1408ce2824f0d942c9874b0bc6176c34b86090f66341a06bc7550eb20602028c12f00a21dbc070875903ae330c093911701b2035c62e83cb1879049e3aa875918f201443b787c101c2330c09383bd076e37a453a82e30fe22f2a0ebc1d70eb203841db83c1024e0a545cc85ed078601dc1408a2f1a7203ec07f911704ee09e408082a5235235e20ebc759024e01443b788b70eaa060663c83650b261d5c63b874b17261ccc5f18bca825f049c070875907820edc02682951732022c03e8ce0824f04bc09380510ede21043aa875918f2164c3ab8c770bd20f0c1de81810796317434c852d09a6)) (q (ReplayFast.packedGroup 6 0x1d2c1e185e9077a04ac0268c41091618942988d271bbe13d401885b5082a0e741d1832306560cb441088271046301c5c38a79118a2164453805702be1f1c455879914660454099812d0dda03a46368b41033a13ac0e944f580a21d543ab8c7b0c4a0f0c2f685e907820ef40b18cad14f200e401a8b87146609c462380ff041e2fac04e404d8eaa0c9c5e68ae10d2e1d5c63d80510e960f0c2f685e9077a01640b1843114f20134196853500e2005c2738c4b013a121c2c88c47170e189c37a88a3117220ac22144e78eaa0f2c2268c5f0216348a02cc7550eae31ec02c832b065a2e1c02e8a7880b31074018812b0d2e1d543ab8c7b00a21d2c2f485db00b229e429a84e70c4e2e1c02d8a330582123c33f86f10d8a145c63684f518960f2c62f810b1a4a149c69044f583da164403c80e90f3e1e6c409888710b61ed42e984f5029d19fe028848f05821d543ab8c7b0a6a07b445288ab114e21643cc87b701d2054403c810b18960f2c62f44e78eaa1d5c63d805914f214d420e8031025607b434b80510e9617a42ed8d271bbe1bd408588a51156317c45388590796214c3db8c4b029e121c2c8811509ce16a628c8c6c80b31074018812b03da182434b87550eae31ec028874b00b201745198b870582123c3138ddf1b82149c6f786ef0d12229435c88a707961e64625807901d1149e3aa85e90bb61b14277851718d90c9e3aa8ae10d2e1d5c63d80510e960f0c2f483bd05ae0c9c2938a7902c600c42da85a9188116d624586250a622aba2d4c3c3077a17a40b180130eaa1d5c35e8ae10796016402e8c4b14662db403c8bdd013e036a293c1091a39116e189845a89a309f404e44899b82377c6a484f118d903663ab87550bd2176c28c80d9180e1b7c123445b848e301a222c6890c060386308860081bb01443aa85ed0bd20f041de827108622e1c044cb291881014e3aa875718f617a42ed83bd075e146c1898c6d039a1b2c08e8d4e809b022407085ed0bc60f0c1e083b70372037408083ff009a036c02990ff01fd10fe286813c81b7036c02643ff8eae1d541de83b7001a0f6400c82e30d7903761de83af01ba073418980d907bb1a240e842db80a21d5432d807715c106ae009841d07c5037606e812b8c121eca06ec2ef02560f0c1de85e902be0edc2f181b901121a5c02887570bb6146c06e824707ba196c0d58adf05b62b4a1eec75717362e5c16dc6cb05b506ae177812b0bd2176c28d869701120edc2f183c303720ef40af80dd048e03840b28757035631ac08d8d4a848f1d543ca82db18d906ae29a832103de01443a581ab0b260d94123810b0e66189c31288b7117e1dbc3ba88a30f8a1bc40d686cb172e316c5bb8c3700ee01f44ee83cb1451037602887570eaa1d2c52d8a4314ee29e4539843f06c6164c191865b0a4e037439942fd83de0cb429a814d19061bd20d5c59306ca1ccc0d588bf049321643e24247865a2efa093c7590eae116a044c24701c21d643ab85e90bb60f0c1de812704922fdc0e6812b1b6600640068101020a0bf40af8dbb0a3602241ee8209087e11141ff845b8c26190a222c41d00c90ffe2f683c3078203fc22283ff145911163ab86cb02362e145188033192910fe3ab8ac887ff01443ab8c6b06922dda1eec7570eaa1af435d83cb0bfe102217ec101020a29ba124c0e1024e091c3108249009a00640068101020a0bf41c1c6890c010bf602887550bd2176c1e183bd075e146c6d9815f062619640e6879518da29e416dc11b1a9d092631082470eae1d542f485db077a0ebc88a87b3001a180408086890a360c4c20482350796082435e40e1876e0ebc070835504231a2c30c81d18c121802070c5e3076e0f0c0db821101c20b6c2ff827b03a209246ae818183022b6c5618175152909262ed83c3075e078c8c780c70816101c09b83cf001906060c08b2102d6308a0e8c5e3076e0f0c0db80510eaa013421c82fd03a219641248d6285fb01443aa8ae115b62b0c38982dd8cb237e216dc279048e44e2124cc7302e230aa123c3c1076e182c14a42118eaa1a2c38f40e18bc6176c2bd821108660382120ccdd1ace0674693421188d610da0ebc46d087507466b58ce1033a34aa0e7c41d00c506060b88169167504ae3448c04824f0f041db829481c31d64061c6190cd9014e0298a0d00fa2862029c07900f62a92028c7590bc60f0c1db80e100a206e456e405181c21d642f683c307820ef41db83af00a2045406180ff229228bc53a8053009a01e46448149197d036e0458ce081af0f041db91da80a717b407080530bc61152061c05301c217b42f180c308aa0222061c12b03da1d543ac8c790b260d9401880c318ba035c09381ad03ae29d43ab8c770a6a0cb406d81091796014408a80e10bda0f0c1e083b700f201f45178b9901f6006c14a80110412003460782a504660364117412b8eaa1d6463c859306ca00c40618c5d01ae075c53a875718ee14d419680db021243a45e541278eb200c40618c5d03ae29d43aa8c790b260d9406b875718ee14d419680db02122f2c1de83b70ebe1f143ba88bf0f821dbc45188510eb200c40618c5d03ae29d43aa8c790b260d9406b875718ee14d419680db02122f2c02980e10e9617b42f183c1076e1bd4378873308aa0134045829504122dac66880e100a61d6401880c318ba) (q (ReplayFast.packedGroup 6 0xb045c3805b1465010e01887550eae31ec028874b1882122c298804314f210544138859111219f485382c1170e015c5194043808604543aa875718f631042988051091600c40f7832d029e1ee440988290829010e3aa8c4100620f0c2ed83af03ce2d046e28a79008604ac6a440438eaa371453c8c4100621d643ab864904c6011c3aa875718f60cb402680510e960ef41db82ed179a010c2da40478eaa371453c85db075e0f0c0f38b41188200c40958d3880871d542ed83af0786079c5a082d90256343a01fc7550eae31ec028874b078617a42ed83af008e310424586250a6202e40188021003a079c5a080431b8235240958a79007e01145198b8705820cac33e8885110e22a406e86f282571d543ab8c7b0a620144312848b0e9617a42ed832d023231b428f86c514d61bca021c7550bb60ebc1e180b9003a079c5a081eb004200c4028875718f6011c620862509161d643a580430c9228cc02282c114f219f43aa875718f60cb429880510c4a122c3a585e90bb62214444888710b222a43da88270de6053c20980dd8d8a13dc06b40b980a21d543ab8c7b008e310431283c30bda17a41e083bd01fa28cc06e802b02c229e401a80b91959037602887550eae31ec0238c410c4a04ac06e8dd88257011c05c40dd8eaa17b41e083c301fa28cc028875718f6011c6208625000e341465680dd01aa18341f1844d19b902e63ac87570b721922023c7590eaa17b42f485db00a628cc05c845707f211f402384310c1e04b4337404781720fe4028875500a628cc24782c103e21d5c63d874b078617a42ed83af00620074024804703ce2e1c53c8b410c4e0cac29a867d110a221c45487b50de6053c362812a825b0a5c02987590eae17b42f483c1077a10c43028643044e099c096812f0266441c64f80d5199904ce65180d519a904be0038291089a026a096ccff220e33d205cc7550eb217b42f48c59017204b401584310c1e19b2096c75518b202e40298a33078617a42ed83bd075e05840f38a79168202946468033170e366c319912681730144241875500a628cc16081f10eae31ec3a583c30bb60ebc018801d0092079c5c38b410c4e029433e80e71112021e42c879c80a70f0c2f683c1219501363aa875718f601443a58697009a188c02991ad14f20cb429a86f5114a229c44180870086218451940438eb21d5c1e185ed078203f402180410c91021e04380710eaa1d5c63d869700a646b453c832d009a188c3a585350dea229445388830f3207bc02880a101ca28cc05c80bb1772316415a84830cf90396160848f01c9021e028875500a6021c51982c10e961d5c63d8697235a29e4196804d0c4614d437a88a5114e220c4014087878617b41e080ff003603ea029c04d00a610b4043412b8232035e28f8c6c810f0edc1de804d00a61d643ab864904c618243aa87fd0c81014e3aa875718f60f0c1de85e902c629e429a832d0d2e0134311874b0dea22ac42c87b703de021c08a814f00a6228c45c882b0bda178c1e083b7025604b41e58c4b025e06e407f8ae1146604d40198079179a2e1c06b80da825f014424387550786178c1db807123aa06d45708591088504b63aa805302561d2c34b804d0c460f0c1de85e902c629e43ab8c7b010e045417e86090bc60edc62f83e702162b840da810107fd04ae1e783d30b1d021e029804d0836021a06cc4b50019021e3aa83c3077a17a40b18a790256021a045c7570c221b6a043c5e90bb614643ab80d900b21a2436d40598eaa0ef41d7845a80a71d543ab8c7b0d2e0f0c1de85e902c629e4196804d0c461d2c29a86f5115621643db88a5114e202c30487590bb60f041d78c410c9219042ff86110c26185435d8267232a083c5ce83111b66301c0458c4b00a6147c12340538eaa301c02882bb0eae31ec53c8535065a07bc3a583c30bda17a42ed83c1022a053c01a8a3301fe03f4046800d15c2040c1b08517025e1f9c0a1404d8eaa1d5c63d8051078617a42f183bd076e01340da81b900b204b40b18a7900a631043128d27195a00d40a48a331a92021c8ea40538eaa1d5c63d83c3077a17a4096816314f214d41968059076e178c02681b900e206d4304869700a21d2c00b812b001a05fc0c28101168231cc02986c50d121bc435c88a3079622e4625882b090e1614221412d80b20edc2f183c3009a06e40da81650d2e1d543ab8c7b00a21d2c2f485db077a00c4007800d030604140bf8185020230ac5a08c7302be014c1be81eb0b5e29e4362832d0a6a1bc445088c50f8e16d40e98c41023210742d4405987861d543ab8c7b00a2176c1de83af235a29e402c801f003a006c0f38b41025a31043128d49022e0c3c603412d80b2007401087550eae31ec02885e90bb601240958b870a32189c24440598eaa46b453c875718f601441e185ed0bd20f040968c411b3610c45c38027069203f4519404d8eaa1d5c63d8051078617b41e0804d235a29e402c812d0266310407f8d9b14660c8e1a48b8680b31d543ab8c7b009a46b453c832d15c21a5c028874b006201642da8c4082671d5402691ad14f2001c57083c30bda17a41e0812d188210c4273802701fa0262096c755235a29e43ab8c7b065a1a5c028874b078617b41e086250b6a349c01a8149146617246a4404d8eaa0c9c5e68ae103da1a5c3ab8c7b00a2) (ReplayFast.packedGroup 6 0x1d5419d86af0e0505fe0fa81b8826b0d9439840e18d1e0382099c0130c0a09d2096c5d50bb21152093c5390b86124c2f840dd8046032206dc1f100f216440d740d783da0d8403b81ae813f0b6478c408b800a443c0bb4059865a14d42e98c430299015629e815e809b008c8ea403f807e01343aa875718f60f0c2f685e90bc60f041de83b70026005c00c81b901fe0bb40b18ae114662f3453c81091a5a324434e803518be0f4c620403f80aa00fc00640478fc6088201fc75507860ef401f80230bd2006c0b08a79004a011c06d85db075e0c3c6038d3f023631b428c851f0c22435a02ac08b008e01343aa875718f60f0c2f483bd076e0154696842d02c629e402c812c8117002c0238755078617a41de8055085a058c53c805918be042c06b8ae080b301342f485e309c212ec25a81030116016202ac0470c0a01343aa87590eae0f0c2f485e3077a0f9432084e10c2212d4081805902be29e2023c03f014201343aa875718f601442f685e9077a0edc02a80dd18be14b404f86250c4e31045c3843100b601740188047146629e40f8848f01ce0cb43cd88870f6a05440868134813f1d5406e8c5f0eae31ec026809f1bd903766d88055007e028402687550eae31ec02885ed0bd2178c312862718822e1c21883cb07a6012402d8031008e312c0068a33090e07c4073879f1026216c27084b5097231b46398585232502e622a83e080ab015402887550eae31ec3618c4080af0a9413d4055807e009c20e80b9003200340268755078617a42f183bd076e015c080810502be037417384e100aa29e202bc04d0eaa0f0c2f485e3077a0edc0b180dd036a0b9c02b8a7881731d543ab8c7b00a20f041de8271170e189c05c40db8eb21d5c309804388361e5a01fc04301b6106c06d803f00861d543ab8c7b00a20f041de80b90c4e2e1c20e827081b700fc3aa875718f60144620862501b602e60268ded1afe1d541de83b70171036e3ab80430eb2184c3cb40898656092a01fc043009a1d541e185ed07820ef41db803f146603f407d8011083a18341f1808f05ce086201fc043011210743aa83b70bc60f0c044801101b606e4570805101a600fc3ab8c7b0bd20ef4620806100c618940af826323aa090206dc03100a2123c16081f100860fa43aa875718f601c4074879f102620a406d8c410c4a14c420940db883a010a04fc3bd076e049a044c0430eaa0224038801501b6310404f841b01b904b662f81278d3a04d206ec04d1a5a1d543ab8c7b0bd2178c1de83b7056218741738bcd0d3a317c27086912185027e3aa807101b631041e183bd0bd2058c53c80d3008600fc3ab8c7b00a2035c20d809f0645036e3aa83c3077a17a40b18a790eae31ec096805081131d541e183bd0bd2058c53c81ff008601442f183b7037204cc570810b0212317c5e6860d01b601dc03c8b9d189608241e58b87024e022206dc7550eae31ec02883bd075e3224096803318822e1c1e58cc701b5010e0268755078617b42f485e307820ef41db804301fa28cc06e8163037229e45708133021204d61738bcc826732fc64880d519d5037601f87550786176c1d780dd1682079c0f2801723a904be226809881bb1d5406e80710bda0f041e1804301fa28cc3ab8c7b00a217a41de816314f2005c0968c41086218140978033170e18cc04f8ceb1a42028c0529107215a3462097c0430eaa17b41e083c301fa28cc06e85e900a21d5c63d8071077a058c53c812d188210c430280170eb2323464880a3014a027c5dc8c590cd6190a096c535091e0b040f88625006a03a420a879f0257204c41440dd807e43643aa80dd188217b41e083c3008603f4519803f001201343aa83c30bd2178c2ed83bd076e058c0da8a7923aa04140c2803509c214646398ca918be129c63640dd807e010c2f485ed002e035c218875507820f0c07e8a330bc6176c1de83b7075e058c64881b514f200cc8ea8b8703ce343c319822d1682045c8b08c0681af01343aa83c30bd2178c1de83b702c606d453c800d020a460c173805598be04345e64043807e1d543ab8c7b00a20f0c2f485e30bb60edc1d78031008618943138c41170e011c02e805b00aa29e451981ef065a14d424780d701d246243ce879f0f3621644098887101e216c3da814f022a079c5a0811918da146406e809f233206d204fc04d0eaa0ef41db8ae10216042462f8bcd07960bb4104809e81bb1d542ed83af078604540f38b410e96178c1db8cbb037207240e58ae1074a06a42e940d78eaa01443ab8c7b008618946208627170e016c519805d14f2011c01883c30bc60edc03880d701ba06e4570807702122e741048bcc81bb01c4028848f0eaa1d5c63d8a790a6a0cb40f7804d0e9605443db8859111219ec8d58ae105b601e45ce8c4b04120f2c5e68c5f0d3a34b206bc07100a21d543ab8c7b008618946208627170e017453c8d1d009a1d541e185e3077a0edc0dc82ed00af2b840848bcc8087010c2168043008e01443aa874b078617b42ed83c100ae19f42478483090e28cc62c8c4b1be603ea02bc043009a37b402380310eaa1d5c63d83bd076e2214445888710261fac02b8a7900ba2e1c195824b03fe02e669382ed05b22f3202bc7b5115231fc6e087550eae31ec3a585e90bb60cb429a86f3029e1b1427b811501ad011e0288755057e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d643ab87550786176c1db800b0206041428f852d02be0d5410581cd00be09e43638b5f17fe300c21b8ddb0cb22f8216ec6e90da10ad659280a5144d08763ac82dd043a18ac3138c2e843b1d643ab8c510c5230c20b0c61902c20ad410e816104f6074c8d4810507fd121e27182ef0dbd0ffe02580a10eb217b42f485db0c1e185c3398def08fa0ffc35586f10a3d08760b0821d056b185c6ce421d82c209ec0e991a9020a012c307919d03fa02843ac85ed0bd2176c1de83af0c2e19cc6f78dcb1bf60c4422b847d078e1aac2b784e30a3e0fcc378881700a2149c458821d10be121c15a41618c32363c33d86c504f6074c2f485db077a0ebc18891a902c2041428f860f0e951d7e2b7843a8e971bc41ff8db08cf7183c30c867a8e93040c0a2467b84f6012c05087590bda176c339847d0cf6363a399c09502fd1b660e985ff0eaa15b438e46ab83a617fc1db83af098e16d42b683548cf71b141d783bd0622074c2f485db233a46a4082856f0b6a147c37880511b621d643ab87550a4e08743648b8316fa1d7c3868dbc8b930f1c1f986d1103613ae43f889a840f07ec10344e790fe22ca25dc3c30bb60ebc0f2810103cd12262b987ba83a7186430d861703a50ffe3ab876e85bb1d643ab84e684171d643ab84ea83a7183c1d783bd06220b741ff877503a609ec335848902021bc439880510416149a244c5ff0eaa1c7c2f185db0af210ec6d4429b9ba212ec6fd420b8d9a36ea0e9c3ff041620ec0e9420b8db236720e9c60f07fe1dd416e811504160ebc1de83110bf61d2c1db835502ca0404378873100a2149c36685b3070a32146e58d9d1bf61d241e381fd119a21643e581d3053609cc6c38765081f087c32690dc85371d5c14d85c90cf6063457143ff8bd2176c28b83af077a0c44105840f0cd6183c16e86ab234612242f185db0af20ffc6de46ab8d560edc1d783550913040437884890e630f041de826904de004487346f18bda17a488b8430881f183c3ac81610ce6372c6ce8def08ae1d8216ec20b075e0ef418885e90bb6145c02580a1078614b40f381eb039a012c05087590eaa2e7c5f88bf5160e19ac5f280a5143e103c13c91a3179e2d7c38782dd17bd103e5cf875517ea1d645f8827321f22e32105c60f075e0ef41888759076e0a5c339827704f6115c37881150e660d543b881010e62082c02887750a4e103c3668d9c8eeb37046f784ef1bbd103e2d9838902ca012c05085fb0e96176c293821d0d9a32146e58de50e9237ec46188cd118a216442787cb03a6103c15a81cb031a440457442b58eae0ad2207c7570eaa1c342a68b691706103c8c947338bfe1d5438e83530a9646a46c887331b391dc61db83af06aa0404398848904170f041de826904de082c87344898bd2176c28b84891b611cc62f685e90862445487346f183d6012c05085db07860ebc0f3852d052e09dc1de83110bd2145c3ac87570bda0f043988bf117e603ec14882690de236c23b7c29b0cf62d243128b428ec307f41e387590eae2eb45d783f30c4e441215ac2b50ebf2dec3128b668db336442778d9689131d5c24486d88e6743d46cb403f8e5200fa398ca1f01462c1a389c13f235a0512378c62716a51bbe3878b82897713bc6f344898eae12ec87d84888097186c02546ed878e0fba36cc4bb186a189c5b246c3840e17e48d787cc809718640254349820a15d2193c349064e1d540e683490e1e2fea025c04b0bfe1d5438f86ab86a61eec6c745c98eae17222a8c5510e8a212442c88cc8cff006410a45c98b9219ec14d467d878e443485445b9878e440c85443ff8eaa0ffc1938c1b0e1a30622c8c19d1561121e38a85f887ff1d542438c168097185c02543a1833a01fa15ac7590eae30e4637862b16f10a6e3ac87570b710756011859080970ebc1de831119f61d642f485db076e183c156827b06aa05940258101031e0624082851f0a5a07340ea81eb83d61aac6e541eb8cfe19f20eacb9f17e22c1c5f78389056a07ac2d781d505361f2c42c87f880970ebc1de831107420ffc025852d0a4e36c2355cdbf09e6350233fc4ef09ee351a25dc759097514b62968d8e80a301446d8444380a21d643ab84430e1e2d6c612862b1815110e3ac87570eaa110a33ecde509e2353a25dcb7321f630ca028c75700a22dac25d8629187d19ee3138629175517263aa8b4d16961c345a245b997662d1c3158ba88b6b17fc2d4c56f098d012e0ec8023009603722c8c10103b205122c7c10103b206622c2c3c72171149e3ac87570a4e43dc5ec862717b514b66dd82f91a7d149e3ac875716aa2d5c3128b5089eb4374110404b801a0f0c2f483bd0276012c0b144eb97e22d4c3138bf289cf2dbc5b8862516c512ee3ab8b6b170905863ab816109761b243638b9e89771d5c0b081cd0d962ec2253c02303b20342244c62516e9121e630870f18c5116e43285f8888731d45bf862b18750ffe2f685e908620f4e00d90fe86931d540e68bd10e1a2f52193c7170e2600fa191c5fb002e0f8a17ec64d016f07f488f4069837a02dc00287610f21019e034800700cd0b6e0f6810b06520542095c151082604ac3dc427586ea05fa123c2cd01f505865d08bb7175d01160228160845b128c16a80fc841f0de439d41cb892245d20e4c4990b2e17c20dcc7530cf906a625080fa8307) (ReplayFast.packedGroup 6 0x3e207bc1f901ed03f60fc80fc81f707e407d41b383ea06ca0f3c1f303cd078e0f981e282c707dc0b1415d83ee05720afc1f702bd16463aa873c8a5b1d5c38345278eae1c1225dc7570e0512263ab870083c307cc0f041e583e60792243c7550e75110e3aa8738881f1d5439b422d83f208b21ffc37522b50fbe45387e487870e942e9916310210f061d2881310210ef60ec80ca876f186423c802708150ebe075809a864f03ac06542b583fa436a023c3c7008d0ac62268294853742cc3e7404783fa011a111c34504fa09e20f5c2a5004a03420e9c43b031a03420e6c2a5004a08da029c35304f5014609d86d7027900fe02590ad007e014402590d680a3014402590ad1b1d01466d085ed00961d6433685db0cde0ab423e8051053636f4025803f0eb219b422b866f052e074c02988b110be07f411140538eae205c3ed83f3090e42a201fc04b215a363c02587590cda19bc14b8457007e36840258605220d00fe6d085ed00961d6433685db0cde0ab423e8051053600fc2fe82b509c6014c08285a880a736ec2f6804b0eb219b42ed866f055a11f4028829b064e0ad201fc3b70bc600fc2f6804b0eb219b42ed866f055a11f4028829b03d615bc21c810504e61ccc0cb403f8bda012c3ac866d0bb619bc156847d00a20a6c0f5856f0c021a346de875900960f1c0fe866f052e42b415a803f00a637ba01fc3af077a0c443ab8755007e07343638bf90e1a300a01fcdb30d9a00fc6db429b8eaa0d4c244872083d7014402590ad0eb219b422b866f052e07ac08083c705360ad43ba832705620fbc208911719650c9e2778dac85370a6c15a41eb8a5a07ac33e4051809642b40288d8e836f42dc1f7405180a2012c3ac866f052e19b422b8da1220e17f40258051036b18143004051809642b46c78da100961d6433790ad00a2435c336829708ae1d5c0db85fd0d1206d427186df05de16e420691a904f2178c2f4911521c106d602587590cda115c337829700a217b42ed82ad08fa178c85690d70f7615e421c91a904f22d7c0fe81d30eae17a433e83f305de205c40e86e31162213428c88390fc2087c1938ddf1be206d46b3432784721eec8d4827904860c9c00e9115222e04a402f4327995232640da8cb6836f012c3ab86dd0db60bbc271867c80a3012c8568d8f1b4236ec028804b215a1d6433787bb0bda19b42ed82ad08fa0ebc1de83110786463c2f183b7056a0f0419381b6878346a43dd87570eaa0f040e686c717a62c2c6018ab30e1e05a46ba43c1a3521d5c36686cb1aba2b7c6148169167d0c9e2fe85e30bb611348768439096e15e2158c1fd0562205a028c04b0bda1d6433685db0cde0ab423e8601215a0a5c3dd845700a246a413c83af077a0c441e1918f056a138c30685e30bb60f041db8295089a10e42bc81030e250ad61e381fd00961d64336845707e6205c6de82b19162217c111c5f90c9a36ca028c52d044636841d783bd062214b40e691a90f761d5c3aa8dbb00a21b1c27b8c030e1e354a111c22319ea364469d8d59078e0fcc03781bd103109064028792844707f433e8cff1ac2350403781bd226a088a10ec1fb0d85082e27b83f283a70f1c1e48dbe836b153c257404b8c32186c0254051875e0ef418887570bd2176c296851f039a2f3c3638bd2809701440e9804b0eae17a42ed83c1077a0ebc307861704d209bc188801105620ad410581b5020a1d7c398800d0a5a147c02081cd0cf608743638ddc843b2c1c0528a1e836b183c30b82b1056a082c1e08051077a09a41378011075e0c440e9804b0bfe17ec3ab87550bd2176c10e8731001a14b428f8041098e090435582790522082435d81b48483074c2f185db1b2a46742bd421d8c1e185c15882b504160ebc1de83110782014413481d3009602842ff85fb0eae1d542f485db076e040c296851f064e10dc21d86d909720d5435c827905222d7c0dacdbb0eae19ec0e683b70786178c0da821d0d8e090455843278bb6185c2f481d30206147c296860f05620ad410587590ce60ebc1de83110782014413485e31b2a46748d4857b04f20c9c6fd81cd00a2012c05085ff0bf61d5c3aa83c30bda178c2ed83c104e60a44104871f01f61aec2bd821d064e37c215ac051009602841e185db075e079c25d873084170f0402883bd04d209bc00883af06221d643ab83c30bd2176c1058731001a14b428f804500922fa45f38b0514c62f945eb81190c4a3522105c3af077a0c440e983c30bd2176c081852d0a3e057c5828a6317ca04641058d4e8563185c307805103a6012c05085ed0bd2176c1db83af08fa19ac36c827b06aa04142da87310a3d08761db83c30bc606d43ab821d0cf61ba436382b11ade1644671421d8d921b3459980a5145501a6037806884171d5c1058c570399082e36386cd17d1014630d805082c3007c87f40519b1e185c0288dba80a7361c2078df480a3183c6d8804b01420ebc0b08617077a0c440e9919d0c1e19ac3ab875507860edc0298051043a149c3648dbd1b5210dc3af8355231e09e42218b5f056a18a43778b6080a7012c05083af02c2185c1de83110c32183c3358757078617b42f485db0862004c1ff86f1001a147c29681e700a6082c0e686c717d219ee58580a514410ffe2f4804b01420ebc0b086190c1e17b421880130c2e0ef4188866b03a6)) (q (ReplayFast.packedGroup 6 0xf125a1c6170db51e6633786750f3208ca5a0c08300761b5c3c24b3f872217040c681e2967b42bc85983f10d9608821d7c0eb001e0ebc59dc09916670dd48c64b2981fe2c9e1638276964b14ec2934b218a6e12c428d4b078c1e1fba3aac33f0ea92c1613d827706d20b3414a4af186ee121a2a4c5490682058a54bc2d501fd18c68bc84870c621fbc2c84a5194a22d3c0858a9695df181c10941438852191a09fc13f0016050a574c56d08712b8e347913695c3165c2ce84c490c3027404c82cd01f900fe01f88608f7f00fc3df4565807e15920e4c03f0391049e01f812695bf00fc8c04add807e46122f8c03f22d10f1601f85f085d700fc1e242e985d60ec417443ed89de0fb256dc34504f52b265358b38958305ac5604ac780d61d9a561cba5174e1c345d14ab38d4e12b4558c83d11212abe3ca84ac951716ec1c5918a947f2a2c08b8a3e954b2a0c08c8a3a952b2b1c5938169181929f60828571032529e653e8af102e22bba53bc0eb00c122561a982788f671b6444a862f0f661b4227ac1fd09e929d6121821e94e72b945a9811914a529be20686ec8a2b14541884a6b984205a456c403f807e36a21d7c00f075d298e371866294b700b411a4a43852e09da519c1bb052e0342518c3c70ed128be00d9198945b433c10347f389c61fca514c01f0019289e2b784389443113421b42898d8e0a2250cc02d081128361488015042927ee00f8011049e019245dc011117527763498600918b005c22a48039006199a0e7c021039d230e11f821e9177093c10a48b985b20812025c23f0406444410f403f809600fa45bc7ad04e922d627783f28f731ee421d47598dd21b3a025c04b0eb211ac33648b3a2261bb2458c06f0ecd22be01084089157008400648a9a38619aa453c4330ae91e76035879c8f0f01ac3c348a58f9e42bc11048a3849e0e8e00f823283e30cd429340e783e219f433d8c2d05fe039c1d18150914316542bd489b80320f8a44cc02d046d223e1cb81e4911b1a4c2b881050989221e06880cb110b0b1c07f4883907a0fca440c4ef04e921fe29e816290ef13cc255487185f20882434c60f0c01219e2b881050fed21961d983b905cd218e0f180d090c30dbc16183c490bf1864203485b8e4a1c7c2cc881290b3336466b83c490ab1ba435148538032183441a82d307c6214624d9178909f150c0af484d89d61f7a420c61510811f9627987e4909313bc1f84843892a101a420c2510465201e403874690770cdc13748358032183434382d3059e0852419c26110570b7c5b64829893a091a413c4e3081120962718274904717ec2034821875609c23e4c42d0f91207623187da90331c9438e836d0b21205e007806490270dcc2c8479b866a12ea20fc463083e101a18cc4c5097e0024271879a862b0c641d483149023181420d83e2901f182426d83e6901b0cfc25d480b882a209433e48098ff21312402c5390a3d15962ac85650be1200e439885c900318241f147ffa19e1f2a3fec4db0ff7130c3fcc00907cd1fde34984c68fe7444c13a47f1899612aa3f7c68b0fdb180c30047eb8026018a3f3c02d0f851f9617c81228fc7004c20e83e48fb7105c20347cd8c26106c20347cb847a080a3e4c01322991f1e24883e28f87184c3e147c585f242a2398c7310cf91f0e20d84088f8310f426483e68f7f181400b914d07c614dc2ce85f08f7714ec25d47b98a960fca3dbc40d09920f923dac41107e11ece177823904691ec637486a48eeb1dd42fc47ada1e212aa3d5c2df049a2db23b8c60d0ee11e9624e80fc8f47169c1bc817e8f3f114c1f3479d81aa020a3cdc3e5081a0fc23ccc49505a645e23cbc24504051e5641e87d48f270abc119479186ee16423c5c2970cee19c23c4c4c907c11e1e06a90c50dbe020a0e8c68b03a11e0644a86d08efb18643b5477990ae2332389c7130aa11dde306801907cd1dd641e84aa8ee3006410c476fa1660fc23b5c68b22411d9620e802100c11d8601591d4825714cc095405983de01620f6c1ed2259037e2c680de85b714bc16d4045867a01120e7c013039d04d63a781348eaf07b462447558eae332237ac7510de91bce3a886f2835b07b40d641af83da06ba3a2c74d0e891d1e3a687468e831d343a047438e9a1d0a071c1f101c5080e0fd820287db0f1c1f643f1878e0fc2102c1fb040908060fd820081d307c4074415183de05420a6c1ef0299053e0f7814e8e5f1d3c3974005900a00123a5c8050f591cf6402878a8e7721343d54739909a1e9239bc84d0f111cce42687808c9f221c3274731910e20d2389c8870fed1c1e45388428e0b229c4114703914e2002380c87f111d1bc643f87be8ddf21fc3d146e3913221da36fc8990f0d1b6645888688daf22c43be46c3915e2232355c8af10cd193e438864e8bf3218c2fc45d390b6174a33ec8550ba519ee42985d28cd721442e945ed909e174a1d2c80f0749154640683a4800b1dac00244af8e9e16b438685870aa112ae1e484aa87e70f2425740e783e2039a110c1fd0441087e0fe821e84eb0f1c1f94091812209d20e5c5bf0395083e3aa820e848f07e412341a983f206a2097c017025d01560fb80548263006409840e583e203922f4c1fb232d178e015919a8bb70cdc8ca45b9802a448a2dac755227d16a619b914281ff07e407f40f983f2) (q (ReplayFast.packedGroup 6 0x1b7419f863704e10c0607a81fb03fa3f3c117861f005a3f6c0148f4b09c613c47ef86910dc909560fd81fd054e3f3a117c1fb03fa3f3c153822e84a718944e586c9135108be0fd8fe703fa3f3c07a85c91fb6094c5b788d1045e07ac13a881b0f5209540128029003e3b047a58e190c362d5413b823116ea0b2c1a782710cde3e54116863d037a23644a88035023d09560fd81fd1f9e03d412a41eb83f607f47e780f503d6007c12ac61b046d08be0fd8fe703fa3f3c07a85c91fb6094c11781eb04a9094e07a8b6f03f607f47e784e309ee13bc7a58fdf00521d220f5c1fb03fa3f3c5b7845703d63b04129894b014e186c338822d11b109560fd81fd1f9e03d42e48fdb04ea186c180422f803e09541174301902a1dec0fd81fd1f9e03d42e48fdb046e08c4014801f0472095c7a583011c311726310889886033f847818411007b052401e422b8dd22d6c31740f596de07ec0fe8fcf11a20bbc07a8025054a03445b0845706023f7c48685fb0bfe1854310861f04563f847ed8fe7065e0cd427782750b92206c37490e31fca12ac26486be921b24340fd80f503fa3f3c01282a511a208cc1988b76921b07ec0fe8fcf121a03d2180c1fb11a207f47e780f5054a2df446881fb03fa3f3c07a82a5004a0c04184861f06062e6a180c1fb1fb623440fe8fcf01ea2dbc152802516c23f9c180822b04662ddc486c38d00ad08ae115827707462db416682ea86032dbc0fd81fd1f9e03d4152802501a2115c1778331065e0c0419a82331e9617ec2ff861509ee3f842e486e91fca136c35f4307854a009430d8b8300ad03d60fd81fd1f9e234407a8f4b00520c1c18082a71739238630a87ee874709ec1b4827681eb2e940fd8b7f1fb63b045b781fd1f9e234407a895709ee3f9c184861f06062384175829d04ee2ddc166828d0746236473380d51c3123b614e82cf04ed23865b781fb1fb6255c2788fdf03fa3f3c4708f9511da0da4478c2a704ed23b65b781fb04f20a4c1ba8e671256067478148e196de04141a5c34b04b323840c840f583f62dfc7ed8ec1037a3e5412980f504b23f72470c37504f109660fd834b16de09e41ba81950a9615bc5b18fde84a707ec76081fd1f9e115c05280af1fba0a9c30d8671086e238424d825881eb07ec76081bd1f2a04545d28b7f1fb60bbc0fe8fcf11a223c44c784f109ee3f7c7f381050d22130c184861f0606131c2ca82eb0ace03d414e890d0a8644ec12983a281eb234414b80a30db615041e280f5092a19ba07ac91d11da03d489d498f84ea2d2409048f183f63b045d281fd1f9e04644ef898f052e028c478849704b22e9c4f74259845a0b548bc861b04b12e9e14b81fb03fa3f3c33b861b0cdd263e0fd8ba503fa3f3c153898e974b07ec0fe8fcf054e07ec5bf8fdb09c62e9413a881b0f520bbc0fe8fcf11a2186c337827b04ee0e341b482cf05d60cc418083a31e96386409081491e05096612c83a2974b07ec0fe8fcf1743115c5cfc2a70c3619d25cec61b17372ddc1194b998a7207225cbc2a704652e4e1538052971f11d42054b8d869a09e25c3c36b030e46325c2c44b08320f125bec621005a2df25c1c233170309dc1c6833116e92dfe0fd81fd1f9e00b431088d1054e2df6119833104f60e345bbcb7704f52dee2e281e696df07ec46881fd1f9e2dbc5bcc2a70c362dcc5aa839103ce09dc014823704660c045ba4b738b8e19d25b7c1fb11a207f47e78b6f16e52dde13b8b7585960da41754b7383f607f47e782a5004a2dc630d823296df0a9430d805704ee07341b4839105960cc41754b6d845e2d7e1c6827a92030a2c13b48d183fa07d40f981f91b162d7c2dc8905199e328446880d519f223560128b6091a323540fe8d8b16be24146508d1b03f207dc46881491a7a00a40808019001923560fe8d8b16be241465081f503f216e46678d1b1ab624040ce8b6911aa035467c4b6b87ea11f2482c1f903ee007c4824b659aae067468b490580222daa480c1f903ea0094014801f120233b46868d351982324c0ce80d511a924060fc81f71202344464b8cf1198a052406a88d0920307d40fb89051972322c674819d02922402482c1f303ea06f44958905190e0674647490583e607dc0de890516ca052465e4b6b849e017a5b4c1f903e62d825b2c1f903e606f406a88d896c30a9406447ff83f207d43ff8cf900d636940978cce8fff07e40f981f50ffe032406780dd16c2002c01384571a7a16e46cf8ccf00da356c6d281930a9615bc5b18daa8fff07e40f981f504e62d94065800b03221ffc6ad85b916cf01b46674b6584e607e40f981f508ae1ffc2dc8ccf00da356c6d28191032a15bc23681010a9636ac6cf8d3d16c713c45ca4b6184fa07e40f980cf08ae2d823ffc27d1af607e40f98b6308ae07ac06780cb1b160a5c00d8ca10fb308f410f87ff0fb12d8e13e8d7b03f207dc5b08297054a362c5b187cf216642bc10f88c3047208f46d78ca100ce103421186ed1b3d2d8e13e8d8b03f207dc1018239047e08f46d78ca1085a019a5b0cd7b077607e40f983bf01920374013801b004a34f46cf8ca104ce362c11e8b610f9e1f2a5b0c1f303ee42cc85782750442046c08e8a4496bf07ec6bd4b5ba22621b25abc621080d2d56153827a969b17140f04b4b824609d45a4c74b103d2d1e29b8b458b86) (ReplayFast.packedGroup 6 0x33125c1ccb900da33c256dc29715b52dfe30d82a70ce12dbe30c840296cf183c0da4b618c2644925afc4ef09e235325abc1f903ea04bc5ab4b5b83e607dc0148101061a04ea5abcb511563333c530c06b19f128765308da516ae28740358b5115612d5e5308b6696a307e40f982ad08e6033a5a4c1f903e62bbe013846d01952ac6680856f19e129866d281f903ea04ba50ec3bb076a0efc1d688590ade3312501c2ad0ffe09da4fdc2ad019110fe0f981f7020610fa4fcc2ad04f527ce30b86910c0127be394880293bf0bfc1bd49db86ca1cba3f6c6150fd9275630186f70c8d27460fc81f716a229840198a1c90f7125c43d49cf866e0cbc11a43018bf6097c175828f0601272e2a783f2936f108c01084069363017c03284a1048d26be509811714051486160848f0371147629085d70a3926b629c8516934b153c2564323889a0c8a4cbc53f0a6e10224c8c59b0af1210e23684368d0f1a1c4219178931f187c8a249898a7612224b8c77b0075255e27884aa8d47128407e40f5846a0e4c197803e8003000415380f483d7007c00886a306720ccc0f5821692330a4413c46a380be06a44fd40f581ea09ea321c599090d03d600082a70c862464003800101ea093435180f50002093419789258c1a085a48cc0f50002190c1268b708c87190c13b47998c361e62321c00101ea2344147828b05d60e3435180010c3603d432188530cdd243624386c08d47186c1184643800203d4468860704a2185448c8643121a2474351827711fb0a2c47e46a3853a09cc351491d84f209ec147828b05460baa48cc0f50002234447686a311fa2d52486c61504a2181c19d8335121a085a47ec28f0c2a09443038273108208c4003838d042e0cbc17546a384a2181c13b8279123a2bbc151832f0d450a66148829890fb125443e48e7866a0baa454c60701c10e0e305838290fb19a4480917885330a6413b47498b461d2243dc2c7017e03ea43cc689226d1dbe8bc866e800303d446882fb0516183400c828f0ede216c00048758a8a1504098485b87262d7a3b7c0f511a20bac3b78217065e00023fac7210f0b1c9434585908edf0cc400042fb8032183417d474995e22264243473f8d9a10da39ec66d0e2719d4164c2c922f11c0e2de83c50a7214dc09846cf824e170c098853707891b3600c860d13951b267ac81011f391aa621b843b080e102c179c5bd17310a661558279002a0a4450682f305320862351c36705d519e61a987208bef22a439745f5800e0bee13c8277042a08640d3836705f50a661b3829886831864338431d86a6065a17dc38f05330b1417542538b4a05fa000c74901ea234412982a105560bac0008019034f086419b821481bf004412f8214800307f407a8253054223443a482ab05d60bcc73580010bea09f41399005053200c412f831b05ae0cec19c82df1e1a401c18e82fb0682199c43d88790e6e1c0404286a30d4e069c0ce80df123216d4492434183fa401c16b90050e4e1ca4805872110b61a3c349854b0bfe402480086430996400c2568ab10f610bee4ef82fa863b07f480282a10cee19a417d85f701a6019c2168686853307f407a900504fa094c15088d10e920aac17582f31cd60ab476482971c3a03dc06a88e711fa0d0418e8677053217de00085f501060e06332873d10f90d06000845713be02d404187830f190c7600081fd0cda0bec30786190c2e020c8018ffd20121e1420886cd0edd0c6e008825f042d0bee0fe829885e70a4400a8a0d066e086214cc43d086e3ffa129c98f03fa03d413b9005052239ac145827d04f61d2446880010bea094c33a866f13be19dc24a866522f221d443d887921661cdc380808301a63ffc239846b0c023b247fe80d50dda3874206801104c6191c03382170dce1aa41a082d7200e0bac35183510e52402a129c1fd200a09f42ff860f0c32185c8018ffd2012255c33989df06360a64129846f02590a662fa89b10cca27e436690fd10e9094e0fe90091ffa401413e80f50cf20bcc4cb89b707020a643fa870304a6045417d831f063a25c410489a484a707f48048ffd0bee3d6427b820b13e6206c28f84eb0a72094c36742f383fa40147358d891b1a00042fb85f50d923d6410588150f0621cc042866706ca1c9c7ff84330e3a402c386873f132226bc14c82f30e251b2624881fd200a39ac36484e309de400408184c715c245ba364c0f5000207f42fa8275102a1e0c43980830cce1c9c7ff847308663b2438e80d5201638743868011003a2e54006810320010c6e0fe898913a226b44ed83810cf21b24366829913aa273c3fa853b0b862c94381851f0636045417d49df81ea23440fe843d1ffe00644e5c89b08e62b7c21c498f88ae03d413b828b131e19ca4d4c00b00461fdc26285370a3d263e22b867512af03d4307868722f2126c44d4951805a2d5a495c011049e24aa157c0250c360abc11b494b8b3a0f12495c21506de085a48ec2510c2a0854486c00704692366016840a91330db413c474981ea0a3c3068019060308bc10c4255854e0e8a117c36704f107ae2fd823481eb07ec0fe8fcf01ea08bc30f91b903f63f740fd81fd1f9e095407a822f0c3e08c413b83a3059607ac2a582b1087107ae07a81fb03fa3f3c117861f04aa08c413b82cb005a3f6c0f58301003e2e547ef86910c02)))) (q (q (ReplayFast.packedGroup 6 0x17941ae8365178216a4535428983ee29b40fa8abb03f228940f98b190bd607a41d291731902470c0c18c090eaa039c60a858d0a5e042c1e181c10299060e64080870a6606ba073c6970d5a29ac2c9872e81b707e451282bd05822d745648c1c81af038c0fc81f303d207d4073837d02d20d5c50a80d70b9617442e7852f0a6614d45978b23166e036c0c0818305120f0415e82c115da092459a42898bd607cc194832515da2bfc3598754830717ac1dd81f3119e23043a286c509761a5c35686b681b707cc0fa82fe81af07cc1be816901c607d406b8aed0302039c19481f903e605a450a82bd00660d5c0f4874d06fe1d0c1e083a5033a233c04380e90b9a1d1a06bc1f306fa05a40fc8a1501ce038c0f481f5076a179406d80d7073a0c84196832516122cdc57f8ac9166a123c0c081830d8a1b5459885b30e8a233442b82890b531abc2c8418383e605a40fc8a1506ae17ac1dd81830a4e1e6c1448b390c461a5c39788bd17fa148206bc1f303ea035c17fc37f0301035e1be816901b607e40f98a1501c607a40fa83b50bca035c15982c115ee2cd4124866916462cac0c087f5091a16dc243874705121de206bc37d02d2036c0fc81f3142a0d5c07380e30bd607a41e0837b074a230417f8087035e2c8c06b8aff0b522cdc3aa86970d5e0a2435bc72f167116a61be816903e6035c57f80e703f228540f480db06ae0dec17f83a5010e06bc5918249166a0f0442288c1076a17942d485910d2e1adc597858d09a5035e0f4837d02d2036c1ab837b05fe039c08480d702a1134e08584d28b530df41ab816901c607cc0fa8289167204d4397869b0cb61a5c57f85a914f109262f783bf0c7a45e20d7c035091a05b60a8819d01d1036e0f987530ea22cd45648b3681af07cc1be816903f2285407383b50bde17941df80351646035c3a9874f166a18c459c40d786fa07cc0b4895911a2039c0fc8a1502da001441f8035164604241ab81e903ea0f041bd83a5108a0bfc124814d01b62a5406b83cb165d035e06d88d103f207cc2f785e50b1a035c0d780710f0e11546748aef099e347c27883f28e8700cc15e89df02a10df60fa837d15b217941da8785090d1cae345872486fb07cc0fa8a8d06fa039c39383590e862b5c19685350e421d3c0fa81f9141607cc54680e303d217bc1df8df7030216ec395862322f22b5416088068e5707cc0fa8a8d0b761d3c0fc8a0b03d228f456a82c1091e0f041e188ad0e561bd251ec1f303ea2a342dd874f03f2282c0f4874711922334467915f07821bd4159872b1552215c334848515951d0e1ac874f0e4e07cc0fa8a8d06fa07e450580e701c617ac1dd81e90bde0efc3908181147a45e4293852d15aa1b1434b82c10e86231c46791c307821cbc192858b155a1acc5674a3d81c637dc0fa81f9141607cc5468a3d15aa196c5518a41196a00d40198ac50c7e2a72520ca41085a07e41da83bf03ee019c030826316b1290600d801d1a1606f46a84a3d83ea07e450581f7159218e454e89bb80ce00cc65a488b83f207cc50882c116351c5e0f981f5163a05ac55f470b83e607d4560467d83e607d40fb8a3d02d6292a31dc0e5033a0532144c1690b262ce2073c1f303ea07dc52781691481038e2f283b50e12121c0fc81f303d207d42f783bf03ee06043a6871717f22c645128c21157629b42dd859305120b0415e82b3183a2d7456191790c7618f43348c1f1812304429a8035091a029433e80e7185a0674071428983ea2aec2f283b50e12121c610859306ca07cc58c85bb071607dc53681f9144a1d340f485ef077e2f441d283c1119e22b489786c5111630748bc86230512307c31c8c09091a14cc1e1428983ea2aec2f283b50e12121c61085930e1607cc58c85bb03ee29b40fc8a2513761d3446881e90d8e14d460b88570dea1234242872918120a2460883f51b85222e0f483c1111607dc53681f9144a17ac1dd848f0a420f0c31185350a4e307a5e8c1f3163216ec1c581f714da07e4512874d0bd60eec0f4832906420cb41928b5d17a2307c5e08ac9183a123c5fd852717be1b1436a8c15225e305c292877897f7188c31f81b9181222242998856959317bc1df863b22f1154661685508e2f07cc0fa87170e1e2b225fcc1f303ea1c34560cac1163d2fde0fc81f5076a0efc14a801701311ac6358852c97eb113400b8a210872210c56f83e297e313bc3f84bef97ae207c3764beb85860a525f4c59b16652f9e2de851897cb1ef40bc4be38b8a078a40bc0fb102e03f25f0c09504a52f7e19d86b30a592f7616680fe97b701bc00244df89ba137c1e24bd9a3420bcc42f4bd783fa00125eac4090926102a5e9c1fb0bd20b642fc86570d4d0b8e1b782e2979f091c24b84a30ce52f363478724979710e4248843a9787004c1f04bbf8b2e11525dcc6d90f9d22be20e88ae855300248cf429f85520a7c175479f802e1e7a5dbc44d08691b3621986cc976b10641f24b4789221a4c57086930fee2d1c2624bb389aa45325d8c6ef0fa52ebe00790ba975b18440da4bab879243925d4c02701952e9e156805296af184c20d86050c8928765ab85e50bba287425285770aea1ffc44a4ba5a1fa20e25cec281040512a613a90f109512e6e0fc81f311a92e662358d9e8a2b0eec0f983ad03ee00ac09d851502792e0e5c1806b00de) (ReplayFast.packedGroup 6 0x9b41dc826a86b310a45d94307820642c2157c307055d0cb62de8b20865307cc5bc43258d1e44ca17fc68f16850bb630c841e808b07dc02241358b2604d20c1c02903050b6e1ba8be0858315045ef42bd805610fa159c62111b10a2630989b68497188450c424989462a5a107c5a315e10826306889a8123168404841ed8b4e083a0f4cb3d0c5d071e42484ef0f59071619e815e83870ddc2cf8486838317842f3849307c60f8430484e0837311340d7c12f030a10e20d2c4db098600241f241a38afe17542be41a189962eaa0cfc4f707e1060e30f830d046d060629886250de505d62fd844707c605c6249843682db434c3d0875a829b1b0c35340e983e607dc00380090279039e37487b281c7187c30040db8d22142c26340d788e610ea044c6030dee1902043c64d13dd016602c81f303ea06546ad40598bd60eec0fc81f303d207d41da85e503ee038c02c808702ea05c451a8a0501122a3c3a982c1091e035c0c0819f06fe121c3a38a93118e232c8aa858706b2470c5fe85ed0e5e06e429a86970c4614b454840d783ea01640f980e8811301640f981f501d20164043817502e2036c06b81f303ea17bc1df9179029a2a4c1ac85870e9e188c0fc8a0503ee28d407181e910ae19ec45f87e90e0a1cbc0448a87006a1052044c69703e607d42f783bf22f20534549862303f228140fb8a3507760ed40c18249152229ec34d8033057a022455a8a8081b707cc0fb81f5146a14cc29a8a8703062a4206bc08703e601640ba817103ea17bc1df9179029a2a4c1ac874f03f228140fb8a3501c607a42e68485091a2a2454386690306060453f8a9106fe0acc1968806810f016407181f903e607a40fa83b50bde17941df867d01ae2a1450880e7010e1c5c19680db0b9a123c242848d16362c4c58786690c620604579870b07120acc1b2880681b7016433e80870e2e14d419680e703e607d406b8a850b1207e450880e303d206042d688570ba6233432591b502da1d1c1cf81af01b62c3c019824915cd05b602c867d010e1c5c29a81e903e607d406b8a850b12039c0c085ad10ae222445f88cd03f2284407183b50bca2c6c290819f0e8e1d04243839b0dd21cbc38540dba36a192c0b6408781ce07cc06b805903ea068404380db01d316b40c0408783e6035c0fa8a8500b219f42f583bb0a5e14a42998b15162e2c3c0c081831116068c04385270a5a2f7c36a86ad15f62c0c385835f02120c941c281ec810f060c44581f3163606840fc8a110c4618fc573803301d2021c44481b8834707cc0fc8a1103ea2a1403c83cb1621060e2f783bf030506860f981f9142217bc1df848f091a2c6c58781838c7245e206dc05903e607d406b8a850b1207e4508867d03d217bc1df88570cd6174c45f87e92256456432591b501b62c6c8bc8ac90c722b9c58782bd065206ba06dc05903e607d406b8a850b1207e4508867d01c617ac1dd83b50bca19dc16080db0d2e164429684bb0e16188c30881350cb2196c5888a7903062c540d08afb064a06bc1e58b0e834307cc0fc8a1107760ed40d0807101d200cc176820915cd06861da83bf052a181c10483cb0c89060e0f981f9142207d454283b5077e042c34f875715f601c414a81ff04122b9c01983290495036e0f981f5150a0ed42f289db163e164435684d31629035e0fc81f500b205ac50480db157a123c16081f303021d3406b85af0cfa038c2f583bb03d20ed42f28747119623345fe81b90c46067c243870b0b0e215c29a8717030614b20cfc3b50bca1fd20c1c697118e470c46681e903ea161c397885706be14bc55586b31571036e0f981f503021d3406b81f900b205ac50485af0cfa038c2f783bf03ee45e4311814d0e8e1c2c39088c9119a233c2c38df722be036c38b8ac90c7226ec54c40db83f207d450481e9065a14d437a88570e5a12141e08ab7056619a455340d783ea07cc1be405983e607d406b8b1906fa07d406b8abb03e62c642f783bf00b230748bc814d14d60d942c981f714da036c60f8535065a039c0fc8a2501c607a40c085bb0e8e23344678857078212141598c110cd22e8a0a6c3b50bca121c583859080b307dc06b8a6d01b6307c29a832d01ce07d455d81f9144a07cc58c83bb03d20ed42f283bf0582123c02c8a6b090e1644345838b029a0d741b0819f03462f045c891890d6a00c40198b5d0412176c8a08270829b060c24782c107860e940d081a5010e320407281bd0299060e160818280b30b0429a832d06ca01640c1c1c7038a07041d28087190218ea02cc3650b26123c1608535065a0f0c2e981c3037e192c072819d00b1036e07380d703ee29b40fa8abb03f228940f98b1901c617ac1dd81e9076a179417f80db06520c945ae8bc1159230740c0848f0b76060c2c884bb0eaa29ac3628c090b2614cc545418383ee29b40fa8abb03e62c640f486970d661abc60a8a6b0b1a14bc2fb40e783e607d43a6818081b7035c1c582ff01b607dc53681f5157607e451281f31632038c2f583bb03d20ed42f283bf074a45cc1bd80871902060c8e183ef18120a245ae803305b6305407385910a5a29ac31186390b2604d41258c1d03fe123c32d80e9172201c414a428981ae0e2c17f80db03f228940718ac90512123c60e438b83e62c640fa837d8716060217fc1f501ae2aec0f98b19076a)) (q (ReplayFast.packedGroup 6 0x7042a58457119e18243f9819b20c200043a0864d172a13bc30286090892416c83390690b92401a0e6c00b039922c61e388b0943317ec4edc473055a19d20b7c11302de1d9a480c76714151fce7908a21064211340d783e9013a02841d780f108ae10e42a58b9509de138c0008741119e19343f98f091e160c2e18583248fe711340d780f11442129400481c10c0a112478f8f0d0fe6172479247f38c9a3c9a2e4d1790bf61c4c22b866f052e0aac46185210fe61f82190c9db0c1a182422685c906423d440cd8f8e8643276c30686090c0a11342e48a190872152c510845707d202745ca84ef094a233c1e38449144a132c0cd84ad0642438c0fe90d11202041a512c54b0c1218341e38f611ea607f43a08a0b0ece19340378f910ae63d1250ccf4f03363e2a50ac64d142300042fc4a0b847e1f543f08a09840615fc4614a05934a23224f7c29700a5277e2658bd2835b0d840d649db8b923bea3a0c3c7001244745d590b309921d023c9c3250dba14ec3c944498bf6002c22482a7046f08dc1988232937713c4889883d0b6622223d6c00b08e61eb421d49b78f521e9c40d88390b6d26a63028f8a934b0f1c5ed495988ae2132480c1010ae63d443268f5691cf04047d948d98a9e19345d543219e9234dc7aa85fb001611241538303046d0c2e185852082a304548a5411f823e048c190815091a30014464c81f107e16da3d9c7b31f2922fe1a98724902f17ec39e420189e208043dc4147828e04420e6cb690bf60a940e6826d1702015a3d9c1011e951eb64fc82ad167e03423c4c233046e0cc413847439fc2090c7e7409d850602723a0ca6f07c11996004878889531d0c332409d8c120272246c24508221d0204ec09d089a0ebe0048439086e06bc24b80fd10c20ecc0c287ac843b2d8c7594201a1e20fca0d7c009035e057e04d809906ea057a0c5c6e30cc102761d7809d01d606bc0c580d683730b6426588be8317002c219818b019502761d78105020212a42c987b30016002451081b9089a07040fc80f10872152c2df8573030a157c1e2809d085609f41f084c90a86205c11c82010faa20f4256848d04390ebe1d788c91d863ba467e8ea7089a17b40cd8ee29193232422688cf1daa17b6510844d087216fc00485ec919f00245fb87508bdb155c25c85ed078a23362158bc291930f1c00484a5075e3b042c988c91442113422b81c11d5610e42a585bf119a0f842e884e10a8215e429b82ff21ea3ab2466c5bf089a33a4004842b078a2b742ae809d118e3aba465c4ad17562acc41b8657145923261d78ec1089a066c76d48c784fa226e326821c875f113407580090872226c1d745d3848a0e142e948c18f2a22e245fc111176222e2456c7d71171211629e815c838b21142ea85d7075e0f34075800b00120d7c0e2806282b7056c02f474f8e9e22e2450c23f048a388a44dc59b0131211600588448e2717ec38991a491171044122803c911313c413a419b899610e42a584ad106e1e84867800905b2066a42bc5e904fa0ab413b484d89e22e944ab484581d643243fec7fd0195201e2a580d68ffb0e5c0f147e988e628822e4c4f11442113422b85c908711ee627883f08f670f1c1e48ee289533b1c7628ec31d423ac422684f1099612a20afd18d012a057a3d6d18d011a057e2cd843882b7056c0af854700c51e962ea85df0a311e6e04b809b0b4a46323c9c51917ce1e162e1843a8ef316fc45047758a1a10223abc415078a117421b475588d210523a9c0970f4a02723a8c1f503f2025a3a7c7330fa91d1e12b8230845f0dbc11747198e521c623a2c2070cce1d0e37187d08e830814397c29b0dd91b762fe85fb0db91cb640f83f08893002c2fd8255054e0a3411b827b071a0baa20ac449082917b62248437092e17b238bcb3301351c2e2fe85fb09f2265c2614705858a09c237ac43b17962d1236ac5fb03ce0e5c33a46b797762be408c8a5c8d6b17040f046b38d662bf408b8a5e8d67047408d8a468d5f02641ba809a8d5b0e5c0f3467d858e03f22c9c5931db519ee11c82ef046119ae2cc840e8c971c043524645854e0dea31dc5e90c7309f4478463788d610ec5ec843683070a9c0c14503805217f42fd830d064a08d436e85030c6e18c619f852c8bef07ec22d87d7047a1f2c2bf80b68bdb2cec04d45db8aba10e22e9c7d5040917462ca859d0871173e11f85cd85f2088442682dc8b97117c22484368b93152c5ca439986a20e622ddd113107a16de13a85b388ae1ee22d6c277052e087a2d4c00f21cd164e16c8ea4895310e421b854b08ae12a22c3c23d0f96087c2bfc27d148515f62b68ae9168e10ea29ac595078914a637382fe8a430c9421f88e705fd134e010842308111346015840889770dfc22d448f9dd61934773448d9df2193477a44859dbe193476c443f85262e3220fc2970ce9105622783c487df15e402c43c385e610ea1d2c5d70af10e7e41f89a4873b152c21e84388337044c2f4819b09a10a3614682a104ed0e6e2cc879086030044180438b87921dd20f7c027135104ae0f7812a83d7093c0f54389882e2e121c2c1fb0ecd070624881c0834b1a340d2437f878e2f5a151c2a316d90df65ee8b2886f72df42e441438c0a050a1b2c29d12010d7e0078a7686bb18243fe420b878e082a044c611011109b6012879284d7) (q (ReplayFast.packedGroup 6 0x451841519eda040c828406980d205448234207899612b20a8c15100d23f720b7c6091fc905460a8816f00d2078e7b48103208505be304815100d2078c10381fb078e05bc824420780d23c6a0f1c06903bf3da40e6c1011f55071619a852c835f0e440f1419b8bfa077a0a8c6090c0a0c2c46c8069208a3c6c2fc80690616054482186090c0a23646d2904503f61934826819b038a3ffc0d78ed2838b01a478d811503f607347ff823f040e282c45c806d0e661f3c73d888b215e38bc461829704f60d440e245f983f601a41e385f910ba22c48678ed3117208fc3b948d980d241220a8c1510617182403483c720921cdc1858f1a8b93172408281031e85231e78e81031df51ff60808fae875f041477e430b875e20f4185479385b23c6a39bc73720851dce0e68ffe8e6f04147d541c5820a002c0e280eb1376032235ac35104f511262fe881882a305940a841df8d6a077c392419b8892066a391c6090c0a425a2f6d08b020a3f0a103c3c7120104461e390b70f71027639b87d480d302741038111020a01a4403806d0c1a3e52034c60d0222081c1e38f03013a201c0828f95033a040c7a5800100d2286476041118c1a0442045c7fd019901a60de876301161bc41a2817904f6152c0344111840e04447ef4589a0b2180c83042078b1217b40818207020a3d0c0368efb03f60f1c3b387d50e4613a47b647238bda040c10386091edd17b62c48111040e172403681fb078e1dcc3b388e68b933dac0808fac8b13081c088809d0aab39f40818e5c840f081c0fd83c7013a044408a85890e4604142aa85ed00da1d6c867876714161e4c790900505b207342e48ed88f2707fc27487928bdb07ec0ff800b1dfa3ec416c828109d242fc3e7806b215e17b44ef8eb88aab1c8c08283c70222081c2c4809d0c1215547d9472383f60f1c103809d022216243b987231f5a01b43b38a0b118e07ec036875b219e0b6427485c9203a073477a48c7878e027408882070b121dcc39181fb1f5a01b43b38a0b03fe066c788472383f607fc463905108721c8c140843d010e415a3b9c1110c12414a2c4c1fb0c1218143b981051f5e3c7c82d858920b11dce302904e8b130b644d44207822a07ec0ff8111013a0f1c005820711b226dc3b98e5705b217247278589047e22e43e790af13bf230c14b827707462c1414a80c9019a0eac4ddc5c703c526de3028e7e904b115c41249a980da0a0485f48e78faa3c74274905091b33984103c1051cf904460888001040e18343048f030f663f947f184cb11b23fa404e8807040e18343d9806d0c123f9478184cb00020f1c2fe8005107e12b42a588cb8872226e2258818900f183473341118c0a04423b9c6091d050446103809d0ee6239c04e82070c121dcc4d483c7099605b41e3809d040e1dcc30489a905b2226c2658001022201ac7d88eb9100e232a44dc1ff02023db4391828111363dca088c09d040e18243b989a905b200041e3875b0ece00143b487a10d860c2c41f81111f6126a6388905b0aab01b40ff8001078e1d9c505855491cf07fc00083c71df63c7c0808efd00da1d9c505879383363c323b9c60900020f1c72e8e811d06040472b8e6102df0b6418584cb11961ce40b742078c0a081a185c8910faa277a103c2070c1a0f1c00089bb0bf213c408a84a5013a0fa47f1864d1fd2066c50c830b1f9e3b047ca81bd136e048c3f282ef0f263f9a103c3c7000226ec2fc89a90c1213c4502800111ce07fc4dd809d040e282c5164207878e00044dd85f90faa02741038f2120c2132c2f4884d04fa115c3b98278840f07fc140864d0406081c512823f05b21552473c4f1078e239a516c19b1f3928961858f26940b000482c864d20be28641858ed7140a3eba4d4c0010c1213c408a84a5013a0fa41e38e7f1d0618347338e8113761f842fc864d1d0e066c735823f0442173417787931d09239e03688d08e4717f444a835300a615cc5f583770e45233e16c906082db01b40fd82d902d91e667d881011ed91c464738f6e8bdb3e740e68eb88b1339ac0e68e4e8aab066c80344e9850217a20d4c05f035201920cdc5fb0016066a0e9c9f9055a11cc0e9448d859e45e21d7c4cb12ad053e1538798822304041d785ed099612b4255811102261a9c352854b09ca13a42c487110dd610ec2aa8457109612348da814e8bdb18247c7864d06163e421d7c6050c1204047c489a90616132c35387291f19066e153825504ee08cc1658294813b183422688cf013a02840cd81050bda0eba0cdc19b0c1a3f7c306844d119e181404e84490336289482781fb035e4002512c19b089a10e4304860d078e414c7d688c78ae6063c78e8fdf20a2415c13c82d9118d02761f4844d013922fe2b6843a80d310ec14b845700d117262e4806f037a115c86290bf08761ef413e854b04f20d140be48a58fc242a2058c78f01611fce2b9843a8b9301bc2e44741847a199645282048b9342fc2bf8068864301bc3b4430b8bfa09062b988be835f22c4505419b8c1a0c8425283e900121814510844d0382115c21c809d035e152c05080d3075e03c48bc819b0b9209047f1854b172a13bc27180010e82233c080864d0bf60c2c03780b5052e19ba2e4c81f107e1bb4256840d0cc90c2e7cd830b1f31066e22681af07d2027405083af01e2288421c84a50012) (ReplayFast.packedGroup 6 0x10ec21b8a1d087a04bc66780d5041a040468d875b1ab61e0c0ce8080841b369421b802b001a14541e7895080bf36941068277052e00742f585dd03f207cc0fa81f7025e1d940098ccf1b3e003402f8101020608e46ad83ef00da24146c5898f044a2a7a482c3c71672087a106c01d03f207dc5a38d7b00222414006805f0202040c10683ef0eca2b8c58f4b479b4a0ed41df81ff05620a540fc81f5001e026220fc617083d2d166af8b439a3e06746694b3b96762bc46cc4b3b847a090c6be4b398ece1f82550c3c9154122963b388a4966f42cc57b4aa1962e0fca54fc517027d28e654f8a39021a2a8259ac17b0f7a2bea598c1f303ea0ed41d68693097a2cc402c4b3383e607d40c94b3183260d52597c3c70e592c6e58d813e965b07cc0fa83b5075a287402c8193098a1a4c1aa4b2b8bde12c48a683e507c210cc40b4b2987b21312592ca1d0ecd185630a81b48fbb02d43ee821e957b2d6c1f7898f83e607dc1868abd00d2263a591cae307dd2c863048878963f17ac2ee83bb03e60eb40fb8517062204fa58ec615230d2c6e188802902792c6620d914c962f26dc41f43ef8bba0fba396c9b70e592c5627884f71bc52c4e17c8db8962307e40f984791751294616c824514a12c3e2ee81f303ea17940c9819106a615d2563c3c91ba90ac61da83bf056100060008ac6856f000415b41b7800206da002c001000905ce00081728977000425d46ff80021bfa581c00117b52bfe00090be9163000445849a580022692088c00102212a060008a80834300040d040878002021a401c00110051da6000876895fb00045d5475d80021d723adc0010eb52bee00090c48ec700043b1445b8002116a57cc00121a12bde000911c8b0b00042c24787800233cc3c38cca82fb00040be4af38d1e1c72578c245048635da577c0010f0d1d9e000876695db152c1a28058854b181c1524ae7859609ba02ac33d00a92b662a1815c95af16742704ad58c0a191a560c8750a4d096e306801904b62b040334acf8a8604fa566c019124a2dd410c486b8e0221aa1cac2d101fd05061ca814103c1200640084e087d7007c1f54185830a0032565c68d0d812b263068214811b127404685a508a92b162d3859084b306cc0bf836b04b12b0e145825b04292b06166821489b30dc40bf436389b22a9a15bc3c90ecd0a1626588b90bd2434c08986a7056e0d8c142915702691ade09b800c8d671acc35b46a985561aa255fc61b11da19ba55ec0290275249600c8924952317445484abb8b2e10cc2bd43a58b2a0e942704169899605a255cc597086d2ade33a8673156b183c8bc4ab38bbe147a4ddc0c913760332556c5a123192aae1d9918c95531a3400584c3000e18245444aa78d1a1312551c54509112a7634586c10d72151419d85269533026424b80bb10c12a5e17f8ae3064a0cd4302852c952b1a3426d84c2952717fc21c84c5098e1674548c5370de906de20881b6951b165429b85bd07892a2654483e495170bcc225812708752a261f382f309892a162df83c492970f941f18537129517e622683e2870718741c144a189422f72049c09304a507ee0fd85f88603096c18042a3803e0a8a540c3c70ecd290e1e38bee83df1a4c0f74235803e08d2210c613084107ae1dc81ea8c07180c5214a7f8c3646e20d2c60903490d7e00d835e8ecb004c3b2435d8d1a0d72269c61309a50abe5cd82ae94f3003c075801b00c529de4488bd294df0a9c5b8492b88de10ea45bc67510fb21f433746a985420baa343c2d30d0d0dee23591a0831300541bd40f58c0e03d202bc02d03110096012861500ad0a961318011042d09b601386a882d3304c56681691659095e22b88b680af2da4152805704da09dc1a8825716e90a8e4958905049e22ec14582a2871700041c548d180022342536cf6502023e9a535c6e70c8d297e7d481011ecd2976326903a85470a8c17540058e961db40024a4b881a1ee2523c4ef095503d630a80f494871a2437b86b88e33193438c40e38d12038a520d0af219e240251ec4f30b9905ce0b98766946b01ac73d473b85a203f20b9c4f30e7620f40b94a31829204821f7c3ad0bca0ed41aa83ee895312a410149cf8eda1f5c480417382e61f9237fc06f037a273c3b1442188421bfc320417d80de06f40be8762945b3ed40808f70800b1f943e280a90009273e3d481228533364c14c48a386aa016211ac90504690f0e5a4846d0786210a420c06d1c9d1d46347904c8d770a4410c42518dee1b6a0e1c6bf03861aea11ac92b1146093c45d8235042e0b0c1c989cf05d503d64208251042e03d410a403f939e00fa1bdc29905221d420c4cb69054a0dea09bc1370311289636086b906430cec59241fd83fa0c8242ec00110b904de0058479055a0edc09b80d09447002c6bd86371fb928661b382e694130be479247739daa041475c44139446104a0c4c1890ee511de2358a1d0875119623b8465078928162e280ca93bf01a47ed49b7800200124d4c5730871240611f8a0891cf01b472948d984fa1ffe14b804a8eaf002466787ff0ea11d561bb871e8e631cc42b4855d0ead05f6378817c8313002c4fc82ad08f20624068473188761d5421c46a988da2d2435444598e6211620b9c17307e51dce005847913f20edc15680d107222f8a2fcc2810f0d01a630680688617)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9cc8bc828687df18640fb81f90eca0eec1df8271076a0eb402c835500e6014436e831303a2296c196c5b919f10b961d680510dba0eec18981f703f21d942ee85e5077e0fbc2bd85770d2606d430c81d10c0218341388a5b141e27ec19682e493f727ec50343ef87de177402885eb0dba15b428d85ef077e18642358403083645e433643ef87de1864235866d0bde0efc8bc84b7963212dc0da49fb93f60ac2507cb3b1956326c11f8c9c940f0ac40f981f714e527ee4fd811d023644f24fdc2b103e607dc52a811715d506d630981b493a301cc5c14889966e222242cc3bb03f207d41da83bf075a375409788588dbb1b744e88605077e17bc8bc85fb21550b961dd83bf04e20ed417281f503ee32846bd8daf1b6a294468d46dd93a218142f583bb0c1214b402883ad061e1b720bcc1f503f204bc1da83ad00e60d5402c82790a96287413e8ccf1ab601441dd83ad061e05e40ce8d1a82f30f1c57d87bd0dbe0ac40f981f503ee05e4042843d086e115c2c2811d154927464f98b22935f0024594498f8992255a482caa11b551e3e5a88b8282ef0ac43b186f1037a05dc57681bd17ca2bea1a4c5dd03e607d42f28059069206423c3c4f115411dbe3eb845a8e5b04142b78b328dc3042c48845b98bd60eec29686e10b720ac2370c05107760eb418786190dba45122dcc5b90c321b84306841e8dc3362c589805107760eb418785eb0a5a07cc0fb8daf1b6a36e43748b0b14d204645f945b99b16014469e83bb077e09a402883ad061e17ac29686190b72107c370876f0bd60eec2968051075a0c3c2dc86190dba107a370c0510bd617740f981f514fa1b7428d45b987760efc1348051075a0c3c2f5852d0c3216e458986e1052e42a43f0876f06a6219c3968059158e2c923b7cb130bd60eec29681f30f0e1e3c6d7876f1ab51e3e0f98d851aaa35f437481bd16151e1e0f98deb1b0235b43b7c23f037a2b92370c2770c32017c3708601079a2fda370c5eb077614b402883ad061e16e40fc81f70d261d946d78db5194236e46d58af1147916e634786e080bf017c30985b90812001c3f785eb0bca181458c89dd09c116e602f86130c0a107a02fc05f005a053a20fc0510bd617748a2841e80bf07e40fb876f00ce328402f82b10ede2cec02885eb07760eb418785b91b162c4c347861d0c02074429686dc8b7307e40fb89d1142e00d4529405f83f207d42dc81f70ede019c039805103e617bc2f283bf003218341048215087a09f48bc84550e5a1e1c02f8c93191632ac6438c8f192e06f40ce8a8f14f618a4543405f83f207d42dc805103ee017c6768d03197233a467882430292067451b405f83f207d42dc81ff00a21e3c6608cdb00be33141218149037a44f23c7c1f903ee2bbc06a88e911ba00e4469478783f207d464e8ccb19e62d9406a88d70f0d1dbe1dd81f9077e07dc137826900420044030472d86a615cc02c407383f207cc039801b13f501ce58880728aff184c02885eb0bba18143e180e1083f277428d430d8ece282a039c073061a01cc18bc68f17590c362f783bf055a185c3b7416783f207cc46a805107760eb418740739942367c0fc81f311aa01442f585dd0a3e01cc3f082b102ce2c4c6c541ef88ae16120b3c2b103f207cc46a83bb075a014418b8db903f207dc27b8a1f14ca362c019822080e707e40f988d51942444c0f7830d04ea0fc422b80cb00160ac41e383bb03f207cc0fa83bf03ee26bc51f8035006e293452a82670ece16e450e807302ce2ccc662430d856213dc6dc42b180a234f20f7d11303f207cc46a83bb075a014418b81ef03f207dc50f8a65006a0fc20f7d11303f207cc46a83bb075a014418b83c70bba07d41868a7d057a0ac4376845701962c940f7430d80a22d7c58a8d44857b014469a84f71ae10ac61e381f303ea07dc1588a3b1492059c3b342b1878e07e40f981f5006a1d9c5038167141d05ce1e48172841b13c446440e9a19e22e203fc06d0ecd017e0fc81f5197a16e468a40518bd60eec0fc81f50bde0efc6d2805f194201fc6cf83c71a360144080810300d2356c1f78dab025e333c036819d0eba42cc07488491b722af40708d8b1b5e10c41378243153503a6028810302020fbc03f8d9f00d2002402f8ca10bd61794206841107ca36bc2708b1d01c22c7a028c07f1b3e017c65085eb0bca0ac4206841100a236bc074820d088a2eb48a6869109c10ac603f8d9f078e0ac43ae90af03e607dc15e84e3027e0834177830d1b16290c8548457083d0af603f8d9f078e1cb4158cda503ea07e40978ccf143a0ac2028c5eb00fe177415e85171b3e017c65081f30bca07dc20684111b5e11143028bad09c2014428ac00707c90af6271805f194201fc6cf8da5077607cc1d681f70a1e2cc415e8b2f0b0a103420884571b5e10ec30a8b2b0622001c09d42bd9b4a07d40fc812f143a2cb4558843907b24302158cb3300da356a106c3bb03e60eb40fb8b1a80ff0af46d581f703e600ac03f813d09c63694006820d08ae017c6508b4919f20f240fc81f5025e00646678ab101aa1d74550878f0a9602d421c8297056209da03fc20d08ae017c6508da5169233e415e8dab079207e40fa81011a36356c037875d0eb604bc3c78783199e03540ce80b50afe01fa106c05f194236945a48cf9057a36ac1e481f903ea) (ReplayFast.packedGroup 6 0xe4c01f47bf902e0f9a3d7c4d503f119e62b986788f3b43b425b8bb68f1f124c2184789800e1de621b8775848e10e23abc44d05c91d0e1e38b3710911cfe17c84f70241148626d85208e63125c1ca472d83b60764063827b07460d52381c6190bc51bd62a2849303f11b763a1823d048a400a367cf0104863c1a366c23f1c0d1ace11f8e328d633d6c7b184ef1eb91aa623181f8828305040f2467f9e3e0b6482d4645919e3c8231bc707105918d62df859509aa10540fc82470f8d17d601181d9027917c601587748bdf01a430045eba152446c0914257a1da288426482568bcb38dc16c8e08884b124421283e28bbb170c1f184910ac916e62618779098d161634684db00a10af630283e308a20af22bfc5370a2d014602884c28afb002c066449f8926127c8d2405180a22a2201fc051007d15de02886a88acb01444a5453580a22a42299c0510de914860288aa889bf014454944b780a22a3223bc051159911960288a8a81eb014407a441f80a2191220ac05108c90fbe028873087ab01442be43c580a210521dfc0510a410eee0288636876b014426f43ad80a22fd2180c05106010e26028891c853f014414f437b80a21b32179c05105e50d5e02888fc869301445bb434780a22dd2196c0510e050c1e02885f485f7014436742f780a20bea175c05107110b96028873e857b01443df42b180a215920e4c0510391049e0288126848f014456f421580a217c20fcc051078907de02882ea83eb01442ca85fb078a16fc372818f08060cd431a86b083e701442fd840b0b7e2f54261870b0a6905e602881ef02f22d820f7c447086d05f60288027080a05e6546843a825f1f9451987c481f7023c5ee409d81f6091c5934073827a0ccc0b1405f80a2040c009841d0a1a101420485fb0bfe059c1f2830715c2124426a8a8480a307d40fc8051025e369202cc09d0f39014603985ef0bca115402c872d1b56017c0284177878e2342028cda500a2152c5cc843a80bf0f24158805f09e22342039c07302ee01442a584391b49038e30480e282ef016402f82b103e607d41e389b7107e05dc2a58193087200240348dd5131e0f9a0bbc05f056236ac278890480e701643968da480bf280c02c81f303ea28740c98a610ead014602f8d9f09c60ac40398119023605f40bb861903ee07e43b2805900a217741dd81f303ea0ed42f283ad061e2a0c58481ef001604143e1857502f2074417341ef80b20ac41dd81f3076a07dc5878a951a360b9c08486b282fb138c0be41778fce188401681f703f21d941df8176831f187436d41678bf60fdc1f1407380e6138c0b3817d86f601640fa81f903ee1d942718051077607cc2f783bf075a001c005802d03260644187818f04de27ec507860d042a45e4139861900a20eec1d6802d061e001c0fb81f90eca0efc0c7826f13f6283c306817d07f20d020c7c6050c26106c0bec40308660f8a0b3c05903ee07e43b284e300a20eec0f981f5076a0eb40b38007001600b45878193061e2a5417384b702f30eec1df826f13f62494507416780b2138c3e181670c32014c0e882a70659059e27187c300b207dc0fc8765077e0d240b3862102ef0a9c45b878882cf016427182b100a20eec0f983bf075a07dc187826f13f6283c00c800d031e293c08e8a6680e707dc0fc876509c601641dd81f3077e2d2401380c90f8601cc46a8167069209bc13989fb141e047e306867e80bf01646d2872d1b3e11dc48240598bba0ed42f283ad00be01642bd88a280b31b740fa81f9025e047c6728d7100da01646e483c705ca07cc46a8178823f07d40fc812f02ee047c36e85eb00a2177402c851f056207cc0fa81f7168a240c49681191279047e08f805903ea07e4097817719a601b43b3805900be05dc6e78a151b8505de158811f09ee05dc2c28457078e1d9c0fa81f9025e017c21d84370a9610f40be805f0bca0ed42438afb0dbe1d9c36e85eb00a2177402c851f03ea07bc6998df7033a02145688657142107be02f85e5076a121c3b381ef142a34a20f7c5dd0dba17ac02880590a3e07d40ce8b3515a61c3c568417d99ce285466f417780be0ed41d68a1d1145047e0fa81f9025e1e3c02c8d5f078e017c6b98767142a35a202fc6dd00b207e40fa8da5025e274402f8d5f057a047c0f788be823f369436e805f00b2357c15e83c703ea07e409789d111a2359202fc07303ea07e46d2812f13a21b742f580510bba016428f82b103e60f540de83ef023e017c5a1892c80bf1b742f580510bba016428f8da503ea07e409789d107aa0fbc02f811f856206f438481f303ee0f1c4d284f702ee1d7441f8585165e1bfc52687a708ae0bdc45f843b0a9605f408f819d021612ac42c411f86ae07cc0fc8a1303ee293401a85330562047c3d79131068d0fbe0fa81f91b4a04bc4e886dd00b237241e382e487ab0ac40fa81f91b4a04bc4e886dd00b233f468483c709ee26dc2c28457117e232468042e599ca3424697819d02ed09c634984be80bf01646af8b4502ee33f202cc0590032005c1d680510dba0eec18983b500be0d5413d8beb04f1017e00c800703ee07e43b283bb077e186402f857f07aa09c420f8a5b141e27ea02cc3b5075a0b9402c835507de106c02f43ef875a0b9402c81f703f21d9402886dd07760c4c1df83ef239e18342f783bf042a)) (q (ReplayFast.packedGroup 6 0x2ad6457841902b91c96392839b0e3d0de61bc8ac48a53132c3f886a509c614a2558c495086d2abe5a68b8f03c12aa6037830c954f01ac3b148c19182081a552c1030f592a7e265838a95370a0457f4a9387720ec414a838f04f12a462ab81f88db30dc411641e98822090c36c81e8949f124450b85c316d5200625888009167166c5c347c78b7e1f1c4598597086645c2112c2c5044a099a51dc4f9143e299a501c0131405037601180dc83eb17f40fa40c18ae20302256c3c9095927ee30b89fa94730cbc51d47e78fce28e23ddc6130f750606245818082fb11b40be46b7804e1ada1dfc28d077d10962128a4e8e6b132c39a467d820a19f2453c8a7143d0246004809084a31a2412847f989b61fe2509c02b1425234634988d08beb04042fa44258c0a109202fc02100bd207630c881c853b0a7455f45f9802e17e2547c5bf157510860088ac2846b004411a434786620d1a1b8c47908410db61b6837094671a445194a1f8b2e287a29ac1050a691f1e29f87c686530abc1944a778faa29da25dc3c7097512ae1e484aa951b002c0048a518c262942545c519096d08de29d81f88467186c0058a7f054e23c41198237068e09ea3e5c2810f952a2630c84d08947119c251847a8a63125433a41818a62060223dc0cb08f62a2227fc4ff03f11ac681e809f1fb519b6358866d202213c480f466d89e613dc80644a3894619b23fbc2b10fed2a2623381f8831b17041c8818d03c92a0e00d80d08d9f15a421d46438c862a0c3674a878b2e16f40fc48b38b2e16fc8a9455d8b7e157422e81f890bf18742858402909f131c196c56703f10c26172844708960cb417d843a86070c2418181f6902b002c0048a1708111f962e380c70fc91cd655785e88df3019c19c884e8d9b10444598a648c8305d41da83e68aa30ab413b80fb01991086013885e86b7176436642f1805a188411942b98c26106c302864108421be42a087ba81cb1cd422a40478486104427887b9008e205417a82f10ef6433c355803b0f2e081431682b901ca0d6c2a841b7878e06da542c2790e42168c3c84a51883629422c2c6090b09140e2818ae2818302441a98053001a06640608397872e2dea541c23d048a3c4a453c5d70bbe229a432c24b09a20c52366c46f0e79067e0cf911314c9190e70786cd1c09084e432821286e31c6c321409386e2024a16ac4a305aa2ad2456c1c90ad204b2301c5390932141c30185a303f103d600c80f48a3317642f3851891270b643d8823f115a224a15ec017057929f622381f894f72a8c24484d507c9283e51085f921da124c5074a73847e1992534c3c910b922261e4888894cf136c5534a65878e28420f7c45d03dd07ce2fe81f293430ba44d044c7898e1314530c50514b7135c0fc4a5981322fa404d4a578c161a3426d877702621ae42a281c894ab006458c4a538bf617fc35f408987ca022424d83b494a318142048407084a293e3028a16935f182426d868d07be26bc1f2458f8552163c1b5817e949b01a400644778c1a0e4423b4a4980464362354c4750d5129162ce81f8817f125c05f42dd837a0b74091874b8e96227a521c6e9186928fe30f824d060608c251ec69310d128ee18983a705cd20c62f388308347170451b85790346031c55c4a378b82223a519c009000e187428584c70986102c5ea85bf0b2a265c0fc4a1f8b7e12440fc4a1d87921d7250bc5c30ac90a26302801309a61f240d582890a6e16742e1842503f118d620d86130c0a142c34884090806001c0058b190c6a131a128c61104a112ae58b84aa9427144c2348404941f0ed41e5856908711c6630b866e895b132c2568837107a433c53b44e78c9a2be42738718940f1a4426284c30aae13ec0fc467d8ade1134223844b09aa07e412985c70ebd094e0cc819306d6094a05fc0bf0cf9280e032884f026103de16880f693f7469439e868510a121ae374885510d618ba4e8c57700a523660d3857704ed1cbe208872f0f2d1cc644a88d900a5037606e873101a1263e1408744832f064c3f2819692972ee4317413982720662048c88d0ae222541a98091032d24760158406863b15cc18e45358bfa15bc29a84c6920b1a94361885c83e707cc26348fd91aa3e14286907491ab142c2878f748a6b17f42b7853509890b3616680f691a315b4262447d889a10e20e5c5bf0016001c0e583e107ce124c2fe847d0986155c09346a385fe150454b42c7858e1a8a467c1e703ca22de00e91d4863f18a418f91288f1f14e41fa878e904700840d5841d10450e3e1aa838f04ed110e41684428ff3182434688088e5b135c45187f90bc217541fa88b70f3e0f9c4048007002617fc3498691087211f415685e107ea17542ef851f08fa1cb4124866e8e5b1cb406448b789ae1fe445183f50bfa131403484392069228e1f083df001222662fe84c48ff312fc26085fd0ff11eee3028b1921be2d5c003833f0f761f0a42cc53903f10d1e1c6834686a30d440fb4413885245320c0c62508260602416c37711311f9e3f38a5702162e223f3c10f021229623f2c39103cd0496092884e85530aa402647c78b3a047624c81f881f7127407d41178f8e045c52a811d14a5045e08b811916a51f1e5758a4502362b923e2c60907bd0e4e3488507098d0d9e1b3838f03ed00fe00c802d0c4208cc52d89251592) (ReplayFast.packedGroup 6 0x105c1f283df000e13fa280c41700421f8c5e185fb09ff12443ed43c385021f9a136c179035d05f60f7802703ae11b41368843078605f42de8573144217ec28087e301fd12be28884fe837f035447c41af910a1a4c4de8559035e1c742d18ae8835f26f444286930ab2177c2ea83c9078e3ca426b888d098a3ee4004806902061e7c1f38f750a3e3a242d185a50d8a06743908947127e25140d784af037e24b24dec8850d26084440c88850ada28a24d0c3e705e60f924c7c42703f1252e004806907c924460ce892c910b0f241e39036905b20b42c84517937226fc34c89bc8423145c1088a288c6f106c4d745178a2e15b42c0c7f908ca26ba28bc68b07920f1c43181790f0a3a2c0e885810c2e18dc28b486387920f1c108906c8f0b182400b8a0e8c6f16f43c24581878e0f24304907b0be614e429d853707be1ae45298131087a1c9c16b898f1fd903fe04580ff110a0eac431455d8be60a0411f84a88a5f112c53e44cf837a253223fc4370aba10e2220c581108a0f7c1e48aa300f63cec79e8f370dd227844eb89e9124611fc29784410c6e133a03dc3df154621141f38017081a1ddc03d891b1296091484b8f7f05b2052450989109237386c7248e471c860b6437489a080f701ec70d8e491c8e246c721407b80f6252e7fb8ff31e9a3fe43a7c6e90292248a03dc74f00f63e0c7bf891b929622e203dc149007a246c48486d7072a1f3c4698203117201ec74a474f878e23f484e874f0079288e4818a231235224e72d8e691d2639bc74b88931d2901e60a488d280ef2a4403b807912f52a4649b807b125d29ce1e48e911c820354776417182e20f7a52fc9ed021a042c4d384d9128d252e374894a8e97249c3868928824304843a586d094530f1c81a4a2380f2234a509c77705d1277e421859703ad1406015846d1426111c280840493970e2c3db87428a0314040fc46879c76193471a463d8c7a1a1a4abc60703111e2e53a878b0a2918b62b18a9088d72a1c21d40c38936030a0bcc46b0c3207bc0bc873c8a2b090c316417988d6106c30281790a2a1f320bcc46b02f1253e29b8ace8d371a6c5e28bc70d322f2234dc94f0d3631324a7c69d0d3e315234dc69b189d1ee606a8b40894f0f9456b83e283bb1ee43db895681a30a0c06b84730b2e129c06881dd0af1096603482588ba3174429f81f8809f013c1be45eb80de3932076c1f7053e006c07689ba85370a6c3da40af815e19ba150c2a10bd523b60348011145122ae03488aa918708fc17c8664914f13bc532883d139522960139198895713bc26584aa905313bc4644123837a13c4091482793f610da39ac7d50fc2161a392c01708a20f82250c53d150d034601180d080b7016c25045eb866e0d9a047c08f105114a61bb8bea86630ce40b142258662089225cc49d01f112b65108461061903ee06b828308e627e41568b3f04ee03ec06743bb91da45e2057c27707460b3c24685cb052902a61e380a90bd6048c5a587a9015a1d8a054c3c70152207c13a80af01562292054c76d06fe02a485443ad8c12181438985e7152d0c3e03483ac861b01a487685f914420bf62e8853f05bb11c40fc42db80d243b422684b90871045e34e86d080d3045c034860d144506c620c84f90811045e034860d13bd027e27982dc80d3045c034809f1e31046e23781f8813f045c034809f02360b6c17e903b1ece040c81b81b109960f2416c823f112612b453b88b9207e153c41e87d320821c0429442db85b60bf60348609022e40f216dc1150236027c0b281170c12183403485fb05b208cc1748ffd047e40d445c87ad0f9e3b44857806f037a230c1868297129e2dcc0f0411b80d2045c3029038813f045c3028069207201a408b8a5f0c120bf4082903d206e027c08d8069022e0b6a17ec069022e3ea216dc23f0361046e3ca81b9023629cc0d8c2331ff904a62ef853d06be02e208bc6090c1a17ec00580090d6e0eec0948443022e1294082810305d22abc78d8f690e6e411c76990491586413208bc6050c1208cc00583bb0252045c55f9043208a3ffc7d590472092413411f8abd0c9a2aec273411780160eec55f81290466181408b8277052e41147ff9047209a08fc17e4117822e002c40e85fb0c0a0616246866e822f002c40e86050bf61cf413982ab0202002c1dd881d00121adc30685fb08ea079c08b819505b60dd45f581b1042a07e44cb83e0822f002435b8101055611d40f3829704fa1834304812900160eec40e82330c0a152c0c28575114e16542ef83e1083a0fd4135815d10c22fac1d8830f0e4a012c08b8f588e4b413c78f873520b504a630485fd025222541a987248253002c1dd8605208a002c1dd8f1b001617ec00486b70252040c55786090c1a0ba425283bb07a23da439b8ed3209206f403782d9129e0c321e8c00b077608cc7ff41298252002c1dd8605208904a63068609020e0ba400583bb103a002435b82330bfa17ec78d8fff07a2107445785130a0204a40fc8061013a114c1f085950b3e1c721e8c00b07762afc00486b7047e0f4476a8aa91f590f46302860d046609ac00583bb0c1241242fd800b05b2132c3ca83d1169d045e08b8245047e38723cac8b90f2a1fc21e8c3d1104d2b0e16c81bd0e522c0255fc3c920852af62a7904c95772b6c05b4ab988a60f8254dc06d1535))) (q (q (ReplayFast.packedGroup 6 0x103401d80d905960a541bb836e81b301dc2d389848173008c877405d80aa01e405c805d002614e429b812880bb01e402a80b9157e01745308a2880bb017455f8321145102e6009801b084e03bc030405d80f2006c02a8abf06be226407980eb0a7202e428f85c31409015655f853d067a01740b1889901e6015405cc5090206047415e405d867a14f40b18abf00aa143c1e380b91d12004c0a5805d066e1f2453e40b98a1a0152049c3c708b101e655f809309f2143405c8a6100aa01e43b2849d092e208a03cc093157e13e405c8a61082e143402a80c309b6135c20784b300f2036407b868303021c9c3dd87e307fa05240da89890a92248c374909f0e52426a3f1c927006a27223ddc1b50f1f030c7258e450e5239244c48a0f1c851c9e47d88d307fa052472587291c890ff67c087291f0d02e655f80930a0a143427c807901b20c8407b80b90836105c0fc855915460ff42d180550e4e1a0e7238e950d3a1a0c46947278c7a38bc73d868381aa3b4a31ec8db11dd060679c8f3f1cb63834754872903010ff604980b908362afc1fd83fd0c7a0364190878f0eee2dfc13541bf8ab201ec79b8f3d1cb638347548f3b0dd206fa2acc6090d1a28942d185990ff102e606c8abf01260c8407b80790262252c05c80070ab20f7c3418a3b0f9a2544135468380f2024c55f80d9064203dc05c855907be001c4a581310a0a143427c80c30e4e184c3e687bb09fe287c34181f90b4a065c20f8a9304cd1c9e0498abf01b20c84098894c8ab32afc2868055000e252c09880c30bf617f4304860507b6101c262898904d619ac31f84950ab118fe1cb85490c7e248c48b8625124118fe34e863f138e23e44eb89f5006a1964722463f8d3218fa34ecf831c8e052479d463f93ce18944e04549a13242543949096872f249c4fe88fb139227dc01a86251c8502e64a58131064245341f283e104d617f45708951092202e2190c013083a14043f1894b07c202e42fe8ae0812701e406c8abf04720f1c83a83970126004c3e4906f06420cdc8398a7d13121ba4206805d13d2248c435810d1e510cde304868d101e01441f2812d02062012190c3c720e2030c83b87270e5241cc304868d1449024e1cb83c701b23a247709071018641dc03c8abf1c7a03dc06a88ef066e23ec39490730c121a3436086b91e520c842a4863f11a60f941ef810b0126235a19bc8ef01860f1c0f688d71e52043c08588e511a60cdc43f4397878e03647448ee120e2030c83b8079157e136c26b9073081e1ca40a58e3d01ee060606a88fa82970f1c83880c320ee2afc26d90730e52135c207818114fa18140a54181878e41cc83a842d1546284a0a5c013078e41c40619077157e136c83987291e5217cc53e83e304c610f47f58281014f0b643a2407981b22afc06183c70d8a142c283850f09f6235483b90711dc23a2403c84db09ae254c83981f9081e3ca402a803100261ca421389271392052c0c083e3149e12744f188fb014a029c1cb895c830308e41e385f30c0a18343188feb13fa0a045ce818114c61f4203cc3c701b22afc2858e8920e2030c83b84fb0d2201e400987c9122241cc3188729155201a430684c51fd619ac14089fd13d6261434e82cb052a0dbe1b789a295530f1c744869107ce0f940288f290932115408285a30b4a3ee4548c19d128924461e3850b1d123b8446a850f0d22182440783e500a2126422a8f29020a16947dc8b4d037a244203cc3c701b22afc2858e891dc223542878e3d01ee035403c8f2890130f1c838907720e61ca447d866b081e168c26280691011036644c80d8937b07e44b28ab90c0a10c21cbc3971329254e1e38e3d20e241dc839872909ae2b6420789bd1e51226655f850b1451047600b860909b6203c4b2811d07c9036655f895301b203cc51442bd878e41d483880c320ee41cc394889903f2135c55c82bd0f922a8c2cc8a13941e41ba44cc451084e04cc53e42bd89ae22644b240f389f21434282841d157207e407980550ec9036655f83c71c7a13e42828a91157203640fc84510411036628282bd04d600b455c80d892a72afc0188953142613e42828aa9157207e4228820904d600b406c4ab9802e135c55c40d9802e13e428281f901b21c92554cabf12a6284c548c3fd0a0a13e400b841703f209b44b24a1380622afc06183c720ee41c483a906f002e278429c84310bc21144407898920e6103c50949e1878e41bc55f89e10206161453ec3c720de41d483880c320ee262483987290dd227f4335840f0b3e168c4514a138e52283e37489fc93c30f1c7ba9075018641dc55f8f2900aa05244f0851f0bce14ec2b289230c121ba483949e1818617542de89af123e24a4207870d124d254e4a98a28938b103c8398f290e5226f60a4892692cb135c3cf4953957e141415e48ff806a23fa15ec41b0579253620f826a80f3015403c493f805a18845cb4559a2f20b2416982f0842317842f3821084db01a400640c381860f2413690428423138427f40c3835e13e4282855903f208442318417103a001c06183e08c4f189c4fa89c70c5225b2313c62712ca18944b546278c56189c4e242118d2606bc30c86010422156425884488ab31a4c0d786190c0201a427c85e10ab2131a46dc8f90d3223ea3f3c95b0d322572288c1bd12a6236c053894c89ff) (ReplayFast.packedGroup 6 0x113406c8a6112a212bc289908b202642447be82f901ba189c0f889b3135618a44b140dd851a214206cc3c9078e41b44d7850714f9023600e8064806b00e42ce853703f20f5c1ec8a17096e10f403d80c309c6023453089510512184c5ab84af0a262b5433b86d90dce10ec1e485f3212642348098e4121223df417c81210da200d407f88970e1a062a046c0390b3a14dc0fc85c507ae0f6450b84b700f6030c1e483c7014e1134836907720e226bc25a850901ba103c8398f7514f21ca477089e312ba02940de88fb1f7202340c940a7807216741eb83d9142e12dc21d8454807310f406183c9078e04c44a580f70072029c8a68007002e23143e68bbf1d123ca42d285a320da3fac83b9071050204a41b1872920e5029e01c80f7129604c421e80a712a203645df812d025613142ff85fd080e001c2b2412b87923fc4846908b20263a442ae82810cee012c14b834081b303dc05389510072252c09880c30792138c00b845307ca12bc2fd85fd0c12101c48e802101b213147f8908b202642448478f7d1142173206cc5bd0aea13e454340a78072252c1e483c720da029c00b83e50bfa18242628a7d09f62a1a053c3c7079241b422a8bbf15c20d8c3488a7c807303dc098843d00f6030c226844b029603640a7843b0ade18b4250853b02560f940d98609014e00e2095c14b01ee10ec316853b129616f450384a1097a15bc226844b029e0364098843d00f6030c1ed81b30072083c51280a680730f1c01c82770592189c7f78e8d0502420a01cc3c712fa257c4bf89791306242c4978481065618ac01c810b0255053e0da862d0a65052e07b83c9078e052c8a680070f9a40da0a5c44d01ee04c421e846b00f60f241e3853b02f241ec0ec8fec81ef04c41e483c701ee052c0a781791fd9053e2e1852f0a76053c226843d00f606d40bc81d987920f1c2f98e8b20f20a043138677091a12a44bc862b130506d629d807b0c1e050a0a7c3c9078e05e483d414b81ee2afa094c5f3128a27ac087874481ef170c4a5813101860f1c07b844b0b2e16942d18ae106c617f42b2801305d240d42868845025204ee7fd8f4d1c363fdc7828149124e1ca47fa4129a0923c6c16c89330dc2267207bc5c303f213e427d80f7118a10941f2860914f903de2e181f909f213f429e853b129604c421e807b01861134219858109be050c17480a708660f1c13c82770fca0b2412986270366420c7468f2d07863fba053c3c70be609f42468627210e420c79690851fde1ca4053407b818600f403d80f70b8604a40a5813b089a112c219852f024e0bec27e894b098a17f42b28013036a0b2c14a83b1029d06d6219827904ee1f94162825315260e3c0a7c25504cd04ee03d80f70b8604a40a5803d027614e4093862d0e59052e29b8a5a827708241f083df1786001c302826b0c0a053a094c0f7007a01ec06184930922082409488a307be1c945e1856f0c0a2a4c382813a825303dc248803d00f612c421c40f7818600f403d80f70a7214dc21d8129144218142b7894b026210dc1ed800d152604ec162822704d104ee1a4827707460eac14a412980f600f407b85e70a7214dc21d84bd0ade04c406189a10f3a004c300812904d608a45498821069104a607b8537007a01ec2f385390876268425e856f0f3a004c09880c30c2a2a4c13383ab058a0d2207bc03d01ee111c235403591ea00d44e140ff91fe273207bc437007903ce32c898081b313e4282852f01b2141427c852f08ba0fd4530862d114503660f7862d086901ee01e8179110901e61878017001a1004510405d8f4a113400b8a210872049c54583e080af00a400e826a80ab16940cb403d80aa2afc06183c700ba00f42ef85e70a7214dc27e84f91c7a3dd402b88c50f8a04a202bc3c700ba2afc01e84f91c7a13ec29b85390826278201ec079007a0dc402e80f30bc22afc02b896500f200f401385d501b20fd403d83cf114a03fa073c7e712a901ee55f80f309ae00f4285841b0ab20fd41fd840d00ae259403c80270bc2036402e823909c61ddc03d844104d63cdc7828f3d1cb63cec5ce80e70f9d015e03c803d00ba1814306805704d500f655f80f309ae17842ea80d900ba015411c80c3078e41dc8388e3d1eea147c4de8691072a3a2407b8feb173a1f3c36b803d00d2182430284c520e62024218866b0e521f8a01ec69109ae0f1c794803d081a252c57083de81ef0f1c83880c320ee006430681310eee2aa421887290c0641ca079cabf00f2017407980f7145104a61e39071138a41da07bc505004e10540fc87cd0fb6105c310813104d503ce06c805d00f22afc06184db01ba2984013881c81df0ff47c140dd878e254c7ba40d980f22afc06183c70a1a040c011907720e2036426d84b109ae41cc2078f290e524364744858f1f7206cc54840d980f2008c55f810301b2178486c83c7157e143483880c320ee015406e9073081e1ca449389eb1e52042c086894509b2268a06ec07900462afc28781030a12143402e805501860cdc53380190af6076409d822501b903661e3805d157e143471e80c320ee045447e850f0206142403c89bd03f202e400c8f2901b241cc304868d0ab2299c5708599228e0f7a06cc3c720e208e47448feb173a1f4c38087d10dc61f3c36b82810be61ca416c866710aa10f4837860507be)) (q (ReplayFast.packedGroup 6 0xf1c836843d000608e401d8b410efe1ccc15d86df09da21b4040862f0b1a0d8407f82b308ae091c05980b511ea16bc1c3816b0aa6212c42383c10e0e1bac26640ff847200dc04983c9081a39041148a7300761ccc3f08003087a3a445a0827d0b5a404a07bc229097200dc0498a7311ee0f248458035078e41b412588e9034e18a446e826b067e183400c813104de0b041658218808b00d404983c9078e00dc836849105e500d604983c9078e00dc836822900f600d4228849b093a2d5c0e7908b1c8229cc01cc03f11b900de07f82bd006e126420d8039039100de01b82bd0452024c07b80c300f6142c27c803508a2126c24e8b57039e04647788e951312011208cc5e10c12136c16284fe81ef00dc07f810501262a548244045a12e391c06a81a6806f1a5c15e80ff020a024c01b803d10ce08bc0e4811909aa0b8c248849b093a2d8420280f7081e18c40158045072e4134394904685c7024c07f82bd023213540e4824b020a08bc7ff8f1b05ce213c2b383930bfe412c45784d110ca38bc56c8f6902920be448941c9820a08bc24c83cb08320cb426040378126411c34b82bd012600dc17180c30a1600d424c849b16ae26240e442e381fe024c433904c8393189c84c40378d2e0af407f810501261c243948037045e103c08c83d907ae0f2c0e48491093612745b0840510be03dc53d839700562b620e4c2bd012603fc08c83cb049613541ec8105045e0b9c4278567072617fc7ff8761209621947b482f913690466082822f0982130c2b385ff0bfa13fc0fc88c5176900de34b82bd0126142c08c80350bc2126424d849d0a02103c4e48b5711f600dc3c740358072106c01a4119857a143427c850b012616741e58a61081e126c24e8b57039e262456c839681ff024c1e39035023203fc24c841b007103fe114809305f604645a6850b0a0a01ec06180350bc2126c2bd8b57135e262420786271dde3f0c7bf854901fd04661148093064204640e485970b7e085419e41c98d22187424880db097e01a41e588148233024c190811908360cf208cc09306420bec08c8619156a0cf208cc093064208a417d81191d6a0b8c30c833d115e10640e4826709120caa171c09304523bcc77785d70b8e16fc13384891de21ba4171411982320cde30c88ae82330c84049822905f60d041e683cb079e0fdc1fc824709822abc1338aa306921a747b4835f02321ba419b4119823227c21afce4302923cda1a4c3c91246241c1a281bd1f8e17b43748fc4868b3e147bf86e91f050d061908093067b124430c847508120b9c005822f22e10c861908b6e866f39240a48f3c865708a40498ea91c063bbc7798eb50e9e3bc2190cb6109320f2c190800b23410c8626185ff0e790bee286810300560bec2f184050bfe0f2c26142fb8206143454483cb0f8e1302179c49916dd08a604983c7206a0bcc1148491004e106c01a87c285e708a4248803901260f1c1db903485cf16743d742e393e2248c08cc11912b508a604983c7045240d2164c2b104e108a611483b6858b17fc06c852707620cec48640d98bfe294c06c86b8857b024c514426980460ef2117c5970b3a1302114c093078e40d401387cd103a00e2112c149121100de01b896e836b004c5174129967e10ea07bc0210809024e0bc809281cf135431640cf841e121c1b98770814b1ca477b40938896111c226812901ee10f41e388850ebe22fc15e81b308761d242b1862d0a461354052834504f20b1478c8093128e06d450089ed0a8e039c0988269134d024e1e38f19000617cc3a680cf128a24ec387858b1b9a42247e08e8f01260e0485e40cf878e3c6411280cf0e1e08bc17389eb0672042c49340cf878e089438789eb021e268a052c4d5117e1d7c1e380a512fe24bc4bb8985071e08bc4ba80e70c122b2a052c4d50876158c45f875f058a08a4139836906aa0ea41d58391071a0b9c14a813110ea2494215854700b604fc06780a4845308a449a42c58c12295c34686c104d32a4c1714229937226fc1e380e7133208bc17482e710ea0ce428b891502163cba073c10f0d3e3cba06cc373090d029611480d904d218f407380a50d350af613e844d078e0bdc73c83c720760f1c1408fda812724e449e84830b62024a134c3c71dd63b9c7288ebb1dd20674394894484cf136c34684be825311bc09441f180060f241e380d501661e343c1808304fa0a0417b8fec83b30674795412b87920f1c11f8245201a058471f412982f2113407b84910866112c29788850256135421586f50a8e10a42608271097e040c08286910d1a103c23980f903c208a40d983c703e2076449e892d0252240c08c8f7a84530f1c72c8f2f1c163a9c06a863c83b30f1c11281d9021627ac38689e4844b3a3c0ce8fc083e30f1c0da89ff1e623cbc3748f2c83b31d2c48f41b594be24a20d3c8f711d2189447c4193800e1f0a0c5c0d5047a1f720a7c02121fd052e3b881a7143104ae26a894b098104a649e89470d8e250a090c40909a2002c0cb81e081ff06f44ae40f7888e112c01a812705e610ea06ec44d020a094a01cc03505e600e42258127087503661e38f791f7e14447744039807228a2053c96912de25b448486990d3900fe12282431fe200fc8094039806a0fd41fd873c806b01ec1e480390a6e0f5c25b83d90b3a07e450b8035014e) (q (ReplayFast.packedGroup 6 0x58c0ae8333023100de01a8777000603140168063012600fc01b8961131a24c4321810f0216261c198890e808b00f401a80c509ae1ddc001802d00c6024c01f870302ba011401b8961121e2634321810b021a24c44c3859b0ff20ba2022c0c509ae178401a8045009e468400387be808b031426b85e1006a011400388110f7d0116062870309ae178430c8035000600b403187cd080e156440b8aa3058e011201ec93f005b00d4062800300f603fc0278127007a09ac01682b3031e0edc23a821509ae015c1f34127818a00d4049807b009e08243bb841709ae07e430c84750e7903be001834501de27f207bc035144503ce23a91a0818b000c55f4057883e06ba027c1931021012601381370d6e11e41568371103a436402780cc800703cc02b804904e605e409383c7079241ec07b82c31d1600d421b843905ca115c2df866910f63fb414a83a706ea04ac7dd855f0006002400981911c7e06ec0638ee301aa07c447d865911ed000e0938035038207e4001806922fe069a001c45700ae049c0bc83c707920124745803f000600340c880c50d5a233c77180291c7e062c806412b81ee05e409383c7079241ec02b8035086e19a407982c300920b9414a837502560764745412b806a24dc4a08659128903de02b80f30586012401a837705ca0a52079c12702f20f1c1e480491d1603dc03b87a3024e05e41e383c900ae00d483d80f30cd210da03bc03500ed03de02b8049006a21ec21b405784ee00d402b8133007e012407b88e3006a049c1e383c902f2012402b8e8b026638fc06a82831dc503de0f98bdc80af049c0bc83c7079241ec0938179078e0f240248e8b007e00d402b899301ee3fb414089731562123207bc8350411015e01a803f131619640b389948093172c09383c7079205e400b8035009226a484080f70ad6157c0fc907b025641f420780570e52063429f854107c627244fe8605144241e4334862513ed06360bc8127078e0f2402480f70ad641ec01a89a92102157c0fc812b20fa1ca4207801707c2288487684130dea14e42fd85fd20f227f436d86e920fd04ae30484dd21d9015e0bc8127078e0f2483d9081007e41f420787291329012601a8439024e0f1c1e48179002e00d4141875714423fb483d85bf031a091c03486090c0a003483c812b00ae19a4024896712d6196432e896f0736257a024c049044e09aa02bc12707920f1c0bc8ee31f7600fc4b080571eee0784267418d824e0f1c1e48179144216fc3ab8fed006a0a0c00b803f034e0f8c1f086050b2a41e42bc82250256063405f873b12c1049e0bc812684531a4450385630989089600b8a5883db10d408dc45f0235049e0f68035086e10e42ab860909b60d7409383de83db00d421c843703da1254316866904ee1234302842901ce0f7a079c03501e6089432d865f13a5089601a89d90cba27da0f6c035078e0b9481d80350872155c1e382e90d6207b20f9c497086d07b601a899b133e196441689a28357118416e40f3806a2614079897a82cf10e41b6827a81470c3486c407da02a3cdc7f98e431efe08f411240638126004c0d58823083a008403181670bfa01a424b80a307c101de03b88eb11ae01f446f41af800e00643e1826a831f01a40f941198206442a01fc03f023206bc14b8885006a063c14184370872072c0f6826d07cd07b61d1827704f6289c3bb8017052a073e1d58354837f17542eb84e0835f00d444284d50241069e004806907c5063e01a8ae8831b06bc1e383c9002600d41f1860920fa01a41048fed178604cc83c81f90a823cac00682ff05b2007400f907f1eee230c806416b8ef20f8a098c131024104ee2ab872d086904c626a88cc824310dc21c845f0c59046601f8a2881ff06ac2fd88ae81ef00d421c40b58d22063a01fc297007e0a1a059c35d01262a8c296861d0d220cd437240a782ba04ec0538643048a246a01ec03d049609aa051c4d714c21fdc42785b90805024e26a841912960f7c1f080070e1500fe14b8037007d01ce0398144808b1e7c0df403f852e186413b8531091900e630c853122f100de01a86050266106c30983df07c6082400380170f9a1f0c4cb807b16ae0bc4124849514c205e41e48e411fe2404c23c823d14e6237201ac3c9078e17cc21e8093006e41b401a80450072106c3e18b610c26001c58c859d007e0a5c13b847504fa07e42a082b915aa19dc11c908d08aa12a44ab8ff0807f024c1e483c7006e41b401c80350f86001c58c859d0c26106c2688f7d09a639045b0804508ea07e42a182b91e6a19a40a4890e807300d404983c9006e0f1c8368337006e024c1e4908b0166114c05a8039007e09ac025c60d031100fe01a8093079208a401b83c7007e41b201cc03701260f242298035078e41b41148039202600fe12582b308ea085201cc09307920f1c01b906d1c8200fc4b5861908a6011401a82291dda0a3407e803901ee3fc407f895f0096025414b80a30ce209ec4a48475031a085409040ff851a00dc04983c9211a005c114827d0cb61d4c4b7837910c607b207bc60d141902d60598045051a45e2059c093079200dc720908b045212e4539803901660b4c428403981260f241e38037007241b2059c229097200d401b809314e623cc07b83cb11de14941e783cd081a23dc1e48e911c82422c7768dd71ba6) (ReplayFast.packedGroup 6 0x10410d837f03ea20a47f38ae30c2e088446486dd09c613c470c83251e96004c42d830507d609b20d3c19b00823f7c760806f0c0a03847f3837f1051066e02080f182f23f6a030c52f08fd010603087e900c203c416d80410336413c17f8ed483370cf403040f180c201041ea8ed505fe0cf482740bb87520792020c0610fd2018421f84a5053e086c0b28017089a288417e81c10872176c0e88569044a0ba40fc816d01e210ac2fc83e1034e293429b85410a861a8c2d48041062a066c1a181f70aee0e62051c017089a28840e084390176028a0b6c861155603f2030c16d00c20c641a58555022a1eb21a5c3d51cf90c66030816d053e049473f89cf10520d8474241258c1e276a065c35d1cfd018614f816d00da020c065806d03e21b7c0b387d505f6413c82880610695032e0b6829f00da07c436f82b70faa0bec065806d1e3e416414084e90f9642f482d8e33087a07443048013087215a432040cb80da07c436f819910520adc3ea80ca80c30a0403040cb8c0a038483182810f96018471c408387aa01a4884831880c3004c09987c9085a006c1e9843d0896020c06987eb014e018413281ab024a032a1b0c28308e627ea1aece85088a3a0a0b6c29f06ba05b473f82ff1c9d0d76036816d05f60dfc40f835d209e0f54034831886bb05b4036837f10520bec82e8b2120b219fc137416d82da393c0b6835d0c0a39f418c8237103d0d760b6860501c20d721afd113107a0d121aece8506932694414416d80da18141bf881f06920c6403681671e3a2c1c829816d0e6a13243e48e30869741443e58e30863315b43498ae901320c621a4c06d06fe20a430280e11e4a2c1c83384cb02d90d1652387b710910cd62c98234813316742b6809885d713dc124429f82f20a7a0ebc5e70bbe005c226918d10c105f60eb856913be11b4421802702fa0bac2024323877e216c192429f8646276c19a829e8683005c22687790bf102ee05d8224866b0c8c19a89db067b005c2268a210872181412383e2866b0c8c3f7903b1cf21ac41374323866a183c19189f9055a11cc1a68277052a0b3c339432386460bec81c4337816a069a191c06d00de394217ec2fd0bf60c8c00b844d0eea288217ec5fb064643b4510817505f90cd630783350b960a3423982ad22f219ca19ac60f053f40e417f8ed081db03b414f86b4866311a4367432d8b02099a195cae908960264190c94b08ca12fa186c06d05f5092617c824885ff01bc17d41ed87ae135c0f642f38c2e0bca17dc16714150bce30d8fa485e307a40fa42e382ce092a16ec2a7173e1c6424a83ba85a7074428142c7858e0fca165c88314c9091637482450c5d0a6e14d8796858f438c0e242c384fa064a105d11304150b063c081ae844342bc8598221043e0bbc14b8325104a19d215ec01311550aee28580bf057a002c15d42bd817e142c34884c309aa00b215dc1b1005904ae216812a85670a0411a4287835e29040dd400380062a9a137c003153509ae00185d284b3000c273424b8006285203fc00300fd00060018000800b000c002424980061bfa0fec00303f907ee00181fa846f000c581423580062bfa0b6c00302d9021e0018086845b000c53b422b8006200a113c003070908260018bd683eb000c3ae41f380061d6a0f8c00315f50786001876283b3000c22d41c580062be20ddc00310b906ce0018a10835f000c57b4199800626da0c9c00315dd064621e8132831f08e4535418d8836181429084db0c6e1f3454783de80872d5c02182b91019062e2778aa08303004c01088af083a177420340c3800617da05fc0bf0185059e001876682bb040c18a415585f23d0a0a0c23f01ed04f630d81d0825f13bc4e5412b802602340aa84a6824f13bc208822b0f6904660158a50822f132c16c88b90f2a19943e986cb0c95043e27982f91462446c438410d80061dbc3e5410b89e60be443886650fc21f7c41e84eb022e21da07bc00309e903be34687ec81b7000c48240c5885e1a0432440c38a42099c1ae81b1143e102a05fc50b0a0a13e430484db0ab213fc0fc40b78c16062205ac42b131d02ce30b82ff0a8200b2053c5430a7e018204cc69309b62062049c491148901f62de823680f70be405440778b7a2162039c003016d018e5048efa808b124c2e8403d828204f201cc4f3001642cc3d390af04ea115c097403780061da201ac8ed046900b636d81c50dc9000e0168003145100b6062802d006a105c231885e806b031401686910a1600d4049803700d2036c0fa84c2806f03140168a330a1618d401a83e3016602d2016c035018a024c01b86a90e0600d40628093006e1aa401a802d009e186420184170e7900b601a80c50126000c016806302ba00dc061850503f2105c231881d034e08241b88951000e148440883e110020f8c244840f00fa1b540778627045a1a1401c84c9006a00f40228259155a026c1398198808b000c01a809917d601dc449403d8186103c001803506961abc0d9868311261e3c0c0814901ed00de30c85e1006e009c23c87cd0e7900de01e8035018a135c3bb85e1000600b40318093008a1cb4158855b0b322b7401b80bf0cd228dc5ab803f00ae01f4039835d0912029a039c02d16ae00d4062872d0b32178404982b109ae000c03183f50ab2122431f40578a1a040c0158072807f))))) (q (q (q (ReplayFast.packedGroup 6 0xaea015c6190055015e30c860d13b900fe10b8ae7043100f63468619017e184c0c68521036201c2015c50d005603cc2f185f10056040c286805f0362015c01e803f0176058a021c0431632013c340813a809f010c340804e80e3207403840b38d222b8c0598069098505ce3c181f2829718340a540a3857e028a04ac06b012905c626a81ec81671a3c05940d98bf603620aec4db0ab1053e30f82d28087184c0214147888e05c209dc4d514c1033e2d180ce81bb15bc06e4139800e2a62088c8ed054503fe00b82fc81db112c09d400583fe0012062d0490d12412a054c5e70945028e245831e811318140444071820a01c203bca8d0c6a184c15c80430a42063434682ed00e1013e3e18b61009e001c23a82e7163101c6427855b098d015e015850d00be06c40e480570b8e01c202ac55b020a01543964071842a156c39640478992051a01cc10500ed001601c803b208a01c40238005007603140828fab1e360bec09c8a0b0e6604140058009022a028c717888b0d6e40d2051c43f01d603b43cd83a904fa1ffc4dd40718146011c01d80a900e2282c399888b1e3501c60388005007603fa038c0c5015200ec03b830d1f55011e023803b03c601c401d8f6880e303140388110826f07a4717407180e2001401d8a491cf501c6002803b00e20c347d58571029e2232088c0c50072001401d80771f5604445248e7e82230f4c719823d00fe1f545ce9058818b0884023c0a9008e01a401d80c5139e2b8c08840c5808e001401d81372069011e00283d302ba00e401d80c50142368c6d380472089031603880c4808f39ec07f8017008e431c81a415d800a0f4c01d8f6914920312054c0390151042e27782ca814700141e980a3004e436401382ad08f2207408540c5807200ec8228e7b1c5e00ec3988fab00da0312029cba71f5500e6029806901c200ec825805300760014583803903c63c6c82482d900d2038410d8a8d206a0be427b874120860ba40ae8e2f177612d43e4403980d203848258709151a40d427790491e361fc40b988390072077a0b9c2d909961fc441b883d0f42433c361822d0509014e0298ba70009053e15485a10b1d014e1368053044104e60368e7a822f059c39a410b86fa033207fce7b175e38ba029c05300763eac0028f690c0a038482581730fc221c411e83d31c5d031615b873480a700ec0028fab0046436488b8e7b1c5e01b411e81670faa2e748234005829e00ec07f8fab021600ec07f80530e6e00ec07f805300d2002c00481df14a2038406280052095042e3989044818b044481a40c1852e1f62029c03b01fe3eac3988053015300ec82240918d1e1d541124053807603fc7d5805300ef15c4433809106a6030409c800c80a700ec769810b007603fc7d5835300a6225414b827d0fb238bc054868f179a1c7c2b083770f22274437b825104ca031403b81ee8153410c82591171ed20be427880a8821700ec76986050076410c01d90350c262b8c583904b2092045c7b4800505f213cc085889f0da208e411e86e71c5e108c56a4117960e4124571904b1e36045c11e91171c5d0b6e30c8180853f01a45718f24822320fc40f806900120d1482540ff829e00ec08880fe8513185c298871882230444136c6051479091e5718b21152e20c41d6423f8aee1ad40fb42258d1e2f3438f85990b21044608882218076410a0f7c61113a9044601d8ed3022207bc01d88b1141641120f7c03b02222c1c18b806f209641240cac4ab1e35044601d90430222053e01d8ed2822300ec07f803b206a01bc15b803b05121cd471740ff85fe4112051c03b2069017603788e6807700ec02e80618d2615b4195405d87aa00ea020c605085217e201dc06100820174051803a8133006c07d409581aa1044121897103e5018602e804103ae00ee01d8f9680830184020857313521fcc04a81d68083018402080838ada1a4c1ea8ae908762f2c23882e706410106020805d1f5901860308083089a2ba2041c05d008201840518fac80c3075c0304059850201643e54061808201747308fad00c2020c035877307a9020e02e80831f590186020805d1f5a15b41ea84391f5200240348099176a018202ec1110146017204ac35300a6225406380950329028e4d4844f0ae610fc1a987f480f326a418e8095112901760a78f9502221294051814f022201e407f8a21089a10e42a5845721ea01720f2c017048e17e202ec4a507d2017422684390a96288422b832316c63d1a07fc111089a10e42b485db01fe005c2e58861087e463203cc4a50146113421c801705fa07442a5833d00f23ef47df823f11823bfa0bec1791f5104460eb814f1f2a079408883d301f703ec011817c83cb075c0a78e6103ae07940a78eb900d6066417d8faf0c0a03844148fb483cb075c0bc814f1f51075e02988950a5219e20cdc4110a2905f623985510505053e252803a81ff113419b85a880f3113400b807903de053c07f83b301fa1aba0a7c3ef061e053c0eb40618662018201dc19b0fd201047ef817d03360104733803b1c320f4c088c473055a2c142be403b808201b410d8a8106fe07cc3f088290ef63f9c3478bad1fc21b7420881b714ea00ec0888457052e034c7a580230199070653281a7907a444c27785b682fb066c020817d1fb5066e0208fdf00823b040d3819b00de) (ReplayFast.packedGroup 6 0x8e440d823121c613ac1778313116a1b4c1dc8715052a039c826416f903e05ba0ebd06b0c9a418a0d8c3e901ce39f40e08e84815b0204056803903ae020402a8227209a411c32688f102c209f40148f6917421cbc822860513e606c482541d78102089c71740ad832a02b40e7c1cf208502b60eb8195015a02020e5c06b048e07ea056c61b00aa23c40b082a704aa09f4014827b069e072c7b484f1053641145b38695015a0a34181874703ed072e02a83e90395075e0ca8e2f039f01541f488f104aa072e07380ad853a0a52055c4ef110202b40558af4832b2e4c040418b8d1609020a7caf30b3e1122077c743025e104439140e383ae26a42278573087e0d4c2c8872081ab01ac159408181023eac06a80e301de3eb2071c0d5010201547d58eb90c12038c7da84ef1052095c0cc813d80d6398206ac08100aa3eac09e8fad1f6601547d58e151d720fa410a8fb701ce110c1748efd1f62398416c872901aa0a0450d82cd171504f67d98eb9027a01ac7308a21089a094c86c8457087200a42a58b631e8504f60f990cf11e209f42f48efc81030204769813d00aa03bc76a860901c63b74277882904ae21040cc413d9da601541f4813d1daa085407385931db209bc727413d80aa04f40368e4f1442113412990d90872115c014854b043904f6478827d0669020602a8081029e04f40c1c52102c104f60379043027a2c840c5414f8102053c02a89a5116221bc717904903061a441344183a096060c822860504164134125904683071044122414fa086015403783e9209206540c1814f157a1e1c7b4419580de06548254081839e0202077c0ef0395073e02a83e9027a039c091c2a711e209540e740818246015411a83e9042a039c03788b103c207cc3ea86f10f06096479090611d0202042f4425991621f541f4821501ce099412c863b1cad09663ea84e904b23c9a091c05500de048c82882b70faa22444d281e1107e1bbc8308f210c8a081c2a782848247015411a806f02463c7482982d904d609bc827833d1cf9048e03782b70faa07843d482650546186c0b082a711e200a413e8efb040619ec09142a380de0adc265822c84cb01bc0f987831e4609947418a21067a115c0db905a84cb01bc06a8281074109663268a64846b01bc31c85e5046905b60b6871710c105c630d86930bde05c2123c39d0f0d072e30d82a7015d015620f8055206901e6014816080ab107c03c8ed12082297402a80e71cf1061e00f8161854e23c453f8a6f068e09ea09cc44d144d039e00b844d1442094c86c81390872289c0e580e7092e296209cc44d1442094c0b090d9048e10e409c818716a9091e2268a2104a6058486c8439027216fc4c84227944e0ca406e422380d60a0402f414f8d1e187c5b3814f048e18043d2851908921c4c4188be682e3082c2b6817111a101e6119841f00f240dc1ea903480f3107c81a841f1fb63b4403c81611f5238b403782270faa07cc0f887830f7a09643c288e11cf240e478c87970103088c0404259883e3b4403c8fa900de3f6c0f987a1044e22443ea8709207a09640148f6704ca40fc136c68f04d32eb416e4265833220fc27987f11e31096681e8fdb21b239e43588f1904de0a12129c069068105760ae86008417186c4ee415d8bf61a3426d815d098612fc3fd81050b2e15ec2eb82c482bb136c2fd815d04160b12128c4f103660e2c88984c91496252a0c5cabd0316412a124c5e10bce138211bc5790bb211c44434225846e0e7a08ec0130d26136c407894b084e10ac15882c90a0e0474072871c818f031c129417b80261612040c06f033a03540bd839d0101085603083d4841714ec06c41f9833220a20f7ca81049507b63958a8483d32fac0e7c295039e09ea0f2c37d04d1077e12c8223010d03de03680f680f301e40eb41d59d7e01ac73241c9886e10ec2b5852e8363082c53241ab893a287c134418f83561b3a038c0711fb90636121812680e33f3c038803b03033fa43268fe282df20fc1a240719fb601c47ee40a180fe3eaa038c0711fc23f3c781803b1fd20284034818d02c621e43d981811fc902860ec876d14d21aac0508ec1038211cc1e98fe71c32185c208878a814306cc05080011cce288423e854b03ca06840b7418d8366069c7f341818a9e06820b1c1b3107a13c42d9888880e33f3c7ef81b303b201c476080d70fd215bc733807f1f2901c6038810502c501c6889807102c73e54037820880e315bc3af8a2708ae19f4038827482771ed4889824a81ef104459740f380d60bea05fc2bd05b502ee2fa81d50666216c188405f82ce1f543cb404f881a013a015c0490055015e41780690311013e0ec876d05f221c40c782c08087005435d403d80da00da015c17900563da402f904b00ae017c0278019007a010c30686190302107c82690451c5e3ffc823824305f2193407b407780d60b8a02bc057009d01560358036809f05e47ee817900be412c079800500be086c05f802b00ee00f4021804f0d02001c27c850503f21f3402a80ba817f03cc0158f69000a00f430c82f9027622bc05f90488277001401e84e3208a173c82440f382f2107c7ff40bf9c5e1e4c3a040bb82f23da47ee8fff1da63eac05d805f209502ee03781670fc2092417c887109c60ad411e904509a638ba038c4e30981017e348861d0c6a)) (q (ReplayFast.packedGroup 6 0x10f413e879101923f2433c90a50c9a06cc1158099000202920a1c0391d060c2417282f7087a042413e80c91f65031e2b78a27018e1d7a04cc09903a50216000848e80bf021402f814a8247048c30882f7051e0b940c5817f04c21bec0a1852e80bf00e400c805f05c90216042904f0072085418482e505ee10f4084827d032a03247e580871f99065674d80871d390216042814a831f26a42b9835303d9052e01c82f705ca112c3c8827d087a052a0b9c18f01f5052e73e9051010e415c33c8fad019301b40b990ea810b00e40a58085099200e40c3860d0032084406441878ac624aa042c039010a052e00c82e505ee03bc21e827d2082021c81d4109820a15bc33e84c081430b9417b843d04fa04dc0508e35010e38ea050c24308221ee2042c0390192028401c80110172183417282f701de27cc21e827d051e04dc0358001000612ec0f988910f52075c3c187b121d6021416b810906361cfc0ca8f430b92445a09bcedf010e3b6205cc0b90349032605080fb0c1a006417282f701de27cc21e827d012a021c8318ed91c6a01ac17840959c76025476f40a19d02006417282f701de10f413e80871d0d016e74288a91cfd00e6025904900b600e430690352086073c0c384cb208a090c050804903610286823803703ea07ac8578ae3043e27bc064405b807200643068e7b2086016c0d8806d1f5601347b4819f174e07aa02dd047095612ec825864d0ea244da01cc04b2092183400c89f300b601442648a3d007204dc05040518d2600ac1f283e700a204b424c8bbf020611545598270826f411c064ce7b20963eac822805d00da0674374889103e21a8436f86550cae0212050c039036601760508e7a80b700ac81a81eb0c1a27cc00c802b036606ac0058105019204dc02d84c907ce10f4043827d029609e202dc1eb036604dc064805b00b904de740807f1f610326743807f1f6d016e00c860d038605344fc82ad05ae052c492831b04fa11dc04380c9087a016c1f1405d83d60764104904d00ba27e4156814b04fa04dc82341ab83d618340d99113003206ac26483e507ce103424c83f108aa138c11741c383d606cc0a682d70c1a1dc418d828f031601740b341aba08e07ac0dd86c3035e18344f98019001a0c1c13e904d029a1ca404382d70d4210f449283e30472103459e904a826f06ec43981af003218340a68729010e0b5c331843d124a19dc1f181370c6619ba095c12b035500fe30580190ee2249401f833f038506ae0d581e4834726b42bf83e48307193409740d18306035c14180d10b2e068c11b421387c6460c1f341878c2618340c3801914aa20442ce845483cf079c1c9414d8e5219340a681ba831f063c108c3e707ca10ac29741e584c62fb4152842d02661f2404786f881df01842c2869300c203bc468418388e60a0c06b818303c9039634584db0b0a203c1f2810300c204b424c8bbf08aa039413385df0d72147c37b84308407175c29c857b04cd07ee00c858483ef00ac4f9903e83df10dc55b849b0ce5062e2bb818a83d7411c326904c80bb01747d541e78bae16f4016418b831609da0eacae31f69073e05f8e2e839713ec1588467093e27ec1f0418f8bae063a0e4c5770ce90716145825d042506162bb818504ed06de03684ba836328d476940a5814a3bd20d5c263085a006c501419f835e067c0e2412b8c1a098c09541a581f61eb485d419fa1c642cc0ee419788de15dc3394137a06a412c09b9044832b15dc46c818b84f60a2c1a781f681bb04e406e4187805608420a5c0190295060e2f381aa83031fa419e4171895a094a0aec1eb003d04f6157801e81e317ec16240a98bc202a2071c68d0c122d9c590815c80ab3b047ee80f100aa3f7c071813d02e2007c7e88b210f0a3f640ea81f882e3060c09ec13d1fba3f9c0c081c0827b038c1f4801f088a01c2071c17101c6015400f82211fa5038e00f818702e2038c00f8fd081c73f5c0718f9300de062c09e8fd883171a3c5718b6700d23f54465854b104e115c0db8b631c2e445c7a4418782e2060e01d8fdc82ff175c23781c8814f00740538ad682e30fa400f8fdd00e20cf47f48fe31cce051e03581ee827b12ac78041238d2a2d9a073c6910c2e180407382290bce111c09040e789aa0f5c090407d8d1a182426d832d0c02051c076862d01b2151403e81a480bf0d64223852f0c5a24aa02acfdd0056007c0388605067a28f47338fe900ee3f8a027c4f7009e067a014c437088e1cf200fc05f1fba015400f817107d2048a00fc05f1fbe3f7402a805f02c200a47a584f111e209f400f8e191d820fa409e80e71cce01ac0c9839d154104f609e826d1f2a0d247f3412381ce048a0a7c693029e131206ec1050ade1d7c513846f01ba112c0cb81e7074e05fa091c227024505de32686cc827b062c07140ef89ae15b440c40ad80de04f2040c19902dd017e0c3805f01023b4c113805f1daa3b4c0408b9300aa121403c81631d6502ae278817680bf02b40c180ad0c1221e40558055015a06543048697039e0584014800711e209f40fd805f00d606c4077904a80bf0fa40cc805f02de412c8318f7120ba039c0e5835c83f738bc0e08e388157065402a8081015a186c30483e911e2058419482a704aa001c014827b0a3a0d3c0e7827d03ae01541f484ef02de1f5c0cc82030156) (q (ReplayFast.packedGroup 6 0x4ec739403d80521d5c01f80c5016e185c307861b007a0bcc7098f9f1f423e9c277813a807b019c01e8e2b2066409c0258e76807b02f4326803d1ce9019e712902b204239cc025c4ef01ed00a601f80c5003202dc30b860f0c3617ec01483e507ce0844215843d0896033c23780f1091220d40bf82f704fa0ffc025843b0a9617042de867304e6019c04e902b1e2a40a42778168813b02f4043902e80cf40cc813902d206213bc37482c718ca1944634404b9f463e840438fa68053185c025861b007e00a2025c1bf0eae012c08d8067023e031426480b70032183c124848d0ce611cc5e78457109a186c17280a71eb1019e3ab804b0236092400c80b709920314307861b10a6006c172809d014e19cc4ac8f58809709243ab801b05ca027413d85d10a5e0aac2a1830100cd00fe02580e1007e17ec2ff80190eae039c077837b22ee084c2709183088e150c12d8ab702321c7c08dc273023e0a843b841198f22204c3b840ef8bfe1c742cf881881cf0f941f3842b115a226a070c61b1ffd012e0628019016e186430b860f0c3617ec0259019202a388427787b51036438c52384c907ca0f9c24c84310bbe13bc3da881b21c6006452384c907ce0f9424c829908a9012e06280b70c2e183c30d8757009639c473a8dfd09de1ed440d90e30c2e186c3ab8e7509de00642ff85fb148e0fcc264854b07ce112c01f8818810317fc2b9889b1351012e06280b70c2e186c2ff85fb05ca0064070804b1d9a0904040806d1d6d038621e82f7048209f40c98e131c0e037e17b82e504fa10f406440b78c36400405b801501a2410a05bd04301fe39f405b90431416006c0008ed481b3193483d40d180360152066c4731505031630c861b1ff902f632688a6816f183c82740b384ee19cc16781ee803703ec23982ad13b6006c33982d5019902a60d2801301f5027e30e83dc812704740bd408b81163adc0358e5e811701b42f54089889a04c2011c02301a1014e16c814c809b27cc03480e680871a44571861716ce2c84034814f03ce02cc2b884b10a1e13ec0e582b1000e119c14480a9017a022a01cc1030b51005602980150072086c014803f8d160bdc147828b05ca112c22380190c1608fc16f882b067e1afc26e83b502361b3a014c2f7051e0b942258447003200a4419804c80530b9406782f7051e112c223803f0bfe00a4237811b076a21d435e82df030900fe17b82e5088e1234021828f0896182c300803f05be2b040cb805d876a0362029c0390c1621e2026c60f039211bc08d83b50825012e07d8473055a10840f7404385ee0a3c17284470032182c0298197076a084200acf1b009600e404480190086012c01580bf0072182c10d804d141a005411c8761039e410c0878f68809b00640258043005600e40e79043208a090c0878f69009a1df40f5404d836600dc02e804d0361022630581890111010e021904a811b412c0629136811300ac00c8a550836046440884dd025a022428d809316c1010e046804a802b0054305829100862834170883b05a21e6a046c3830071016e16485c508f5012e02580b70071014e12f882a809740d473d804b003200e4305904310f2412c097808103d606c403680528097006401c860b0b0a203c26d8103025a0f9424c8bbf08aa099c2ef88790a3d00e601c817900b500e6025860d00723c64046805a812b1084008827704f2037c1b38218811b00e479180391e42025417282f704fa10f404380e1094a029401c8f271e3e00e4172844b05ee1e4433c8efd0032023457181a51df6018c792809f1d490386172843d05ee09f4043809508961e4400c80391cae382479386791dfa01b4055808103263bec14f90c11d49029613182a5085a04ac19d83390c92191c16a80668143111c1738210812b00e479082e505ee09f421e8039010e006478e80ef1e4d016e78d8039809600e40bc805b207a00e417b82e508961e4413e843d00b6025481d8087208219e40648fa8812b016c73c405f80d6121202dc03900be025417282f7087a09f402d8e8301920bdc172844b0f2212940528fb280b7025402f805b00720b9421e82f704fa03242258791094a02840528fb0814300e4172843d05ee09f40648607010e02847db80e11f6a12ac03581251d71016e265805b0071028601c84a505ee0b9422587910149016e17b828f04fa0b9421e80190c0e071431184a51d02021c743805b038e10341f284a70c1e08fc2a0826115a9025604a812320c200e417282f7089610f413e879101923ecc33c90690c9a02640d980011db502560918039012a40ec17282f7087a09f40439041031e03240be409580be048c01c82e505ee112c21e827d0f22032404a90591f5e021c33c905e812b0bdc13e82e5087a03243068095031e07540d3818d09de1ba444e8e150da202340aa409585ee09f4172843d019200643068095010e3ec404c813700d6000c050837f21c62c3440f81dd1ed9025617b828f05ca111c2258fb702fe02640c5852f013a02540ac825f016a019a091ce8300be132c0918038811b0bdc145828f047e0b9422580190c1a00740a9825f136202341e58172824707fc73f8e811cf2201c17282f7087a09f4147828b010e3a1c571823f1d0a069c0c686e9112237fc35282d70635029633c812280bf017c0a18e99214600e417282f70896) (ReplayFast.packedGroup 6 0x5401d8411139e1bb44378457033628843af86531cc6016475e40b18162000c01280670e6a029c00a803b00623ec407d88b1090902c6001802500ce1cd4053805f222602ae3af8a2708ae09d42718108814f017c015903b0c9a017c0158015004a00ec820405f802a009401d805f02f2029c06c9080814f000c033873502ce029c326802502f2017c81d40a780be00940bc80150076000c01880fb091e01ac033823d1d1e113400b8f33087205ac2a58609118240f204dc0fb0b960a34226801701fa057a02fc025000600c407d806700be172c146844d002e218407e8439013622cc13e80c104f5017e0128003006203ec033873502ce029c02f864d002a00ec743405f804a005401d805e814f019c0128003006203ec39a8167014e0054012803b00be3a02053c025000600c407d80670e6a20f42e5828d089a005c510833d01fa10e404d816b08ae152c13e872f21423d04103858880cf00540128003006203ec02a402583d6029c0128066814f04f4033cfff03d60054033409d827a23c4153827b06ae186c43e8b9e802309343d58a3f046228e410b40038022000c0f54095837a07d406980b0812301ac76440038022000c042c071201619348024071827a186c47882a704f60d5c0474003812a01c40bc80030c9a0244008848503021f2474084c9013a3db404281870131027608a911702a208943cc4095813a0244001864d012a41440448e80813b000c3268091012a0054038817900aa4164740903b139e05c42d4820d1ed9025600a80710006193402a801120b203cc242409180221a1a001c0111c76000c00a807100aa004404882fb20bd02460018095002a01c402a81790022410476f905f00de004c4e78fb7041a22dc7b9400380e200440018edf030201ac74340038122025400a807100aa07840b386ef0e02000c26582d9045a1a9c089864f117a04d2001c095002a05e40088003013a111482081f903ad02760c08e9e812b004482b8095002a01c402a81790022061c8208edf1162282c82f809980260d642978132812b00447db80110096415a03dc4f700f502460088f2680070044793807102f2004402a809100d6000400181f505f61f5487190b320be4194343860509d2004c8349041068a21e4835409180e200442424085a0a240ec76c806b015501c6038801103d501c600880fb013227e41568473074603341aa81db02510046008813d0022009600e824d0c360a9c118832f124900761b2807080230214012809512320854011876b010227e4024818f011609e4147827b0aee0a2c0bc80910022097c306831b067206a400e82e5088e07b40f2837b0e79025601280850c1a063c00d81790092062457182150116008c3b58091012a09cc052808e8123381c7118e1f1c4e12ac714408f90fa02ca042c025042a0094024801b0046074480080250092063c7ce80551d923c3480282a3200d012600a803a804b00940244071811e0e22012c02500e20214717408f869a0d42042c8ed022206240ae4071855e012601280151ffd00960128077000a0154024813d00e10206048827880ef04f47ff4025804a019e0028fdc804b3ffc012801e80bb008c14180d708960e942bc87c906b5012e00988b7036a037201fc08f02b500a602480548047186c3078023002a18640388029007e183c8224029807e008c05b80290c2e17ec82584ef139e207c0b787b5002638ba01fc03f01fe02dc01180290c2e006c50581a71d0a000476e403f8c1e03fc73f860f0c2e417405b802903f201ac307801b1dad00a601f8023002a03440118619002a03fc01d860f0052421c746801b1dca01dc84140298c32008c07f801b005100fe30c9034807b00547ed4029939e282c0ec8e79002a00ec04240238c32186c7fe80e10036185c30d80231e2e008c01e80e1016e03fc30d85ff005207e404581c10c9a012a014c61b1d45008e01e80e101fe008c30d860f016e185c2ff8029007e07e404581c10c9a012c1208ece809701ac1208e76807f40947668e75044638a2014c023016e00f40708029002603fc30d85fb03f204bc045864d02ea069c0bf821109920ed41168081206100f607080ff0c3602dc30b902b1ce607e4019c06b00363b2a011c0230c363f4401180d08053185c30d9008804702dc30b861b018a00fc01190192036405c00c85fb0305008e01f80c5003202dc30c86170c1e186c2fd8757005200f40bf817505ca068c297844b019e21d402e80330096019c33684ef004639d481981471d99019e04e80671c5204ec819409da0463c4c813864d153d019e0338e27027640c2033c6e9186a31a420887291c55012e712902b204240a420884ef148500ce30d803d0c1e00fc0bf801902ea0b94225852f10ea017405b861700521d5c062840d0066152c06b843b08ae019c27783ed0096206c85984eb035e02748109029205a1c543ac409d8c9a3b3c0358a1c80cf4094714902b02ee40ca019c03f007a05fc00c817505ca112c297887500ba10f430b861b006640ac81781df206500ce01f80b70c2e00f40bf801902ea0b94225852f10ea0174062840d0402151c30d860f0bf618640d180290eae13bc025810b00ce389481090291ebe049c374802314e203e40198a2a80cf0b9421e8165003219347158a6d1eca430417b82c31d9d012e7388dfd1cee)))) (q (q (ReplayFast.packedGroup 6 0x26005802900122944012803720690096016802501ba05c4014800b0012294403c801b000100a60148039006e02fc81c4039805200b40128069001200fc014802d0466400c78f80431fc200e40128e33029206e482d810f013e4172021c025005a08cc00a800b0052400c0048a511ffa01a4057403f815e40e2014c00b02c200fc014802d004a03747fe403f80520f42008c011003900de01280dd005900a6012802d01ba005401480031fb500b6034802d13e600da01cc23d0d6500de01f802d005600dc01281150f5a00e41d78f191e4a0bac7524039807e005401b8025022a1eb401c8054806f00fc00a8fdd006e00fc012811500d2010c01c8f2500c6036c78f860f009d010e016802b00723c6201bc037005900fe119802d00f200ac7fe81051f3a22c47648aa51ffd00b601f8fdf005a3c7201fc233002a400201cc02d007207fc09e9005007e04147d8805f1d0205c4823403f805640ea01cc017005607fc01c86b1005640f40ff82e9004a045403482331ffa001482081f70e521b1417c8443062a2ef201cc01703fe04f401f8039200e0b641378e6b02e23ffa01cc1ff027a00fc00b804301020304867803910ae4122021caa5018200e201fc1ff002e0ba40828025022a3eac7ce8fb3009203b402682d91f6e103c18a8fb50e520be45de403181d20202016c1ff027a40040168003209d00b6546903703fe04f4800802500d2008c5b3802d05b2414c344804f20a900b60ff813d200201e404080730e72433c71882050472002c004842d0f92011c0324025846600c40818025200200b40b880150062040c01285c9118e3f7c0a8855500da01fc14082fb0e6a032482781911c6100b60f18025846600940168ffe804b00940bc8015004a3f7403981ce805300540018028805b05e4012c233007e009400a802d006b015400d8fdc805b00fc01a802d1e3605c402f8e56805b0014016854b0a9e2af421c844d00be3a1a016c069017a00b402f808f017242cc264894b081a1bb422b804314420232021c003019500fe01a803f002a00c40e680d1016200fc018803500061ff451681cd088a0124080810302e2024403980ad1c2a017475c403f84661b2201ac03102023ea41199035006a005478782f70522037c736403584663ff481a80d100ae40d4024806900123c647689041207612b42a78e79019a0a0405c87830f8243aa018cf6902f23d9c06181711cba05e47b380311ee201a4004835f00fe1722018c03100e23d62018c015006202a402a4031809201a443c89f3020e05947b58efb0e223dcc0298f6c805b002403480ce804b3ffc00d80571d91007e278854f01b1005e00b870900fa038a00bc017004a005c00f868d09b6148401580091296203c016813d0932182407a87ab086200d445d861f041e2b0435c402d89b6252c082802d003e177c101402d803e01f2012c1fb0279005e00b900b003f005c304852100860094009817b101e040c0168fff003e22ec12787ab007d00b626d860900260f94213842b059205ec0818521005600c428f80510b8a170c1934025804a00b402184db111a3eac02bc06f0039010e26d806111a10096290802500ae020c03b40258106182401580e5003201da00bc68d0c12136c0708049004a010c51e80170146002453384c30126289200bc05b0c1200ac51e80250086136c00b880f07ca126454e84310a7209c4049c71b13f1016e012860909b614840098093101e0f944b280eb08a210ac02d80b481c3029c070868d16cd03863eb876d002a417c4808fe881270144021802480a305ec009860909b601840284031802616144a5842b0c12109c01880928007000c143404f8006013a06ec00304a1036e001814081b3000c16340d78006036a069c0030219033e001812e819b000c53440c580061b32061c00314c9030600181fc817b000c0d040b980062bf205bc19300363b22059c00302c502c600181c08143061c00980b9014205aa057c003033d029e00181d8814700ac26d80e501260142048c0030975023e00181ae80a7132c029408b81160072042d0cf0103000c0dd4079800606ca039c003018500e601c809d1d9100e6769802d00fa000c769801500aa06ec0d790cf215e161c7008039087a04c201cc003002a0154769802d0376433c0d790af0b0e38044398edf1db6092c889872919ee021c0ef866104fa09fc140854b04ee393c21d82970072115c85480731d661bb417a80a280bf000c0db403b80060c2a01bc06913e500c640780a10c5a141c133402d805a007c306820a805b3b24012c015000a015200ec003006d00460488e6a80033b440008e788007000c03c8003027a1834001813d00be00740128007054e186c008402582c2000e0018025006203ec01d8025005a05e47fe406785ee0a3c0e882e50b6a111c39e808f06f6046c390402d80ce00ec02f8025042a008c0e8900103f2066480488c90d1e45140408bad09c618348b280af069a00b437e857680cf017c01d80251d9201bc0c78f9c80bf00ec042802480b3037408484fd0a5d00ee01280030062005401d80670e6a029c058864d00b2059407d809b00fe22c472a4059804a017c058864d00ce005401d8003006203ec059905f0302193400a803b00063edc76f8e87144e10f402c40b381621934053805f0006009403387352226) (ReplayFast.packedGroup 5 0x4600480150069003e03980168017024405387d700f220f439c82d9002222e405e84cb17e21fc411d854d01ae044c27286f32362002a000c02b164200240118025000201cc00740018056182403c8001008a40d2015c009004a00140118f19208240f4029903a804b00f40044023800e40da00bc007001e00cc718400f8036005c00a80331c7a329c6528e1b00f2000c0074017806638e2007c4ef222620f44248275148e0fcc29584810b56160c40540078012005400780d1001e001c2528187002e008c0128099014e01343eb8e351c6e38242748dfe804b002405389cf1e3e416c0258e7e804704e4044809a801f003c05380090046273c8224023801e411c0048005209a005c78d904905b200c40a6823d09921f247174019809a38ba007c009002a3f72003c007005640d2003c01b000e00e45134007800e006413c800900920e3c1b58277052e005400d8055005601440be806f004600b40078f67012a025a011c0090056045c716401980360062003c01b000e0066015800100f1001e0c3801b000e09ec44782970012010c1498577003213f40ab8025027d0066044801b0056002410d8018800f002400a801b0092086c015836904e60d540f483ab10b60e4402185cb156e02240038019805e00fa003c5df0b9613f44a780190046001c219816c80a300ac768402585de0094854404f9f5a030476a404b801201cc040805f219e13a48288fb1009638d2014c0090006005406980b10166024403c805f00d616ec271804f088a3ed47b880291db9013e76b80331c6501162fc844d144243b401f878908e20112026c0730011011e7d5806f1da5002604e80091ffd004604285e88013002404e8011008e14d401980890115011e00880a10013002400881390135002604e80471f3a02740088047042a402c026900700f2013c513843d010e09f413b80090071013e889802b201e02ac7d0404d802e0042023c079013a01fc7354043830e0f1409040098012031a01fc00921b100de0048a48806700241e940238012130200cc00902890036004800c8023004404e90008023027400c80d1094a401401190071e1a0b640bc801b1ffa3b2406a80111cd643b451085f9037e0112008c01901a2006c01f8010804718240bc88791ffa02c48044019894a00640118019094a00dc70e860d031239ac17b827d05ca10f405b401982f200647fe860d019e21e48044023a00e0bdc13e82e5087a18340c4802300ce402c043801d006639ca01fc00903fe04f4510860508ae400c06280b31c3a16a47ac403982fe016201bc60d014900b600485a8805304f405d4025a15e023a005c0750359)) (q (ReplayFast.packedGroup 3 0x44002800d164201340108013004a3bec7b98f6f0006002a012c0b3015e181400480032089008670880b31c5d0066004800f00020044002800d161a2c84053804d139e382471d800b1c6d003e0bc801700210036006800f0036412a007c007001a002400a8fe7000a003c82581790002000c82e860510d20cf434a8e850052418a007c00720aa00360038009001e3eb40128ed50032004c586800d1ed6008403d80008033001c004801500323f7a012c0070047002400a8fdf006600660268e30801f003c0bc80b10001003e008800f002f01340e7400f9f560044000800f00123b4c03d8f69161a0062007c009001e) (q (ReplayFast.packedGroup 2 0x2400d8005000e002c036904d1cf600fc01b80271ed2007c0004007800e002400581650046013a005c007014e0044004800b001a01344e78e31209e004c0198605088a10b400e8ed5094e01ac82180411cf9002e007800100120044002800d00323bf47db800300163ebc2228fb280330064004800f0002) (ReplayFast.packedGroup 1 0x9002a00d40008007000a0024005806f00063b5a003c00500160594000806f00da011c19e8e4e8003001c01d8000800f05e400b4005803a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34439 : (runProg 6 (evenMask 217) (s34439,get4 s34439 0) p34439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 44] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h57 h69 h74 h85 h89 h98 h117 h118 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34439 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R (R Z7581 u25 25) u89 89),(R u1 Z13 1)⟩,⟨(R Z905 u50 50),(R Z4731 u127 127),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1809,(R Z5704 u127 127),Z1809,Z1809⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R Z6737 u25 25) u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩⟩,⟨⟨(R Z269 u2 2),Z3827,Z7781,(R Z269 u2 2)⟩,⟨Z1114,Z5060,Z1114,Z1114⟩,⟨(R u48 Z2035 48),(R Z5934 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2872 119),(R (R (R Z6987 u25 25) u89 89) u118 118),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u65 Z443 65),Z4049,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1394,Z5245,Z1394,Z1394⟩,⟨Z2224,Z6142,Z2224,Z2224⟩,⟨Z3099,(R Z7202 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z647,Z4355,Z647,Z647⟩,⟨(R u32 Z1577 32),(R Z5414 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2348,Z6390,Z2348,Z2348⟩,⟨Z3357,(R (R Z7372 u37 37) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,(R Z7618 u118 118),(R u65 Z118 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4846,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1852,Z5745,Z1852,Z1852⟩,⟨(R u113 Z2617 113),(R Z6810 u37 37),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z3858,(R Z7818 u118 118),Z300⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5095,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u112 Z2074 112),(R (R Z5986 u25 25) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7039 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4107,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),(R Z5267 u127 127),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2241,(R Z6200 u74 74),Z2241,Z2241⟩,⟨(R (R Z3155 u117 117) u127 127),(R (R (R (R Z7243 u25 25) u74 74) u89 89) u118 118),(R (R Z3155 u117 117) u127 127),(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨Z678,Z4459,Z678,Z678⟩,⟨(R u32 Z1633 32),Z5529,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2387 112),(R (R Z6500 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3412,(R Z7418 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z173,Z3708,(R (R Z7704 u25 25) u89 89),Z173⟩,⟨Z996,Z4916,Z996,Z996⟩,⟨(R (R Z1945 u34 34) u37 37),(R Z5788 u127 127),(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,⟨Z2675,(R Z6856 u37 37),Z2675,Z2675⟩⟩,⟨⟨Z343,Z3879,Z343,Z343⟩,⟨(R u32 Z1221 32),Z5146,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2131 u97 97),Z6038,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2997,(R (R Z7084 u25 25) u89 89),Z2997,Z2997⟩⟩,⟨⟨Z562,Z4175,Z562,Z562⟩,⟨(R u96 Z1458 96),(R Z5312 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),Z6260,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3232 u55 55),(R (R Z7278 u74 74) u118 118),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z737,Z4563,Z737,Z737⟩,⟨(R u96 Z1656 96),Z5603,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),Z6580,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,Z7460,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z189,Z3771,(R (R (R Z7724 u25 25) u89 89) u118 118),Z189⟩,⟨Z1030,Z4992,Z1030,Z1030⟩,⟨Z2007,Z5855,Z2007,Z2007⟩,⟨(R Z2755 u50 50),(R (R Z6935 u25 25) u89 89),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z374,Z3993,Z374,Z374⟩,⟨Z1351,(R Z5192 u127 127),Z1351,Z1351⟩,⟨(R Z2185 u74 74),(R Z6084 u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3049,(R Z7137 u37 37),Z3049,Z3049⟩⟩,⟨⟨Z616,Z4259,Z616,Z616⟩,⟨(R u32 Z1533 32),Z5370,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2331,Z6316,Z2331,Z2331⟩,⟨Z3321,Z7329,Z3321,Z3321⟩⟩,⟨⟨Z772,Z4639,Z772,Z772⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5677,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u112 Z2478 112),(R Z6636 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3505,(R (R Z7516 u25 25) u89 89),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R (R Z7586 u25 25) u89 89),(R u65 Z21 65)⟩,⟨Z920,Z4757,Z920,Z920⟩,⟨(R Z1815 u97 97),Z5712,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R (R Z6753 u25 25) u74 74) u89 89),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z285,Z3831,(R Z7790 u118 118),Z285⟩,⟨Z1121,Z5065,Z1121,Z1121⟩,⟨(R u48 Z2045 48),Z5956,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2921 113),(R Z7001 u37 37),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z471,Z4059,Z471,Z471⟩,⟨Z1404,Z5253,Z1404,Z1404⟩,⟨Z2228,Z6162,Z2228,Z2228⟩,⟨Z3105,(R Z7213 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z656,Z4385,Z656,Z656⟩,⟨(R u32 Z1581 32),Z5436,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),(R (R Z6405 u25 25) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3378,(R Z7383 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3660,(R Z7624 u118 118),(R u65 Z128 65)⟩,⟨Z969,(R Z4875 u127 127),Z969,Z969⟩,⟨(R u98 Z1858 98),(R Z5751 u127 127),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2647,Z6816,Z2647,Z2647⟩⟩,⟨⟨Z314,Z3862,Z314,Z314⟩,⟨(R u85 Z1188 85),Z5110,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2105 u9 9),Z6004,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2976,(R (R Z7045 u37 37) u74 74),Z2976,Z2976⟩⟩,⟨⟨Z542,(R Z4119 u127 127),Z542,Z542⟩,⟨(R u32 Z1430 32),(R Z5284 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R (R Z6214 u74 74) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3163,(R (R Z7257 u37 37) u74 74),Z3163,Z3163⟩⟩,⟨⟨Z690,Z4473,Z690,Z690⟩,⟨(R u96 Z1644 96),Z5547,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z6504 u25 25) u37 37) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3427,(R (R Z7435 u25 25) u89 89),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z177,Z3739,(R (R (R Z7709 u25 25) u37 37) u89 89),Z177⟩,⟨Z1014,Z4925,Z1014,Z1014⟩,⟨Z1954,(R Z5815 u127 127),Z1954,Z1954⟩,⟨Z2679,(R Z6861 u37 37),Z2679,Z2679⟩⟩,⟨⟨(R Z347 u69 69),Z3883,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1236 96),(R Z5164 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,Z6048,Z2136,Z2136⟩,⟨Z3006,(R (R Z7096 u25 25) u89 89),Z3006,Z3006⟩⟩,⟨⟨Z567,Z4191,Z567,Z567⟩,⟨(R (R Z1491 u21 21) u25 25),Z5337,(R (R Z1491 u21 21) u25 25),(R (R Z1491 u21 21) u25 25)⟩,⟨(R u112 Z2287 112),Z6272,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3236 u55 55),Z7307,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z741,Z4583,Z741,Z741⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5630,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2456 48),Z6594,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3462,Z7471,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z193,Z3794,(R (R Z7731 u25 25) u89 89),Z193⟩,⟨Z1037,Z4999,Z1037,Z1037⟩,⟨Z2014,Z5860,Z2014,Z2014⟩,⟨(R u119 Z2823 119),(R Z6951 u37 37),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z379,Z4011,Z379,Z379⟩,⟨(R (R Z1357 u74 74) u89 89),Z5198,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2200,(R Z6102 u74 74),Z2200,Z2200⟩,⟨Z3054,Z7142,Z3054,Z3054⟩⟩,⟨⟨Z621,Z4287,Z621,Z621⟩,⟨(R u96 Z1547 96),Z5380,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,(R Z6330 u118 118),Z2335,Z2335⟩,⟨Z3326,(R (R (R Z7345 u25 25) u37 37) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z777,Z4663,Z777,Z777⟩,⟨Z1765,Z5684,Z1765,Z1765⟩,⟨(R u112 Z2482 112),(R Z6656 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3514,(R (R Z7521 u25 25) u89 89),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3619,Z7603,(R u65 Z64 65)⟩,⟨Z927,Z4773,Z927,Z927⟩,⟨Z1828,Z5727,Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R (R Z6768 u25 25) u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z3848,(R Z7801 u37 37),Z290⟩,⟨(R u85 Z1127 85),Z5070,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2058 112),(R Z5964 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),(R Z7009 u37 37),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4071,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1408 u89 89),Z5259,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2232,(R Z6174 u74 74),Z2232,Z2232⟩,⟨Z3113,(R Z7220 u74 74),Z3113,Z3113⟩⟩,⟨⟨(R Z665 u69 69),Z4401,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1601 96),Z5459,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z6416,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,Z7396,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3677,Z7631,Z141⟩,⟨(R Z984 u81 81),(R Z4902 u127 127),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1869,Z5765,Z1869,Z1869⟩,⟨Z2660,(R (R Z6832 u25 25) u89 89),Z2660,Z2660⟩⟩,⟨⟨(R Z321 u3 3),Z3868,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1203 32),Z5132,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2110,Z6020,Z2110,Z2110⟩,⟨Z2986,Z7054,Z2986,Z2986⟩⟩,⟨⟨Z547,Z4135,Z547,Z547⟩,⟨(R u96 Z1444 96),Z5298,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2259 48),(R Z6228 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3182,(R Z7263 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z706,Z4497,Z706,Z706⟩,⟨(R u96 Z1648 96),(R Z5576 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),(R (R Z6512 u25 25) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3433,(R (R (R Z7439 u25 25) u89 89) u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z181,Z3759,(R (R (R Z7713 u25 25) u89 89) u118 118),Z181⟩,⟨Z1019,Z4939,Z1019,Z1019⟩,⟨(R u98 Z1963 98),Z5832,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2736,Z6892,Z2736,Z2736⟩⟩,⟨⟨(R Z352 u69 69),Z3973,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1244 96),Z5181,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2159,(R (R Z6060 u25 25) u89 89),Z2159,Z2159⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7119 u25 25) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z591,Z4213,Z591,Z591⟩,⟨(R u85 Z1507 85),Z5353,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R Z2316 u37 37),Z6290,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7315 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z746,Z4605,Z746,Z746⟩,⟨(R u98 Z1752 98),Z5658,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u48 Z2466 48),Z6600,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3491,(R Z7493 u37 37),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z247,Z3806,(R (R Z7771 u37 37) u118 118),Z247⟩,⟨Z1041,Z5044,Z1041,Z1041⟩,⟨Z2018,(R Z5865 u127 127),Z2018,Z2018⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6965,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z391,Z4025,Z391,Z391⟩,⟨Z1368,Z5217,Z1368,Z1368⟩,⟨Z2204,Z6110,Z2204,Z2204⟩,⟨Z3075,(R Z7149 u37 37),Z3075,Z3075⟩⟩,⟨⟨Z628,(R Z4309 u127 127),Z628,Z628⟩,⟨(R u96 Z1557 96),Z5394,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z6342,Z2340,Z2340⟩,⟨Z3333,(R (R Z7351 u25 25) u89 89),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4683,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5694,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2487 112),Z6672,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3531,(R Z7539 u37 37),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3645,(R Z7610 u37 37),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z934 u81 81),(R Z4812 u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u98 Z1846 98),Z5741,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z6795 u25 25) u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R Z295 u69 69),Z3854,(R Z7807 u37 37),(R Z295 u69 69)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5077,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u112 Z2067 112),Z5972,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,Z7019,Z2958,Z2958⟩⟩,⟨⟨Z519,Z4085,Z519,Z519⟩,⟨(R Z1412 u89 89),Z5263,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2237,(R Z6184 u74 74),Z2237,Z2237⟩,⟨(R Z3130 u57 57),(R (R (R Z7239 u25 25) u74 74) u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4427,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1624 u127 127),(R Z5505 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u112 Z2377 112),Z6426,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7409,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z161,Z3699,(R (R Z7699 u25 25) u89 89),Z161⟩,⟨Z989,Z4906,Z989,Z989⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5779,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2671,(R (R Z6837 u25 25) u89 89),Z2671,Z2671⟩⟩,⟨⟨Z332,Z3875,Z332,Z332⟩,⟨(R u32 Z1215 32),Z5141,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2116,Z6030,Z2116,Z2116⟩,⟨Z2993,(R (R Z7071 u25 25) u89 89),Z2993,Z2993⟩⟩,⟨⟨Z556,Z4159,Z556,Z556⟩,⟨(R u96 Z1451 96),Z5305,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),Z6240,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3206 u118 118),(R (R (R Z7267 u37 37) u74 74) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z723 u74 74),Z4527,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1652 96),(R Z5586 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),(R (R Z6526 u25 25) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3439,(R Z7453 u37 37),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z185,Z3763,(R (R (R Z7718 u25 25) u89 89) u118 118),Z185⟩,⟨Z1025,Z4959,Z1025,Z1025⟩,⟨(R (R Z1998 u37 37) u55 55),(R Z5837 u127 127),(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨Z2748,(R Z6908 u74 74),Z2748,Z2748⟩⟩,⟨⟨Z357,Z3981,Z357,Z357⟩,⟨Z1327,Z5185,Z1327,Z1327⟩,⟨Z2168,Z6076,Z2168,Z2168⟩,⟨Z3045,(R (R (R Z7123 u25 25) u89 89) u118 118),Z3045,Z3045⟩⟩,⟨⟨Z611,Z4235,Z611,Z611⟩,⟨(R u32 Z1523 32),(R Z5362 u127 127),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,Z6300,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7321 u25 25) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z761,Z4615,Z761,Z761⟩,⟨(R u98 Z1756 98),Z5668,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2474 112),(R Z6608 u37 37),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3498,Z7499,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z262,Z3814,Z7776,Z262⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z5056 u127 127),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u119 Z2022 119),(R Z5871 u127 127),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2853,(R (R Z6983 u25 25) u89 89),Z2853,Z2853⟩⟩,⟨⟨Z401,Z4039,Z401,Z401⟩,⟨Z1380,Z5235,Z1380,Z1380⟩,⟨Z2217,(R (R Z6126 u25 25) u89 89),Z2217,Z2217⟩,⟨Z3086,Z7157,Z3086,Z3086⟩⟩,⟨⟨(R Z640 u9 9),Z4331,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1561 96),Z5408,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2344,Z6352,Z2344,Z2344⟩,⟨Z3341,Z7367,Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4717 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1798,Z5699,Z1798,Z1798⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6688 u118 118),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3542,(R Z7544 u37 37),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3589,(R (R Z7582 u25 25) u89 89),(R u1 Z14 1)⟩,⟨(R (R Z906 u2 2) u50 50),Z4745,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1812 u97 97),Z5705,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2550 113),(R Z6740 u37 37),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z270 u2 2),Z3828,(R Z7782 u118 118),(R Z270 u2 2)⟩,⟨(R Z1116 u21 21),Z5061,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2038 48),Z5942,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2873 119),(R (R Z6989 u25 25) u89 89),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u65 Z447 65),Z4051,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5247,Z1395,Z1395⟩,⟨Z2225,Z6146,Z2225,Z2225⟩,⟨Z3101,(R (R (R Z7204 u25 25) u74 74) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z650,Z4359,Z650,Z650⟩,⟨(R u32 Z1578 32),Z5415,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),Z6392,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3372,(R Z7374 u37 37),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,Z7620,(R u65 Z125 65)⟩,⟨(R (R Z962 u3 3) u51 51),(R Z4848 u127 127),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1854,(R Z5746 u127 127),Z1854,Z1854⟩,⟨Z2628,Z6811,Z2628,Z2628⟩⟩,⟨⟨Z308,Z3859,(R Z7824 u118 118),Z308⟩,⟨(R u85 Z1185 85),Z5097,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2076 112),Z5996,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7040 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4111,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5272,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,(R (R Z6204 u37 37) u74 74),Z2242,Z2242⟩,⟨(R Z3156 u117 117),(R (R (R Z7245 u25 25) u74 74) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z679,Z4463,Z679,Z679⟩,⟨(R u32 Z1636 32),Z5537,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),(R (R (R Z6501 u25 25) u37 37) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,Z7420,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z174,Z3710,(R (R (R Z7705 u25 25) u37 37) u89 89),Z174⟩,⟨Z999,(R Z4920 u127 127),Z999,Z999⟩,⟨(R (R Z1946 u34 34) u37 37),(R Z5806 u127 127),(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨Z2676,(R Z6857 u37 37),Z2676,Z2676⟩⟩,⟨⟨Z344,Z3880,Z344,Z344⟩,⟨(R u96 Z1229 96),(R Z5147 u127 127),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2133 u97 97),Z6040,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2998,Z7086,Z2998,Z2998⟩⟩,⟨⟨Z563,Z4179,Z563,Z563⟩,⟨Z1463,Z5330,Z1463,Z1463⟩,⟨(R u112 Z2281 112),(R Z6264 u37 37),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3233 u55 55),(R (R Z7296 u25 25) u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z738,Z4571,Z738,Z738⟩,⟨(R u96 Z1657 96),(R Z5624 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),(R Z6582 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,(R Z7462 u37 37),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z190,Z3773,(R (R (R Z7725 u25 25) u89 89) u118 118),Z190⟩,⟨Z1031,Z4994,Z1031,Z1031⟩,⟨(R u119 Z2009 119),(R Z5856 u127 127),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2756 u50 50),Z6945,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z375,Z3995,Z375,Z375⟩,⟨(R (R Z1354 u74 74) u89 89),Z5194,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2189,Z6092,Z2189,Z2189⟩,⟨(R Z3050 u127 127),Z7138,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z617 u74 74),Z4267,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1534 32),Z5374,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,(R Z6320 u37 37),Z2332,Z2332⟩,⟨Z3323,Z7330,Z3323,Z3323⟩⟩,⟨⟨Z773,Z4643,Z773,Z773⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5679 u127 127),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u112 Z2479 112),Z6646,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3506,(R (R (R Z7517 u25 25) u89 89) u118 118),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R (R Z7587 u25 25) u89 89),(R u65 Z25 65)⟩,⟨Z921,Z4763,Z921,Z921⟩,⟨(R Z1817 u97 97),Z5713,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2557 113),(R Z6755 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z287,Z3832,(R Z7797 u37 37),Z287⟩,⟨(R u85 Z1122 85),Z5067,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2047 48),Z5958,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2924 113),Z7002,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z472,Z4063,Z472,Z472⟩,⟨Z1405,Z5255,Z1405,Z1405⟩,⟨Z2229,Z6166,Z2229,Z2229⟩,⟨Z3107,(R Z7214 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z657,Z4387,Z657,Z657⟩,⟨(R u32 Z1582 32),Z5441,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R (R Z6406 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3380,Z7385,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,(R Z7625 u118 118),(R u65 Z129 65)⟩,⟨Z971,Z4891,Z971,Z971⟩,⟨(R u98 Z1859 98),(R Z5752 u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2648,Z6817,Z2648,Z2648⟩⟩,⟨⟨Z315,Z3863,Z315,Z315⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5116,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6006,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2982,(R (R Z7048 u74 74) u118 118),Z2982,Z2982⟩⟩,⟨⟨Z543,Z4121,Z543,Z543⟩,⟨(R u32 Z1431 32),Z5287,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3175,(R Z7258 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z694,Z4475,Z694,Z694⟩,⟨(R u96 Z1645 96),Z5548,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),(R (R Z6506 u25 25) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3428,(R (R (R Z7436 u25 25) u37 37) u89 89),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z178,Z3741,(R (R (R Z7710 u25 25) u37 37) u89 89),Z178⟩,⟨Z1015,Z4926,Z1015,Z1015⟩,⟨(R u98 Z1955 98),(R Z5816 u127 127),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2680,(R Z6862 u37 37),Z2680,Z2680⟩⟩,⟨⟨(R Z348 u69 69),Z3884,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1238 96),Z5167,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2146,Z6050,Z2146,Z2146⟩,⟨Z3009,(R Z7102 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z568,Z4197,Z568,Z568⟩,⟨(R u85 Z1500 85),Z5338,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2295,(R Z6276 u118 118),Z2295,Z2295⟩,⟨Z3264,(R (R Z7309 u25 25) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z742,(R Z4585 u127 127),Z742,Z742⟩,⟨(R u98 Z1749 98),(R Z5649 u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2457 48),Z6596,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3465,(R Z7474 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3797,(R (R Z7732 u25 25) u89 89),(R u1 Z195 1)⟩,⟨Z1038,(R Z5001 u127 127),Z1038,Z1038⟩,⟨(R u119 Z2015 119),(R Z5861 u127 127),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2832 119),(R (R Z6960 u25 25) u89 89),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z380,Z4015,Z380,Z380⟩,⟨(R (R Z1358 u74 74) u89 89),Z5202,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2201,(R Z6104 u74 74),Z2201,Z2201⟩,⟨Z3067,Z7144,Z3067,Z3067⟩⟩,⟨⟨Z622,Z4299,Z622,Z622⟩,⟨(R u96 Z1548 96),(R Z5381 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,(R Z6332 u118 118),Z2336,Z2336⟩,⟨Z3327,(R (R Z7346 u25 25) u89 89),Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4667,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1786 u51 51),(R Z5686 u127 127),(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2483 112),Z6662,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3515,(R Z7531 u37 37),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3620,(R Z7605 u37 37),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z931 u81 81),Z4778,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1843,Z5732,Z1843,Z1843⟩,⟨(R u113 Z2604 113),Z6780,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z291,Z3849,(R Z7802 u37 37),Z291⟩,⟨(R u85 Z1129 85),Z5071,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2061 112),Z5966,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2936 113),(R Z7010 u37 37),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4075,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1409 u89 89),Z5260,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2233,(R Z6176 u74 74),Z2233,Z2233⟩,⟨Z3115,(R Z7221 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R Z666 u69 69),Z4407,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1603 96),(R Z5480 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),(R Z6418 u37 37),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3390,Z7398,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z158,Z3680,Z7632,Z158⟩,⟨(R Z985 u81 81),(R Z4903 u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1899,Z5775,Z1899,Z1899⟩,⟨Z2664,(R (R Z6833 u25 25) u89 89),Z2664,Z2664⟩⟩,⟨⟨(R Z322 u3 3),Z3870,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1209 32),Z5135,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2112,Z6024,Z2112,Z2112⟩,⟨Z2988,(R (R Z7057 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z548,Z4139,Z548,Z548⟩,⟨(R u96 Z1445 96),Z5300,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),(R Z6230 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3184,(R Z7264 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R Z719 u74 74),Z4499,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1649 96),Z5581,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z6516 u25 25) u89 89) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3434,(R (R Z7441 u25 25) u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z182,Z3760,(R (R Z7715 u25 25) u89 89),Z182⟩,⟨Z1021,Z4940,Z1021,Z1021⟩,⟨(R u98 Z1968 98),(R Z5834 u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2737,(R Z6893 u37 37),Z2737,Z2737⟩⟩,⟨⟨Z353,Z3975,Z353,Z353⟩,⟨(R u96 Z1245 96),(R Z5182 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2162 u34 34),Z6066,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7120 u25 25) u37 37) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z599,Z4223,Z599,Z599⟩,⟨(R u85 Z1512 85),Z5357,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2317 u37 37),Z6292,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7317,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z747,Z4607,Z747,Z747⟩,⟨(R u98 Z1753 98),Z5660,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u48 Z2471 48),(R Z6601 u37 37),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3493,Z7494,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z249,Z3810,(R Z7773 u37 37),Z249⟩,⟨(R u85 Z1070 85),(R Z5046 u127 127),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u119 Z2019 119),(R Z5868 u127 127),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R u119 (R Z2837 u117 117) 119) u127 127),(R Z6966 u118 118),(R (R u119 (R Z2837 u117 117) 119) u127 127),(R (R u119 (R Z2837 u117 117) 119) u127 127)⟩⟩,⟨⟨Z392,Z4027,Z392,Z392⟩,⟨Z1370,Z5224,Z1370,Z1370⟩,⟨Z2205,Z6118,Z2205,Z2205⟩,⟨Z3077,(R Z7150 u37 37),Z3077,Z3077⟩⟩,⟨⟨Z633,Z4315,Z633,Z633⟩,⟨(R u96 Z1558 96),Z5404,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,Z6346,Z2341,Z2341⟩,⟨Z3335,(R (R Z7352 u25 25) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4689 u127 127),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5695,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u49 Z2500 49),(R Z6680 u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3533,(R Z7540 u37 37),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3647,(R Z7611 u37 37),(R u65 Z115 65)⟩,⟨Z936,Z4836,Z936,Z936⟩,⟨(R u98 Z1847 98),(R Z5742 u127 127),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6798 u37 37),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R Z296 u69 69),Z3855,(R (R Z7810 u37 37) u118 118),(R Z296 u69 69)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5078,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2070 112),Z5974,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,(R Z7022 u118 118),Z2959,Z2959⟩⟩,⟨⟨Z522,Z4087,Z522,Z522⟩,⟨Z1413,Z5264,Z1413,Z1413⟩,⟨Z2238,(R (R (R Z6190 u25 25) u74 74) u89 89),Z2238,Z2238⟩,⟨Z3141,(R (R (R (R Z7240 u25 25) u37 37) u74 74) u89 89),Z3141,Z3141⟩⟩,⟨⟨Z671,Z4435,Z671,Z671⟩,⟨(R u32 Z1627 32),(R Z5507 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),Z6440,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,Z7410,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3703,(R (R (R Z7700 u25 25) u89 89) u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨Z991,Z4909,Z991,Z991⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5784,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2672,(R (R Z6838 u25 25) u89 89),Z2672,Z2672⟩⟩,⟨⟨Z333,Z3876,Z333,Z333⟩,⟨(R u32 Z1216 32),Z5143,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2119,Z6032,Z2119,Z2119⟩,⟨Z2994,Z7073,Z2994,Z2994⟩⟩,⟨⟨Z559,Z4163,Z559,Z559⟩,⟨(R u96 Z1452 96),(R Z5306 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),Z6244,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3208 u118 118),(R (R Z7269 u37 37) u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z724,Z4535,Z724,Z724⟩,⟨(R u96 Z1653 96),Z5592,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),(R (R Z6528 u25 25) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3443,Z7454,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z186,Z3764,(R (R Z7720 u25 25) u89 89),Z186⟩,⟨Z1027,(R Z4965 u127 127),Z1027,Z1027⟩,⟨(R Z1999 u37 37),(R Z5842 u127 127),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2749,(R (R Z6909 u37 37) u74 74),Z2749,Z2749⟩⟩,⟨⟨Z359,Z3983,Z359,Z359⟩,⟨(R Z1329 u25 25),(R Z5186 u127 127),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u98 Z2170 98),Z6078,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3046 u127 127),(R (R Z7125 u25 25) u89 89),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R Z612 u74 74),Z4243,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1530 32),Z5363,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2328,(R (R Z6306 u25 25) u89 89),Z2328,Z2328⟩,⟨Z3317,Z7323,Z3317,Z3317⟩⟩,⟨⟨Z767,(R Z4617 u127 127),Z767,Z767⟩,⟨(R u98 Z1757 98),Z5669,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u112 Z2475 112),(R (R Z6612 u37 37) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3500,(R (R Z7513 u25 25) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z263,Z3816,(R Z7777 u118 118),Z263⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5057,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u119 Z2023 119),(R Z5872 u127 127),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2864 u55 55),(R (R (R Z6984 u25 25) u37 37) u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z403,Z4043,Z403,Z403⟩,⟨(R Z1381 u25 25),Z5236,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2218,(R (R Z6128 u25 25) u89 89),Z2218,Z2218⟩,⟨Z3087,(R (R (R Z7177 u25 25) u74 74) u89 89),Z3087,Z3087⟩⟩,⟨⟨(R Z643 u9 9),Z4335,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1573 32),Z5409,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,(R (R Z6358 u25 25) u89 89),Z2345,Z2345⟩,⟨Z3351,Z7368,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4719 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,Z5700,Z1799,Z1799⟩,⟨(R u113 Z2506 113),Z6712,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3564,(R Z7545 u37 37),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3613,(R (R (R Z7583 u25 25) u89 89) u118 118),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R (R Z907 u2 2) u50 50),Z4751,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R Z1813 u97 97),(R Z5706 u127 127),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6750 u74 74),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R Z272 u2 2),Z3829,Z7784,(R Z272 u2 2)⟩,⟨(R Z1119 u21 21),Z5062,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2039 48),Z5946,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2876 119),(R (R Z6990 u25 25) u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u65 Z450 65),Z4053,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1396,Z5250,Z1396,Z1396⟩,⟨Z2226,Z6148,Z2226,Z2226⟩,⟨Z3103,(R (R Z7207 u37 37) u74 74),Z3103,Z3103⟩⟩,⟨⟨Z651,Z4363,Z651,Z651⟩,⟨(R u32 Z1579 32),(R Z5416 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),Z6394,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3373,(R Z7375 u37 37),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,Z7621,(R u65 Z126 65)⟩,⟨Z967,Z4854,Z967,Z967⟩,⟨(R u98 Z1856 98),Z5747,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2645,(R Z6813 u118 118),Z2645,Z2645⟩⟩,⟨⟨Z309,Z3860,Z7831,Z309⟩,⟨(R u85 Z1186 85),(R Z5101 u127 127),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2083,(R Z5997 u37 37),Z2083,Z2083⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7042 u25 25) u74 74) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z539,Z4113,Z539,Z539⟩,⟨(R u32 Z1425 32),Z5274,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2243 48),(R Z6208 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3157 u117 117) u127 127),(R (R (R Z7246 u25 25) u74 74) u89 89),(R (R Z3157 u117 117) u127 127),(R (R Z3157 u117 117) u127 127)⟩⟩,⟨⟨Z680,(R Z4465 u127 127),Z680,Z680⟩,⟨(R u32 Z1642 32),Z5540,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z6502 u25 25) u37 37) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3418,Z7421,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z175,Z3715,(R (R (R Z7706 u25 25) u37 37) u89 89),Z175⟩,⟨Z1005,Z4921,Z1005,Z1005⟩,⟨(R Z1950 u34 34),(R Z5810 u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2677,(R (R Z6858 u37 37) u118 118),Z2677,Z2677⟩⟩,⟨⟨Z345,Z3881,Z345,Z345⟩,⟨(R u96 Z1232 96),Z5152,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2134 u97 97),Z6042,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2999,Z7088,Z2999,Z2999⟩⟩,⟨⟨Z564,Z4183,Z564,Z564⟩,⟨Z1466,Z5335,Z1466,Z1466⟩,⟨(R u112 Z2285 112),Z6266,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3234,Z7304,Z3234,Z3234⟩⟩,⟨⟨Z739,Z4575,Z739,Z739⟩,⟨(R u96 Z1658 96),Z5625,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),(R Z6584 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3456,(R Z7465 u37 37),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z191,Z3774,(R (R (R Z7726 u25 25) u89 89) u118 118),Z191⟩,⟨Z1035,Z4996,Z1035,Z1035⟩,⟨Z2010,Z5857,Z2010,Z2010⟩,⟨(R Z2757 u50 50),Z6946,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z377,Z3999,Z377,Z377⟩,⟨(R Z1355 u89 89),Z5196,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2191,Z6094,Z2191,Z2191⟩,⟨(R Z3051 u127 127),Z7139,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z618,Z4275,Z618,Z618⟩,⟨(R u32 Z1535 32),Z5376,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,Z6322,Z2333,Z2333⟩,⟨Z3324,Z7331,Z3324,Z3324⟩⟩,⟨⟨Z774,Z4655,Z774,Z774⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5681,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u112 Z2480 112),Z6648,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3510,(R (R Z7519 u25 25) u89 89),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3617,Z7598,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z922,(R Z4767 u127 127),Z922,Z922⟩,⟨Z1818,Z5720,Z1818,Z1818⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z6756 u37 37) u74 74),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z288,Z3842,(R (R Z7798 u37 37) u118 118),Z288⟩,⟨(R u85 Z1124 85),Z5068,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2048 48),Z5960,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2927 113),Z7003,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z475,Z4065,Z475,Z475⟩,⟨Z1406,(R Z5257 u127 127),Z1406,Z1406⟩,⟨Z2230,(R Z6170 u74 74),Z2230,Z2230⟩,⟨Z3108,(R (R (R Z7216 u25 25) u74 74) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z660,Z4395,Z660,Z660⟩,⟨(R u96 Z1599 96),Z5448,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),(R (R Z6407 u25 25) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3382,Z7387,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3674,(R Z7626 u118 118),(R u65 Z130 65)⟩,⟨Z972,(R Z4893 u127 127),Z972,Z972⟩,⟨(R u98 Z1860 98),(R Z5760 u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6830 u25 25) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z316,Z3864,Z316,Z316⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5122,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6008,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2984,(R Z7051 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z544,Z4123,Z544,Z544⟩,⟨(R u32 Z1432 32),Z5292,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),(R Z6224 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3176,(R Z7259 u74 74),Z3176,Z3176⟩⟩,⟨⟨Z695,Z4477,Z695,Z695⟩,⟨(R u96 Z1646 96),Z5573,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),(R (R Z6508 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3430,(R (R Z7437 u25 25) u89 89),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z179,Z3756,(R (R (R Z7711 u25 25) u37 37) u89 89),Z179⟩,⟨Z1017,Z4931,Z1017,Z1017⟩,⟨(R u98 Z1957 98),Z5820,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2686 49),Z6888,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z349 u69 69),Z3885,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1241 96),Z5172,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2157 u34 34),Z6052,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3018,Z7105,Z3018,Z3018⟩⟩,⟨⟨Z588,Z4199,Z588,Z588⟩,⟨(R u85 Z1501 85),(R Z5339 u127 127),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2301,Z6286,Z2301,Z2301⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7312 u37 37),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z743,(R Z4587 u127 127),Z743,Z743⟩,⟨(R u98 Z1750 98),(R Z5652 u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u48 Z2458 48),Z6597,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3488,Z7478,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3799,(R Z7769 u37 37),(R u1 Z199 1)⟩,⟨Z1039,Z5007,Z1039,Z1039⟩,⟨Z2016,(R Z5862 u127 127),Z2016,Z2016⟩,⟨(R (R u119 (R Z2834 u117 117) 119) u127 127),Z6962,(R (R u119 (R Z2834 u117 117) 119) u127 127),(R (R u119 (R Z2834 u117 117) 119) u127 127)⟩⟩,⟨⟨Z385,Z4017,Z385,Z385⟩,⟨(R Z1359 u74 74),Z5203,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2202,Z6106,Z2202,Z2202⟩,⟨Z3073,(R Z7145 u37 37),Z3073,Z3073⟩⟩,⟨⟨Z626,Z4303,Z626,Z626⟩,⟨(R u96 Z1549 96),(R Z5389 u127 127),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,Z6338,Z2338,Z2338⟩,⟨Z3328,(R (R (R Z7348 u25 25) u89 89) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4671 u127 127),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1787 u3 3),(R Z5692 u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2484 112),Z6664,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3527,Z7532,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3642,(R Z7606 u37 37),(R u65 Z67 65)⟩,⟨(R Z932 u81 81),Z4779,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1844 u34 34),Z5733,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2605 113),(R (R Z6782 u25 25) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z293,Z3852,(R (R Z7803 u37 37) u118 118),Z293⟩,⟨(R Z1147 u118 118),(R Z5072 u127 127),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2064 112),Z5968,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2942 u89 89),(R Z7013 u37 37),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z512,Z4079,Z512,Z512⟩,⟨(R Z1410 u89 89),Z5261,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2235,(R Z6178 u74 74),Z2235,Z2235⟩,⟨Z3119,(R (R Z7222 u74 74) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R Z668 u69 69),Z4415,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1604 96),Z5496,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),(R Z6420 u37 37),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3392,(R (R Z7400 u25 25) u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z159,Z3684,(R (R (R Z7697 u25 25) u37 37) u89 89),Z159⟩,⟨(R Z986 u81 81),Z4904,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5776,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2668,(R (R (R Z6834 u25 25) u89 89) u118 118),Z2668,Z2668⟩⟩,⟨⟨(R Z323 u3 3),Z3873,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1210 32),(R Z5137 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2113,Z6026,Z2113,Z2113⟩,⟨Z2990,(R Z7060 u37 37),Z2990,Z2990⟩⟩,⟨⟨Z550,Z4147,Z550,Z550⟩,⟨(R u96 Z1446 96),Z5303,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),Z6234,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3190,(R (R Z7265 u37 37) u74 74),Z3190,Z3190⟩⟩,⟨⟨(R Z720 u74 74),Z4507,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1650 96),(R Z5583 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),(R (R Z6522 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3436,(R (R Z7442 u25 25) u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z183,Z3761,(R (R Z7716 u25 25) u89 89),Z183⟩,⟨Z1023,Z4946,Z1023,Z1023⟩,⟨(R Z1974 u118 118),Z5835,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2742,Z6900,Z2742,Z2742⟩⟩,⟨⟨Z354,Z3977,Z354,Z354⟩,⟨(R u96 Z1247 96),Z5183,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2164 98),Z6068,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3035,(R (R Z7121 u25 25) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z600,Z4227,Z600,Z600⟩,⟨(R Z1515 u89 89),Z5359,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2319 u37 37),Z6294,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7318,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z748,Z4609,Z748,Z748⟩,⟨(R u98 Z1754 98),Z5661,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u112 Z2472 112),(R Z6602 u37 37),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3495,Z7495,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z255,Z3811,(R Z7774 u37 37),Z255⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z5053 u127 127),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u119 Z2020 119),Z5869,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R u119 (R Z2839 u117 117) 119) u127 127),Z6969,(R (R u119 (R Z2839 u117 117) 119) u127 127),(R (R u119 (R Z2839 u117 117) 119) u127 127)⟩⟩,⟨⟨Z398,Z4031,Z398,Z398⟩,⟨Z1377,Z5229,Z1377,Z1377⟩,⟨Z2208,Z6120,Z2208,Z2208⟩,⟨Z3078,(R Z7153 u118 118),Z3078,Z3078⟩⟩,⟨⟨Z634,Z4319,Z634,Z634⟩,⟨(R u96 Z1559 96),Z5405,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,Z6348,Z2342,Z2342⟩,⟨Z3337,(R Z7362 u37 37),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4711,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,Z5696,Z1796,Z1796⟩,⟨(R u49 Z2501 49),(R Z6684 u118 118),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3539,(R (R Z7541 u37 37) u118 118),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3649,(R Z7613 u118 118),(R u65 Z116 65)⟩,⟨Z941,Z4839,Z941,Z941⟩,⟨(R u98 Z1848 98),Z5743,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2615 113),(R (R Z6807 u25 25) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z298 u69 69),Z3856,(R Z7815 u37 37),(R Z298 u69 69)⟩,⟨(R u85 Z1175 85),Z5083,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2071 112),Z5978,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,Z7026,Z2962,Z2962⟩⟩,⟨⟨Z531,Z4089,Z531,Z531⟩,⟨(R u32 Z1414 32),Z5265,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2239,(R (R (R Z6192 u25 25) u74 74) u89 89),Z2239,Z2239⟩,⟨(R (R Z3152 u117 117) u127 127),(R (R (R Z7241 u25 25) u74 74) u89 89),(R (R Z3152 u117 117) u127 127),(R (R Z3152 u117 117) u127 127)⟩⟩,⟨⟨Z676,Z4443,Z676,Z676⟩,⟨(R u32 Z1628 32),(R Z5508 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),Z6444,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,(R (R Z7412 u25 25) u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3704,(R (R Z7702 u25 25) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z992,Z4910,Z992,Z992⟩,⟨Z1924,(R Z5785 u127 127),Z1924,Z1924⟩,⟨Z2673,(R Z6848 u37 37),Z2673,Z2673⟩⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,⟨(R u32 Z1218 32),Z5144,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2121,(R Z6034 u74 74),Z2121,Z2121⟩,⟨Z2995,Z7081,Z2995,Z2995⟩⟩,⟨⟨Z560,Z4167,Z560,Z560⟩,⟨(R u96 Z1456 96),(R Z5309 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),(R (R Z6250 u25 25) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3210 u118 118),(R (R Z7270 u37 37) u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z735,Z4543,Z735,Z735⟩,⟨(R u96 Z1654 96),Z5596,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),(R (R Z6532 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3445,Z7455,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z187,Z3765,(R (R Z7721 u25 25) u89 89),Z187⟩,⟨Z1028,Z4979,Z1028,Z1028⟩,⟨Z2004,(R Z5849 u127 127),Z2004,Z2004⟩,⟨Z2750,(R (R Z6921 u25 25) u89 89),Z2750,Z2750⟩⟩,⟨⟨Z365,Z3987,Z365,Z365⟩,⟨Z1333,(R Z5189 u127 127),Z1333,Z1333⟩,⟨(R u98 Z2176 98),Z6080,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3047 u127 127),(R (R Z7126 u25 25) u89 89),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z613 u74 74),Z4247,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1531 32),Z5368,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,(R (R Z6308 u25 25) u89 89),Z2329,Z2329⟩,⟨Z3319,Z7325,Z3319,Z3319⟩⟩,⟨⟨Z768,(R Z4619 u127 127),Z768,Z768⟩,⟨(R u98 Z1758 98),(R Z5671 u127 127),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u112 Z2476 112),(R Z6624 u37 37),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3501,(R (R (R Z7514 u25 25) u37 37) u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z267,Z3817,Z7779,Z267⟩,⟨Z1095,Z5058,Z1095,Z1095⟩,⟨Z2025,Z5874,Z2025,Z2025⟩,⟨(R Z2865 u55 55),(R (R Z6985 u25 25) u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z404,(R Z4045 u127 127),Z404,Z404⟩,⟨(R Z1384 u25 25),Z5241,(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨Z2219,Z6134,Z2219,Z2219⟩,⟨Z3088,(R (R (R Z7191 u25 25) u74 74) u89 89),Z3088,Z3088⟩⟩,⟨⟨(R Z644 u9 9),Z4339,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1575 32),Z5412,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2346,Z6378,Z2346,Z2346⟩,⟨Z3352,(R Z7370 u37 37),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4723,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1800,(R Z5701 u127 127),Z1800,Z1800⟩,⟨(R u113 Z2508 113),Z6718,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3566,(R (R Z7579 u25 25) u89 89),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R (R Z7585 u25 25) u89 89),(R u65 Z19 65)⟩,⟨(R (R Z908 u2 2) u50 50),Z4756,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R Z1814 u97 97),(R Z5707 u127 127),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2552 113),(R Z6751 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z284,Z3830,Z7786,Z284⟩,⟨(R Z1120 u21 21),Z5063,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u48 Z2044 48),Z5954,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2892 u118 118),(R (R Z6991 u25 25) u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4055,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1403,Z5252,Z1403,Z1403⟩,⟨Z2227,(R Z6152 u118 118),Z2227,Z2227⟩,⟨Z3104,(R Z7209 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z654,Z4371,Z654,Z654⟩,⟨(R u32 Z1580 32),(R Z5417 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6396,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3375,(R Z7376 u37 37),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3658,Z7622,(R u65 Z127 65)⟩,⟨Z968,Z4865,Z968,Z968⟩,⟨(R u98 Z1857 98),(R Z5749 u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2646,Z6815,Z2646,Z2646⟩⟩,⟨⟨Z310,Z3861,Z310,Z310⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5104,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z2084,(R Z5999 u37 37),Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7044 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z541,Z4115,Z541,Z541⟩,⟨(R u32 Z1426 32),Z5280,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z6212 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,(R (R (R Z7247 u25 25) u74 74) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z688,(R Z4467 u127 127),Z688,Z688⟩,⟨(R u96 Z1643 96),(R Z5541 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z6503 u25 25) u37 37) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3424,Z7422,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z176,Z3737,(R (R (R (R Z7707 u25 25) u37 37) u89 89) u118 118),Z176⟩,⟨Z1008,Z4924,Z1008,Z1008⟩,⟨(R u98 Z1951 98),(R Z5813 u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2678,(R Z6860 u37 37),Z2678,Z2678⟩⟩,⟨⟨Z346,Z3882,Z346,Z346⟩,⟨(R u96 Z1235 96),Z5160,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2135 u97 97),Z6046,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3005,Z7092,Z3005,Z3005⟩⟩,⟨⟨Z565,(R Z4187 u127 127),Z565,Z565⟩,⟨(R (R Z1488 u21 21) u25 25),Z5336,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2286 112),Z6268,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3235 u55 55),Z7305,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z740,Z4579,Z740,Z740⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5629,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2436 112),Z6592,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3460,(R Z7466 u37 37),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z192,Z3793,(R (R Z7730 u25 25) u89 89),Z192⟩,⟨Z1036,Z4997,Z1036,Z1036⟩,⟨(R u119 Z2013 119),(R Z5859 u127 127),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2759 u50 50),(R (R Z6948 u25 25) u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z378,Z4001,Z378,Z378⟩,⟨(R (R Z1356 u74 74) u89 89),Z5197,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2193,Z6098,Z2193,Z2193⟩,⟨Z3052,(R Z7140 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z620,Z4279,Z620,Z620⟩,⟨(R u96 Z1546 96),Z5377,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,Z6328,Z2334,Z2334⟩,⟨Z3325,(R (R Z7344 u25 25) u89 89),Z3325,Z3325⟩⟩,⟨⟨Z775,Z4659,Z775,Z775⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5683,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u112 Z2481 112),Z6652,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3512,(R (R Z7520 u25 25) u89 89),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3618,(R Z7600 u118 118),(R u65 Z62 65)⟩,⟨Z923,Z4772,Z923,Z923⟩,⟨Z1824,(R Z5724 u127 127),Z1824,Z1824⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6758 u74 74),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z289,Z3847,(R Z7800 u37 37),Z289⟩,⟨(R u85 Z1126 85),Z5069,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2050 48),(R Z5962 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),Z7008,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z478,Z4067,Z478,Z478⟩,⟨(R Z1407 u89 89),Z5258,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2231,(R Z6172 u74 74),Z2231,Z2231⟩,⟨Z3109,(R Z7218 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z663,Z4397,Z663,Z663⟩,⟨(R u96 Z1600 96),(R Z5453 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),(R (R Z6408 u25 25) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,(R Z7389 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z139,Z3675,Z7630,Z139⟩,⟨(R Z983 u81 81),(R Z4900 u127 127),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1863,Z5764,Z1863,Z1863⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6831 u25 25) u37 37) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3866,Z320,Z320⟩,⟨(R u119 Z1193 119),(R Z5126 u127 127),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6012 u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2985,(R Z7052 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z545,Z4131,Z545,Z545⟩,⟨(R u96 Z1440 96),Z5293,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2255 48),(R Z6226 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,(R Z7262 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z697,Z4493,Z697,Z697⟩,⟨(R u96 Z1647 96),Z5574,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),(R (R Z6510 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3432,(R (R Z7438 u25 25) u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z180,Z3758,(R (R Z7712 u25 25) u89 89),Z180⟩,⟨Z1018,Z4932,Z1018,Z1018⟩,⟨Z1959,Z5821,Z1959,Z1959⟩,⟨(R (R (R Z2705 u21 21) u37 37) u55 55),(R (R Z6890 u25 25) u89 89),(R (R (R Z2705 u21 21) u37 37) u55 55),(R (R (R Z2705 u21 21) u37 37) u55 55)⟩⟩,⟨⟨(R Z350 u69 69),Z3886,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1242 96),Z5173,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2158 u34 34),(R (R Z6058 u25 25) u89 89),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7106,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z590,Z4203,Z590,Z590⟩,⟨(R u85 Z1506 85),Z5345,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2314,Z6288,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7314,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z745,Z4597,Z745,Z745⟩,⟨(R u98 Z1751 98),Z5657,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u48 Z2461 48),Z6598,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3489,(R (R Z7490 u25 25) u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3800,(R Z7770 u37 37),(R u1 Z205 1)⟩,⟨Z1040,(R Z5028 u127 127),Z1040,Z1040⟩,⟨(R u119 Z2017 119),Z5863,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R u119 (R Z2835 u117 117) 119) u127 127),(R Z6963 u37 37),(R (R u119 (R Z2835 u117 117) 119) u127 127),(R (R u119 (R Z2835 u117 117) 119) u127 127)⟩⟩,⟨⟨Z386,Z4023,Z386,Z386⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨Z2203,Z6108,Z2203,Z2203⟩,⟨Z3074,(R Z7146 u37 37),Z3074,Z3074⟩⟩,⟨⟨Z627,Z4307,Z627,Z627⟩,⟨(R u96 Z1556 96),Z5393,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,Z6340,Z2339,Z2339⟩,⟨Z3331,(R (R Z7350 u25 25) u89 89),Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4677,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5693,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2485 112),Z6668,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3528,Z7533,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3644,(R (R Z7607 u37 37) u118 118),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z933 u81 81),Z4787,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u98 Z1845 98),Z5738,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6793,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R Z294 u69 69),Z3853,(R Z7805 u37 37),(R Z294 u69 69)⟩,⟨Z1148,Z5075,Z1148,Z1148⟩,⟨(R u112 Z2065 112),Z5970,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,(R Z7014 u37 37),Z2946,Z2946⟩⟩,⟨⟨Z518,Z4083,Z518,Z518⟩,⟨Z1411,Z5262,Z1411,Z1411⟩,⟨Z2236,(R Z6182 u74 74),Z2236,Z2236⟩,⟨Z3121,(R Z7225 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R Z669 u69 69),(R Z4417 u127 127),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1606 96),(R Z5498 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),Z6424,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3393,Z7404,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z160,Z3697,(R (R Z7698 u25 25) u89 89),Z160⟩,⟨(R Z988 u81 81),Z4905,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z5778 u127 127),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2669,(R (R Z6836 u25 25) u89 89),Z2669,Z2669⟩⟩,⟨⟨(R Z326 u3 3),Z3874,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1212 32),Z5140,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2115,Z6028,Z2115,Z2115⟩,⟨Z2991,Z7069,Z2991,Z2991⟩⟩,⟨⟨Z551,Z4155,Z551,Z551⟩,⟨(R u96 Z1450 96),Z5304,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),Z6238,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3205 u118 118),(R (R Z7266 u37 37) u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z721,(R Z4509 u127 127),Z721,Z721⟩,⟨(R u96 Z1651 96),(R Z5585 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),(R (R Z6524 u25 25) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3437,(R (R Z7443 u25 25) u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z184,Z3762,(R (R Z7717 u25 25) u89 89),Z184⟩,⟨Z1024,Z4953,Z1024,Z1024⟩,⟨Z1977,(R Z5836 u127 127),Z1977,Z1977⟩,⟨Z2743,(R (R (R Z6906 u25 25) u74 74) u89 89),Z2743,Z2743⟩⟩,⟨⟨Z356,Z3979,Z356,Z356⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨(R u98 Z2167 98),Z6074,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3041,(R (R Z7122 u25 25) u89 89),Z3041,Z3041⟩⟩,⟨⟨Z601,Z4229,Z601,Z601⟩,⟨(R u32 Z1522 32),Z5360,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,Z6298,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7319,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z749,Z4611,Z749,Z749⟩,⟨(R u98 Z1755 98),Z5664,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u112 Z2473 112),(R Z6603 u37 37),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3496,Z7498,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z261,Z3813,(R Z7775 u37 37),Z261⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z5055 u127 127),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2021,(R Z5870 u127 127),Z2021,Z2021⟩,⟨Z2840,Z6970,Z2840,Z2840⟩⟩,⟨⟨Z400,Z4035,Z400,Z400⟩,⟨Z1379,Z5230,Z1379,Z1379⟩,⟨Z2209,(R (R Z6125 u25 25) u89 89),Z2209,Z2209⟩,⟨Z3080,Z7155,Z3080,Z3080⟩⟩,⟨⟨(R Z639 u9 9),Z4327,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1560 96),(R Z5407 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2343,Z6350,Z2343,Z2343⟩,⟨Z3339,Z7363,Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4715,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1797,(R Z5697 u127 127),Z1797,Z1797⟩,⟨(R u49 Z2504 49),(R Z6686 u118 118),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3540,(R Z7543 u37 37),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3651,Z7616,(R u65 Z117 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4843,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1850,Z5744,Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6809,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z299,Z3857,(R Z7817 u37 37),Z299⟩,⟨(R u85 Z1177 85),Z5089,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2073 112),Z5980,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,Z7035,Z2965,Z2965⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4103,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z5266,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2240,(R Z6198 u74 74),Z2240,Z2240⟩,⟨(R (R Z3153 u117 117) u127 127),(R (R (R Z7242 u25 25) u74 74) u89 89),(R (R Z3153 u117 117) u127 127),(R (R Z3153 u117 117) u127 127)⟩⟩,⟨⟨Z677,Z4455,Z677,Z677⟩,⟨(R u32 Z1629 32),Z5526,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),(R (R Z6498 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,Z7417,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z172,Z3706,(R (R Z7703 u25 25) u89 89),Z172⟩,⟨Z993,Z4915,Z993,Z993⟩,⟨Z1940,(R Z5787 u127 127),Z1940,Z1940⟩,⟨Z2674,Z6849,Z2674,Z2674⟩⟩,⟨⟨Z336,Z3878,Z336,Z336⟩,⟨(R u32 Z1219 32),Z5145,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2130 u97 97),(R Z6036 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2996,Z7082,Z2996,Z2996⟩⟩,⟨⟨Z561,Z4171,Z561,Z561⟩,⟨(R u96 Z1457 96),(R Z5311 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),(R (R Z6252 u25 25) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3224,(R (R Z7271 u37 37) u74 74),Z3224,Z3224⟩⟩,⟨⟨Z736,Z4547,Z736,Z736⟩,⟨(R u96 Z1655 96),(R Z5597 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z6576,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3446,Z7458,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z188,Z3767,(R (R Z7722 u25 25) u89 89),Z188⟩,⟨Z1029,Z4985,Z1029,Z1029⟩,⟨(R u119 Z2006 119),(R Z5852 u127 127),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2754,Z6933,Z2754,Z2754⟩⟩,⟨⟨Z366,Z3991,Z366,Z366⟩,⟨Z1348,(R Z5191 u127 127),Z1348,Z1348⟩,⟨(R u98 Z2179 98),(R Z6082 u118 118),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3048 u127 127),(R (R Z7127 u25 25) u89 89),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z614 u74 74),Z4255,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1532 32),Z5369,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,Z6314,Z2330,Z2330⟩,⟨Z3320,(R Z7327 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z771,Z4625,Z771,Z771⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5674,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u112 Z2477 112),Z6632,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3503,(R (R Z7515 u25 25) u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3823,Z7780,(R Z268 u2 2)⟩,⟨Z1113,Z5059,Z1113,Z1113⟩,⟨(R u48 Z2032 48),Z5930,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2866,(R (R Z6986 u25 25) u89 89),Z2866,Z2866⟩⟩,⟨⟨Z405,(R Z4047 u127 127),Z405,Z405⟩,⟨Z1385,Z5242,Z1385,Z1385⟩,⟨Z2223,Z6136,Z2223,Z2223⟩,⟨Z3092,(R Z7193 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z645,Z4343,Z645,Z645⟩,⟨(R u32 Z1576 32),Z5413,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2347,Z6380,Z2347,Z2347⟩,⟨Z3353,(R Z7371 u37 37),Z3353,Z3353⟩⟩,⟨⟨Z883,(R Z4727 u127 127),Z883,Z883⟩,⟨Z1808,Z5702,Z1808,Z1808⟩,⟨(R u113 Z2512 113),(R (R Z6720 u25 25) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,(R (R (R Z7580 u25 25) u37 37) u89 89),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34439 ok34439)
