import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s14326 : Store4 := (node (node (node (node (node (lf 90117) (lf 3825655849) (lf 136904835899593) (lf 1146892)) (node (lf 14295670937) (lf 12819226783) (lf 2039929) (lf 108861046964236)) (node (lf 1368103) (lf 7583965201) (lf 3375405) (lf 115461874925636)) (node (lf 3288670225) (lf 1126021967399051418) (lf 3359103) (lf 3288670225))) (node (node (lf 1171591) (lf 1531963) (lf 200119438377004) (lf 107763145932836)) (node (lf 117659959279768) (lf 1728707) (lf 140204578660539) (lf 7305793436785970806798)) (node (lf 10920724719606218145828) (lf 120410953392339) (lf 3473719) (lf 134155988795496)) (node (lf 1378131176279400482) (lf 6376087639) (lf 1134992876326117404) (lf 1378131176279400482))) (node (node (lf 112711552966797) (lf 4094124061) (lf 7584211049) (lf 135253084520516)) (node (lf 10537361549) (lf 8486466154191170060422) (lf 140204310388927) (lf 108861986488346)) (node (lf 1523886) (lf 1761367) (lf 3195219) (lf 1523886)) (node (lf 12416622771) (lf 1827037) (lf 1080959575597105187) (lf 12416622771))) (node (node (lf 783713206245908614) (lf 4228341815) (lf 1135043461982748884) (lf 6124958620587021942796)) (node (lf 417827) (lf 114362968211596) (lf 3326235) (lf 9002893904764476096550)) (node (lf 11879702695) (lf 14564368585) (lf 3211631) (lf 11879702695)) (node (lf 93696104730989123407855654) (lf 16443547813) (lf 1135023662652096547) (lf 93696104730989123407855654)))) (node (node (node (lf 1597575) (lf 8120639529) (lf 9150666052579048063176) (lf 137448349712396)) (node (lf 116558702772356) (lf 1441185969646010416) (lf 136905641238745) (lf 135249326424076)) (node (lf 1324087980348203042) (lf 14027448465) (lf 3440943) (lf 9076743947946906239044)) (node (lf 11879702697) (lf 6241869901) (lf 119859854393379) (lf 11879702697))) (node (node (lf 1630343) (lf 12685107355) (lf 62129856700463) (lf 107763280150566)) (node (lf 1777817) (lf 11953868503918561476612) (lf 138555311210682) (lf 127552879132686)) (node (lf 128105521160359) (lf 119861130453186) (lf 3375425) (lf 137455463252086)) (node (lf 102266796671155) (lf 8523603999) (lf 981871586225446942) (lf 102266796671155))) (node (node (lf 918828892453707908) (lf 4094009373) (lf 132507124957360) (lf 135253218738246)) (node (lf 1302559) (lf 128106595147973) (lf 3162371) (lf 91270471270436)) (node (lf 11879686309) (lf 14564384967) (lf 3391835) (lf 11879686309)) (node (lf 12148170917) (lf 1810641) (lf 981883680853491747) (lf 12148170917))) (node (node (lf 927837191354310790) (lf 4228309023) (lf 2023543) (lf 6125012663782550487052)) (node (lf 10773096719422698307588) (lf 52232104501263) (lf 3227941) (lf 134151559610406)) (node (lf 11745419407) (lf 14564270233) (lf 3178869) (lf 11745419407)) (node (lf 12416639143) (lf 15638257863) (lf 1135026961187029027) (lf 12416639143)))) (node (node (node (lf 4630618117) (lf 16711622839) (lf 9150666052579047833768) (lf 115458251046926)) (node (lf 12282175623) (lf 1548465) (lf 1121530463204868280) (lf 90169483231246)) (node (lf 819750800968704134) (lf 16174948553) (lf 3277107) (lf 135253218738246)) (node (lf 11879686289) (lf 14832853149) (lf 927820693310300176) (lf 11879686289))) (node (node (lf 1812062219) (lf 16845889723) (lf 1648386740299874350) (lf 108863597101106)) (node (lf 10404369013426501148682) (lf 8412670172895966150788) (lf 1139548161054572732) (lf 137448483930126)) (node (lf 1044931881915957412) (lf 14832804051) (lf 3178821) (lf 1044931881915957412)) (node (lf 12483739827) (lf 14967070879) (lf 918828887084204067) (lf 12483739827))) (node (node (lf 43432789811215) (lf 12685107357) (lf 2007157) (lf 1998964)) (node (lf 10671579279) (lf 972891882211819716) (lf 3293443) (lf 9076545771971115532324)) (node (lf 12684992653) (lf 16577650899) (lf 3162467) (lf 12684992653)) (node (lf 16443187381) (lf 1892581) (lf 981896874993221667) (lf 16443187381))) (node (node (lf 114910844559501) (lf 8523341855) (lf 1684412239320891446) (lf 90169349013516)) (node (lf 125905692598437) (lf 131406606491791) (lf 3211559) (lf 9224443984833743274022)) (node (lf 16040452239) (lf 12765696389844770185242) (lf 3277175) (lf 16040452239)) (node (lf 135802505322675) (lf 16040911015) (lf 1135043453861691427) (lf 135802505322675)))) (node (node (node (lf 13221601413) (lf 12416524441) (lf 7583932461) (lf 130852219371546)) (node (lf 14429708423) (lf 581699) (lf 1702429936701104186) (lf 8781397854696597929998)) (node (lf 1035927981531652230) (lf 50033618231379) (lf 3424565) (lf 134154512400466)) (node (lf 16174686353) (lf 16980353229) (lf 1143993478645309456) (lf 16174686353))) (node (node (lf 42334217805837) (lf 16845856923) (lf 1080995317645164718) (lf 108864805060676)) (node (lf 119857371906203) (lf 1468220762355195970) (lf 69827243729007) (lf 107762474844186)) (node (lf 12550791341) (lf 16443449557) (lf 3260743) (lf 12550791341)) (node (lf 64324987412517) (lf 17114587343) (lf 1135001672419213347) (lf 64324987412517))) (node (node (lf 43433863667727) (lf 16980091061) (lf 1675407238955171892) (lf 130855977467986)) (node (lf 12819095695) (lf 1044953874766045380) (lf 3547567) (lf 130852890460196)) (node (lf 61026049777679) (lf 5973385289) (lf 3309923) (lf 61026049777679)) (node (lf 9002857885867424759972) (lf 16443580645) (lf 981897974504865827) (lf 9002857885867424759972))) (node (node (lf 114361021636748) (lf 17114325179) (lf 1144050661371723958) (lf 9002758782482003574796)) (node (lf 1026919682631073957) (lf 1071978770998018190) (lf 3326247) (lf 130853829984306)) (node (lf 3288719377) (lf 122610245066907) (lf 3219847) (lf 3288719377)) (node (lf 16577454263) (lf 1908841) (lf 84671790792716) (lf 16577454263))))) (node (node (node (node (lf 286731) (lf 3825655833) (lf 128108474212521) (lf 115458116829196)) (node (lf 14295474309) (lf 17114325167) (lf 66528440393833) (lf 115458116829196)) (node (lf 30239724216359) (lf 14027448525) (lf 3391789) (lf 130855037943876)) (node (lf 7583703081) (lf 1126020867820241050) (lf 3383707) (lf 7583703081))) (node (node (lf 11208351879) (lf 67623924949019) (lf 1957999) (lf 1343524)) (node (lf 117659959230598) (lf 1613893) (lf 139654890217690) (lf 107761669537806)) (node (lf 89464347826477860678582308) (lf 981902380739748034) (lf 3522871) (lf 135255500439656)) (node (lf 1378133375302656034) (lf 8523604055) (lf 774706000279396382) (lf 1378133375302656034))) (node (node (lf 774704907479523460) (lf 8389107771) (lf 7584161841) (lf 137452107808836)) (node (lf 12684861595) (lf 8486466157489704943750) (lf 1148555360443678910) (lf 9002902905366661087258)) (node (lf 1417261) (lf 65426781003847) (lf 3277139) (lf 1417261)) (node (lf 134702591025331) (lf 1827033) (lf 1135002771930857507) (lf 134702591025331))) (node (node (lf 927828394321764486) (lf 4228341807) (lf 1135043461982617780) (lf 7231763265011608305676)) (node (lf 1351717) (lf 120960239378572) (lf 3359007) (lf 9224254833649393369126)) (node (lf 11879702671) (lf 16711885013) (lf 3244399) (lf 11879702671)) (node (lf 101717107957927) (lf 15369543845) (lf 981902372551442467) (lf 101717107957927)))) (node (node (node (lf 13020217476) (lf 12416639157) (lf 9150666052579048063144) (lf 97866064740366)) (node (lf 116560313385092) (lf 1564857) (lf 1121531563521933496) (lf 6125012664882062114830)) (node (lf 100617059377319) (lf 14027432137) (lf 3457327) (lf 115462009143366)) (node (lf 11879702673) (lf 14832853205) (lf 711647908310794256) (lf 11879702673))) (node (node (lf 13356032135) (lf 16845873339) (lf 69826438094895) (lf 1359910)) (node (lf 1269787) (lf 7822338331541218279556) (lf 139654822838458) (lf 130851414065166)) (node (lf 128104984289445) (lf 1744981) (lf 3408193) (lf 128104984289445)) (node (lf 102266796671155) (lf 14967070935) (lf 1080950779503992862) (lf 102266796671155))) (node (node (lf 1171471) (lf 8389107757) (lf 132507124760752) (lf 1720402)) (node (lf 34636696870927) (lf 128107668906183) (lf 3187075) (lf 7748380198661611896868)) (node (lf 11879686285) (lf 14967038163) (lf 3318163) (lf 11879686285)) (node (lf 134702322573477) (lf 1777873) (lf 1135006070465789987) (lf 134702322573477))) (node (node (lf 26939175854093) (lf 8523341879) (lf 69827109511255) (lf 7231817308207136849932)) (node (lf 10773132750418740527108) (lf 61028197523471) (lf 3309861) (lf 135251071254566)) (node (lf 16040452263) (lf 16711884953) (lf 3277173) (lf 16040452263)) (node (lf 16577405111) (lf 15638257831) (lf 1144034160575987747) (lf 16577405111)))) (node (node (node (lf 4630814725) (lf 12416622761) (lf 9150666052578913616040) (lf 127552879132686)) (node (lf 14429659271) (lf 1515697) (lf 2056315) (lf 7748371179367729233934)) (node (lf 1035927981531660455) (lf 14027399313) (lf 3309875) (lf 137452242026566)) (node (lf 16174686381) (lf 14832804045) (lf 981863889644052496) (lf 16174686381))) (node (node (lf 1155085) (lf 12550824091) (lf 132507191861423) (lf 1458226)) (node (lf 102815008792731) (lf 1630279) (lf 139104999932092) (lf 6125057707475405668378)) (node (lf 1044936279962468516) (lf 14295916741) (lf 3293509) (lf 1044936279962468516)) (node (lf 1482805) (lf 14967038159) (lf 927836086473162787) (lf 1482805))) (node (node (lf 43433863553039) (lf 16980091067) (lf 68727597867061) (lf 2015350)) (node (lf 12819095707) (lf 1044949476249747652) (lf 3318163) (lf 9224119724561060380708)) (node (lf 103915460010125) (lf 16577716439) (lf 3195235) (lf 103915460010125)) (node (lf 12685058213) (lf 1876163) (lf 1080976068271767587) (lf 12685058213))) (node (node (lf 96766755192972) (lf 12819325111) (lf 1684415537855774774) (lf 7305658327697637818380)) (node (lf 125905424130181) (lf 999913480378695822) (lf 3227943) (lf 107764085456946)) (node (lf 8781505959783715618958) (lf 138003542139091) (lf 3449251) (lf 8781505959783715618958)) (node (lf 12282388647) (lf 16577781959) (lf 6420178585559972954128) (lf 12282388647)))) (node (node (node (lf 1351813) (lf 16711622825) (lf 8389238829) (lf 135250265948186)) (node (lf 14429905055) (lf 680003) (lf 1702428837122097210) (lf 9002758783581515202574)) (node (lf 1384489) (lf 1522263958689046594) (lf 3359031) (lf 135254024044626)) (node (lf 1466419) (lf 14832738461) (lf 981868287690563608) (lf 1466419))) (node (node (lf 81000834017453136196747268) (lf 9224227824150620029082) (lf 1144046262788145326) (lf 1605700)) (node (lf 119859250954395) (lf 1468220762757849154) (lf 14093884496544365527102) (lf 8781532969282489057306)) (node (lf 12483674284) (lf 14832804037) (lf 3293511) (lf 12483674284)) (node (lf 11363464596172608782372) (lf 14966972575) (lf 927837185984806947) (lf 11363464596172608782372))) (node (node (lf 96216999387271) (lf 12684992669) (lf 139104933028021) (lf 135254024044626)) (node (lf 999903581552459918) (lf 1679437) (lf 3178765) (lf 9076870031144286797860)) (node (lf 11142112670088899641358) (lf 14564384981) (lf 3342691) (lf 11142112670088899641358)) (node (lf 1499191) (lf 15638241477) (lf 1080977167783411747) (lf 1499191))) (node (node (lf 12147990681) (lf 12819292335) (lf 1144050661371592886) (lf 9224119711366920847372)) (node (lf 1026915284316102788) (lf 5436465225) (lf 3375401) (lf 134152364916786)) (node (lf 7583703087) (lf 138003407855771) (lf 3244411) (lf 7583703087)) (node (lf 16577388711) (lf 62129453998121) (lf 97865930522636) (lf 16577388711))))) (node (node (node (node (lf 1161964990027087876) (lf 3825639465) (lf 132506789159081) (lf 130851279847436)) (node (lf 14295670941) (lf 17114325151) (lf 136905775554793) (lf 127552744914956)) (node (lf 1324083581899038754) (lf 14027448521) (lf 3359023) (lf 135253084520516)) (node (lf 7583703057) (lf 1126021967331868826) (lf 3473791) (lf 7583703057))) (node (node (lf 13355835527) (lf 11584834534455804051482) (lf 69826572574799) (lf 115459727441956)) (node (lf 117659959279750) (lf 11953832472922519257092) (lf 139654890217658) (lf 9076680867865308987406)) (node (lf 97318121824421) (lf 117661972979906) (lf 3391803) (lf 135255903092846)) (node (lf 1378133375436873762) (lf 6376054815) (lf 783713199668355102) (lf 1378133375436873762))) (node (node (lf 918820095555379332) (lf 4094074925) (lf 132507192074449) (lf 1622086)) (node (lf 14832345243) (lf 1646665) (lf 1148555360443547838) (lf 9224263834251578359834)) (node (lf 3020201997) (lf 119311441748167) (lf 3293523) (lf 3020201997)) (node (lf 103915996995749) (lf 1827025) (lf 1144009971319816227) (lf 103915996995749))) (node (node (lf 927837190414786694) (lf 8523341883) (lf 1117027413064843444) (lf 7305550241306580729868)) (node (lf 29139809902597) (lf 120960037978252) (lf 3490079) (lf 115459861659686)) (node (lf 16040468655) (lf 14564368537) (lf 3285391) (lf 16040468655)) (node (lf 12416639155) (lf 16040927463) (lf 1080983764853276707) (lf 12416639155)))) (node (node (node (lf 1089541) (lf 12416639145) (lf 8855486620552901755048) (lf 107761669537806)) (node (lf 116560313417860) (lf 1564849) (lf 1121531563521802424) (lf 7231817309306648477710)) (node (lf 96218610196615) (lf 16174948557) (lf 3506479) (lf 130855172161606)) (node (lf 16174686383) (lf 14832853197) (lf 783705503086960656) (lf 16174686383))) (node (node (lf 1006739467) (lf 12819325107) (lf 1648386740367253582) (lf 135251071254566)) (node (lf 32437673631771) (lf 8412634141899923931268) (lf 8389615733) (lf 134149948997646)) (node (lf 128105521160357) (lf 64327135158341) (lf 3440961) (lf 128105521160357)) (node (lf 12215287987) (lf 14967070927) (lf 1144001175226703902) (lf 12215287987))) (node (node (lf 43431850270731) (lf 12685107381) (lf 1085498367650955440) (lf 1900648)) (node (lf 1288081174635470874) (lf 128107132035269) (lf 3219847) (lf 8781397866791225835556)) (node (lf 12684992677) (lf 135804116164807) (lf 3408225) (lf 12684992677)) (node (lf 16443154611) (lf 122060556402896) (lf 981884780365135907) (lf 16443154611))) (node (node (lf 10035389090457605750796) (lf 4228243487) (lf 69826975031351) (lf 7305604284502109274124)) (node (lf 99517413531813) (lf 100949364644900102929432590) (lf 3326245) (lf 137450094542886)) (node (lf 12819226767) (lf 1794139) (lf 3211639) (lf 12819226767)) (node (lf 105015642841255) (lf 16577847527) (lf 1135039055815114787) (lf 105015642841255)))) (node (node (node (lf 1155205) (lf 12416622745) (lf 8389533773) (lf 107762474844186)) (node (lf 14429905049) (lf 104466222612656) (lf 69827377979451) (lf 8781388847497343172622)) (node (lf 1035923583082487942) (lf 16174948497) (lf 3326259) (lf 127557442535506)) (node (lf 11879653521) (lf 16980353237) (lf 1080943082922598416) (lf 11879653521))) (node (node (lf 24740957921293) (lf 16845856947) (lf 1144046262788341966) (lf 115460666966066)) (node (lf 120407194837147) (lf 47834058006599) (lf 139104597278908) (lf 91269800181786)) (node (lf 1044936280432255142) (lf 16443416787) (lf 3342661) (lf 1044936280432255142)) (node (lf 64325255864371) (lf 17114587351) (lf 981879282806915107) (lf 64325255864371))) (node (node (lf 43432789794827) (lf 12685058221) (lf 66528305913909) (lf 2048122)) (node (lf 14966579355) (lf 1044953874296258756) (lf 3326211) (lf 97867541135396)) (node (lf 846773498580074636) (lf 16577650887) (lf 3228003) (lf 846773498580074636)) (node (lf 16443220149) (lf 1892547) (lf 1117004865827602467) (lf 16443220149))) (node (node (lf 936845489248256140) (lf 12819325103) (lf 136905775308983) (lf 91268860657676)) (node (lf 125906229502117) (lf 1071971074416623758) (lf 3260711) (lf 108863597101106)) (node (lf 1450033) (lf 121510733439131) (lf 3162491) (lf 1450033)) (node (lf 16577388723) (lf 16577781927) (lf 9298140890235679752232) (lf 16577388723)))) (node (node (node (lf 1613957) (lf 16711622809) (lf 200119438671916) (lf 91270471270436)) (node (lf 100066162573446) (lf 1614019) (lf 1702429936633724986) (lf 9224119712466432475150)) (node (lf 57727112241189) (lf 1522266157712302146) (lf 3408183) (lf 137453047332946)) (node (lf 32439284441139) (lf 16980353181) (lf 918820090991108124) (lf 32439284441139))) (node (node (lf 95117487743109) (lf 4094124085) (lf 1144045712428351662) (lf 115461874925636)) (node (lf 119859250970779) (lf 7896134315035445444742) (lf 14093884494345342271550) (lf 9076680874462378754074)) (node (lf 1425580) (lf 16443416773) (lf 3342663) (lf 1425580)) (node (lf 11363716797751741530148) (lf 17114587295) (lf 981880382318559267) (lf 11363716797751741530148))) (node (node (lf 96217938911367) (lf 16980091053) (lf 136905641205941) (lf 135255500439656)) (node (lf 303139) (lf 5167947789) (lf 3490065) (lf 97867675353126)) (node (lf 11142328850567662002214) (lf 14564384969) (lf 3178861) (lf 11142328850567662002214)) (node (lf 65424633258023) (lf 15638241445) (lf 1135020364117164067) (lf 65424633258023))) (node (node (lf 14295474329) (lf 12819292319) (lf 1117028512710705334) (lf 97865930522636)) (node (lf 1026919682362613892) (lf 5436465169) (lf 3424553) (lf 137450899849266)) (node (lf 3288702993) (lf 1126021967399051474) (lf 3309947) (lf 3288702993)) (node (lf 1515577) (lf 66527500509225) (lf 107761535320076) (lf 1515577))))) (node (node (node (node (lf 1106053) (lf 3825541145) (lf 136904835670185) (lf 135249326424076)) (node (lf 98966516727940) (lf 9371806279240076607646) (lf 136905775456473) (lf 134149814779916)) (node (lf 1324087979945549858) (lf 16174948559) (lf 3408175) (lf 137452107808836)) (node (lf 11879702701) (lf 6241869909) (lf 3539327) (lf 11879702701))) (node (node (lf 1368199) (lf 12685107379) (lf 69826572574767) (lf 97867675353126)) (node (lf 1515673) (lf 11953868501719538221060) (lf 1144052860663316666) (lf 9224254820455253835790)) (node (lf 101716168335525) (lf 119860996235458) (lf 3350935) (lf 135256305746036)) (node (lf 102816619602099) (lf 8523604047) (lf 927828389891694622) (lf 102816619602099))) (node (node (lf 918828891648401540) (lf 4094074909) (lf 132507124957392) (lf 115462009143366)) (node (lf 990895282651873420) (lf 57729259987013) (lf 1148555359906676926) (lf 7305658340891777351716)) (node (lf 11068316686594672459788) (lf 14564384979) (lf 3342675) (lf 11068316686594672459788)) (node (lf 12685058227) (lf 1810649) (lf 918833285130780707) (lf 12685058227))) (node (node (lf 927837191354318991) (lf 4228309039) (lf 1135041811574325428) (lf 78074720927756)) (node (lf 10773132750418941878306) (lf 1695823) (lf 3178789) (lf 130853024677926)) (node (lf 12819226791) (lf 16711885001) (lf 3482023) (lf 12819226791)) (node (lf 135802102669491) (lf 16577798375) (lf 1117012562409111587) (lf 135802102669491)))) (node (node (node (lf 2483134469) (lf 12416639129) (lf 9150634525732254580904) (lf 1163278)) (node (lf 10671562887) (lf 1548473) (lf 1121531562716496056) (lf 6125057700878335901710)) (node (lf 127004935774343) (lf 14027432081) (lf 3195187) (lf 134153707094086)) (node (lf 11879686313) (lf 16980353243) (lf 918813493921341456) (lf 11879686313))) (node (node (lf 1812045835) (lf 12819325083) (lf 1648379043718479918) (lf 107764085456946)) (node (lf 10404369013426366930954) (lf 8412670170696942895236) (lf 139105000128700) (lf 135249460641806)) (node (lf 828759099802173604) (lf 14564368595) (lf 3473729) (lf 828759099802173604)) (node (lf 12483723443) (lf 17114587355) (lf 981877083783626787) (lf 12483723443))) (node (node (lf 25840603766799) (lf 12685107373) (lf 132506722107568) (lf 1949806)) (node (lf 1288081174635470862) (lf 128107668906181) (lf 3252619) (lf 9002758795676143108132)) (node (lf 11611185293) (lf 14430134471) (lf 3514795) (lf 11611185293)) (node (lf 12416622757) (lf 23757078562) (lf 981886979388424227) (lf 12416622757))) (node (node (lf 97316511015053) (lf 8523341871) (lf 1684415537923153974) (lf 6125057699778824273932)) (node (lf 95119098552453) (lf 131405532684431) (lf 3162407) (lf 9003083055948826001446)) (node (lf 16040583343) (lf 67626072694811) (lf 3252619) (lf 16040583343)) (node (lf 12819292339) (lf 16040911047) (lf 1144046255204073507) (lf 12819292339)))) (node (node (node (lf 11074117765) (lf 16711622837) (lf 8389533741) (lf 1261594)) (node (lf 12282224775) (lf 565315) (lf 69827243499579) (lf 91268994875406)) (node (lf 1035927981128999046) (lf 8855378520966094717072) (lf 3391797) (lf 130855977467986)) (node (lf 16174686377) (lf 14832803997) (lf 1134986279256350736) (lf 16174686377))) (node (node (lf 42334217707533) (lf 138001260109979) (lf 1144046262788341934) (lf 134152364916786)) (node (lf 102265185861787) (lf 1468216364308684866) (lf 2089087) (lf 8781397861293667696666)) (node (lf 1044936280432255140) (lf 14564368581) (lf 3211591) (lf 1044936280432255140)) (node (lf 64325524299827) (lf 14967038111) (lf 1080958476085461027) (lf 64325524299827))) (node (node (lf 43433863536651) (lf 12685058205) (lf 1675405039931916340) (lf 127557442535506)) (node (lf 122606218076303) (lf 1044953874766045382) (lf 3350935) (lf 108862657576996)) (node (lf 1433647) (lf 5973401673) (lf 3260771) (lf 1433647)) (node (lf 16443154597) (lf 15436906690) (lf 1135019264605519907) (lf 16443154597))) (node (node (lf 114361021636750) (lf 12819325087) (lf 1144050661371723990) (lf 8781397853597086302220)) (node (lf 810742502202318980) (lf 1071978771065200782) (lf 3309863) (lf 127555295051826)) (node (lf 3288719401) (lf 138003676356819) (lf 3187075) (lf 3288719401)) (node (lf 12819292327) (lf 15503777959) (lf 78074720927756) (lf 12819292327)))) (node (node (node (lf 13221798021) (lf 9150418326558640242840) (lf 200118633070636) (lf 97867541135396)) (node (lf 117658348617862) (lf 1630403) (lf 139105067032763) (lf 97866064740366)) (node (lf 57727649128487) (lf 1522266157846519874) (lf 3424567) (lf 130857453863016)) (node (lf 11289668611578937106466) (lf 1826911) (lf 981870486713819164) (lf 11289668611578937106466))) (node (node (lf 95118293082253) (lf 4094124077) (lf 1974385) (lf 127556503011396)) (node (lf 1286173) (lf 8486430125394151096454) (lf 140204578889967) (lf 9224254827052323602458)) (node (lf 1523884) (lf 9003002018649834406084) (lf 3490127) (lf 1523884)) (node (lf 101716973740197) (lf 1585318752055656528) (lf 981891932828155950) (lf 101716973740197))) (node (node (lf 113811198828687) (lf 16980091037) (lf 136905641074869) (lf 135255903092846)) (node (lf 319523) (lf 120960239378628) (lf 3293467) (lf 107763280150566)) (node (lf 11142328842871013425166) (lf 16711885015) (lf 3244397) (lf 11142328842871013425166)) (node (lf 11437260579666835947558) (lf 16443547845) (lf 1144027563506122787) (lf 11437260579666835947558))) (node (node (lf 14295441541) (lf 17114325175) (lf 1144050110474928310) (lf 107761535320076)) (node (lf 1026919682631049348) (lf 5436448841) (lf 3457321) (lf 108864805060676)) (node (lf 7583703085) (lf 999920078253867162) (lf 3416479) (lf 7583703085)) (node (lf 3825655861) (lf 128108608430249) (lf 108861046964236) (lf 3825655861))))))
set_option maxRecDepth 524288 in
private def p14326 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x774083811b100203f22c0c343057112ee2c084ba902f0cac1b6831c902b0d0418d4373869e1ea4160830505820ca41658372894712ac25182530969204e12c84b490230844246480f87b60b24156480d86620c9a405c3330f210dde10d848c86e70dcc1bb83cc90131574209406f80de010a402c3eb1009132e26582a4900f14ec15d48058252200e0f481168ad700ac2b54801836606823ffc30708951ff61ec83d68ff30fa43fc47fb8ae2152a3fcc2c905811fde19582b08feb0d7c24647f3853a0f6c1eb47f1802618a23dec1b9034111c6162832b0f350ff623883fd020d1ec616382b88abf157c1e74537857214dc18d47878a2606822bfc0d10f9115de195831a8ab30f8c2ac4573861e01da2b7c1d301fd15ae14f87ac8ad30a743de4567818201222b2c3e3003e0ac22afc5450635156600f80fe8a9f0a7c3d7454b88e60c7c25b836d095512f613584bc8a7f084c3c342a9852e0aa2153c297054d0a9614b82a481d3037407442b985320ae2075c0dd01d5039e06e80e68a4f153c29f44e58a9e1392002c52700091456293851489c3149c27044df8a96137a285c5670a15147e2b9851e8a9315fc2a445258afe14922a6c5650ad514be2b7855e89ab15dc2b443cf8ab20f3a1dfc54d077d0a262978288800b1354002431b85360c6a18fc29b063d1d3e14e874e8e8303843a041a381c2068a083c0df020d041606f810485770a6415d42af803e0aba3d5c29d0f611ea601487aa8f4f0a743d3479d853a1e723cbc2130f511dce00b87728f230a743c8478b84261e2a3c0c01b0f010ab614e82ac85570a7415542b1853a0ac2192c2a106490c8e150832285830a7c16042bd853e0af215fc29f057d0c9e15083268e5f096c3cb452d851214b427ec57309f9158e06080ba8a5314a414442ef87de0bbc01282c285f30f3c397856285eb0be41e282f48b07055c0a044f9853213e2282c5830a0913e606f84f88fdf08843f6c143027d1fae0b4802300d11fa61198140814b009c052432985420ca23f3c1f303611f960b4802302311f8e11c8140893b12e424e47e18042003400547df85420f5a3edc0e10fb51f7639a850e8fb706e40734761890611c22b8c5650ae1027e06e876080ff002c03f809e8fb308cc0d841a581c2069215bc299056d1f5e119876f83ea06c22aac4ad079e126c3ba8554807b00f40aa457b85321dbc39544cf8ade158a040c0810141127624e84cf0af51cfe070873e82130a6408447d580421f52084c0df021113461e7800509a21562266c157099902960f980a48fab034405247d38eb2041a3e8c4b9086115e601080d100d115862bc85608ab7156c1e747cf81a202f23b8c0df0ee10b5618a819900ed0b4e16983cb05a9097e12f84b28f9b0c2c1c683cc8f970f041e282e28f930084030479f80361e7a3e3c04105c51f161508335064d13e627c81068f8705a40a045238592148a26ec54f09b90c060c2830100d91f061ec87bf87ce0f5a1ffc3ff07ad0b661f482d88f7b0f7c1eb4731853e1cc23ddc01b0e710abe1f182ae8123024400544ff8ace13fa3dcc015029e03ea291c3db0811136626c85228a37160c28d47b78046002a271c58309c51e9e00e87a68adb15e42b647b3853a1eca3dac3e101f91ece19e87b28ebb05a408a455187c2075c3ae44138aa20f3a208c41307a210423d9c3df0f63007415847af8052002a3d6c01500151db6013800a8a67152c2994531879e14c42bb8550846f08dc0d8443587da10d2084c759021113e627c876d05711eae1a782c28f53063c076812e85870a7c16147a787b60ac23d2c25b027d1e8e128827305291e861f180fc8f3f0f7407e479d87160e34158452b8a560a22220c441085d1e6e14e82ae8b0316041444799831204ea281c57f0a051e4e13087928f2f0e6c02080c68f2b0f0c17944bd83fe11b414484bd0b0314a42c185808f2708f40ff819d05121e4c0dd45178afe145a3c9c5170afe14aa3bfc02b0efd1e461ed82ae8f1f059c0a0478d84e6050228cc5730a311e2e076878984aa07623c3c2550f0b063c14a4783873212d23c0c1cf024e03f23bbc29d0eed1dfe1fb81188ecf07240d744f18ece13c23bec3ed07ad1dee25f83ed08fd1de611a8140874f0e9c25e477786660c9a3bac56f0af51dce0a780428abb15dc2ae47718eb204122a9c553079d14ee2a5853a89df139c27744d3800a134626984d089af135c27c476f89f20aec3b6c4d70a791dae1a7802901491da6195808c899b037c26681088a6f14dc3b3c5790a811d9615484cb8a62132c264c4c900091d8e0a780fe8ec3004c075474781be1d1a276c4d709d91d7e14d832d0aad0c7614d831c8e6f001439b80ea8ea7037c3a945458a9615122abc3cf063a155c2a1c5650a851d7600d80fe8eb70b242044759879e13c42bc85528eaf007400547558a8a152c289475382b204223a8c0df03ba1cfe1e7873f03491d3e00c800a899b13c4266850f03491d3600d808c8e97006c00547498e5a143a3a3c1dd03491d162ab83ce89cf15dc27347438e821cfc1e747418372068a26dc57709b51cfe2ab85118aca144239ec02500151cee2bb85308e730084005473789ce15dc26447358af214da267c4cf0e6715541e74731869e0ca2397c56f0aa91cb62bc84f08e57037c084419f81c2067a0d0c0e10341) (q (ReplayFast.packedGroup 6 0x1f8a1a4c02905960d2416048fb8372207247cc347065e0c9247bc235035d215e0a1885691eb0e2c1e645ef8ef608ac2f7847691e708cc0d748f186aa00a41604531844e0a5220dc1b90026037414b87450ab614c42a684ed08b2106c07548ef89ae1cfc476c8690e5522ae455813e91d704fc474c8710475239e053808a8457054411548e583ce06b2471c14b10b7059409e474381c2216a2afc29b0abd132e14b84ca86e703743a1426187d20dca0ffc26103fd233e07088ce8a63004c29848d181ba1d12443c167110d21fe468887e91bf058444248d987ce2362205c3e708151d76011875c82670f7c00e833d0f3504c609982930261159e00a85668f9b05ac3e645dd804e237a250c2790941117e1b1845e898b0fdc2ee4285850a13121b5c21d06d5100e18a8402917309e445c48e1873221da41dc3e310752016013880484bf0e7412f4075861201d22bdc2eb02b215ea1c2c22711850e0e1c283c1070513ce26784f291bf0fd40fd8118871f07d40d6423d871e12c20ffc23d03fe0a22250c4a1075e131a3a4c749020d23761f287f288e712e423948db839a06ba46cc3d9090a1022205c3d9090a102a46bc18702a92356113813e91a70e44063445f842e117c24848d1832201e2467c031000923360b88140860b0b0418282c291970e3417148c987c60ccc3d548c784661d9a462c233027d13161de84c4918705b40b182949183118410b8466917f06bc10581b085b30f0c1e282c305b20af2157c29d055d14c614b8530917b0f9c3f944418e66133c22045578536155a206c3e905920f6c2064435897e10d245dc72b034a21a60ab8868915708840d1488f87e205ac21c44ef89de03a2004c0090ef92026256880891130f64242840e900707243cf456f829a15ba3c0c36f063d16ee1068189021604d22d9c5b3036209dc06d85a5869616922d9c27d0136036c2d2c3b106510d9e1b7831c86c30d841ad82c083ef009c0fb811886270c4c03b40f3818202da077c367004e0d9c44780ef11561e041b3888f01de03cc45583d1100516360a7813e824f1e0414a40f386ce16340b38161111e049c08580f30529164614283bd01b516360778140821f0e3c25940ef86ce223c077816102ce04e4087829501e6093408588a4821f223c1b381270b66073c07b40ef86ce009c4478367111204f41b3888f029a052414a827301de009c08840ef911e0d9c07788bb07aa043c005458b8b1a169c2d2858a8b1b16ec2c680590b2116ee02785a50b7522ee1b3888f029a052414a8273004e0462455c13f028205340a481670529125e0a784968bdf084414a45db87ba1efa24bc13d027e21c44554495892a125c2f445c18bde22ec2e0842b0bb522ee21384250b7522e61d784a1098922de1418279028117be2ef85ef0852171245ac5df0b5a01442cc478d84f61e32459c43d031a113a1aec3ab06b922c61db88368b4b014c02885a49157005c0a787b90c4e22ac07f48ad800e04fc09e80fb01fe229c12688ac9157093445548af827e04f4456c2751157062414a48a781fe084c07d4627829e005c3dc821301fd0d9e07080df0c4d03ce447814d01e616cc2b7410d86ce1242079c88f021a229c1e8811707a603ca454c4ad0b72168401a8596914f223c0a683dd051e0a4409f824d026a229600d80f6821b223c1ee828f0522001c0a6889d027e093407b810d0269228e1c983cc8bdb0d5405145dd80560b0a2e9c14d027d15ce0218573009116de129813e8b67006c44742e58b66176c20b85dc85c30b941e482e0883310642e985b1082e175a20cc5b7083210542dc45b78b6e106c2f648a188f211fc1af849087730ee4263489f8432027244ec141049e04f244dc16b0279030e11480c3016d226606e80df040e14b629681208f9b0fc421e435d86ba1f32115c22b027d225e09e8273112b0834445488d911a0502441c2f500560eec17a82f707ee0c1404d82c0822b05ac1f8888304ee04f40138119022a07a4445489382ce04ea448c151027d223e06e80e10c3d223609e888b831e093c14a4889824e1e041e88114910f1e340884885829204f2030c02302d20182439c3f310e5163e01a858e910705ac0a0447787da12fc23b403d832200f2440c1cb035521fe03c818b027921f61af848e90f70f943fe487986a20c9243bc25d0965100e0cc807887ff100c1ff4875802a021a439c02906aa0b0a1b5c36b092121c609e8275027d21be1c68393064d21b6024804510d7064403b486984420502433c02d09a5219600b804890c7046c07e45318a620aa2430c37b0171217e11c813e8a63037429847d381be1f4a079c0f30015217600982a485f30be43e8485b8e8a14440d0485987a6002a42bc1570279215600a80c10119214e01381148eb3037c3ac875290a308cc05e484f89ce027a426c3350649202640484209097004c1544849823a0412420c8410345206608d8818908f0564082484581c20f3a421c01301d121063aa831c907f0844247483d87160e0241dc01f055920e60c6844a906f0a0406d483586f60c9a419c2c5081920c600d80fa80c701a4031818b00f120be1a182ba905b0774083482b868220a61958324904f0f941eb482586f60ca2411c2a10015208612a881f830e0a52409c4ab094a0e3c409481d83ba068240dc193089520660d980fc9003) (ReplayFast.packedGroup 6 0x97c2f482430a5207f40368294819f096c09d406d81c216f404b80530b52037c01a8593009e056c28385250b9e00dc2cf850b0a0a01dc03685cd0b9e097c2f4824303fe14a42e4820300f6166a036c5cf0b7a00d42c980530b52013c077885100ee037c13f81ed0bd61a2c34e80ad00da1252029c5bd006a164c0298140819b03bc07080df03fa07942154053812e006407780e101be08cc113822d052a036c0fe81e5077617342ec81df00a61484285815a812f03bc137826304da17ac2e785a90466164203bc77901dd00d60778779003204f401a8076806f02b41208224806b0f2418783150ba2179420a88770bd1006607780df02ea0a4404b80190b2606640c881950c5a16bc01b80350b5220fc2c88095077610ec373403581de18b42da85bd01ba037c136815d0a0e00d42818033028e22cc12582490bd201b612f859e806f00642c981990bca025c2de828d01de108c21384290bd617643bc83b8806b17942da80dd0a0e141428180350b3e09242948147040a082401c84170b92179c2e885e908b61e0a01ac0c707360e7420c4019812e16f4148817501de037c03685af031e065c2da862d0bca00642d4804f04da056c28684dd060200cc01a80370b3e17441cd80c680db046c04b85bd02ea03bc06e80df012a033434781490b6a18b400c806d0b51033604b85bd01de013c2d487e90031025601381f3022101b61368095040e13ec2cd4019812e16f414680ef0b66164406d85eb073e0eec1db80190bb2178c036859e812b037c027826d02b6081c28685050b36139429480cf04020e942e680950bc5025e14680ef02ca061c04b80cd0bd622cc263423f8da21b4c25c86cc819b0a3404b8187031606242d782ed01b616a413885930b6a05d406e80df040e166c27d80cd0b92081429640cd8b6a05d42c98271040e166c27d823f075209c407780dd006a051c280850309c614ac0668201015a17340d385ce89f7091412485c9047f01ec2cf420781de037407080df040e22640908245047e13ec2e485cf0a36069c215c1df0b990bb646280ee812f025c0c585930312061c0b080ef05da005417e83bd839203da17ec0dd01be1872176c3c10b6a0a4407780dd01be031c2cf80350cde0724452401987820a4400c80c680db0bf40ba80dd01be014c137842b02ba143428584dd0a4e161403682ed074e00d41a185b502921a4a04bc0ef118e1fa406e80df02c21b2200cc3b70bc603bc19483bd0bd60eec2ec858901ba037c33986eb08da17340f980970016006400b82d90d9724bc3654673806603bc06e80df10e607d423f83d107ea0fb424b86730d1e0bac36646eb8296037c09e81610dd520fe146818b0322036c316c233027511ae1e180df077a04541db85eb0bc618b42c4846908d611b42f385cd102221ec41f492f868624ba4a9c2d50b151e6e13d818d05290d7623b877d0ef608441ed849085631e6c158835d064d228e3cd82ad06b6228a431c18710c521060d988408f6b075c3da4951818215ca2aac29b0aa912f61d184bc9133060444c426180520982165c3e9059515be00d856e86930fa41a448f187e623c24a7c197042604ba431c0bd050205ca419c21503b11cf614f873c885f059414a44038622206a094c3eb02510416217810480cb100c032475d8a7214f4288875589ae200215bc3430ea9041639a872d056e20cc0824537865a14da094c1690f861d7409e82310252222a339c6c7092e19ca3aac755063615042a3872d0a2a20740d9819d10c51d561a187550e8d25361ad847c92970d0c18d4925852e00444924949823604424a3c36f0e2512de39684e7096d1ace06f80dd0d6519f6016867c928b08a409f44cd899a04fa419c11b106523be14b88ee92870fa439148ed91da1d1a217c43f085d049e2b78126928307743a94577868215da277c14302ae13ba25bc11d096d12261da84c685970b2c2448408927f1cac0ce80ea91df004447744738e8a15c4239493d892e1a2249dc48508c924e60a7855090bb037c42e4937852a230c117813a90c7218c083485781be215a49ac3d106aa11f21fdc29705ba05141fd4933829e13342c6492d802603744964931805e199a3b2c29705ba00b43b2492f81be0374363492d852e1342266c13d04421332251c37f094524ae118814092530cb42af49278026004433844ef823a13bc424443182ae10c423f4925805e00122aac0e106de088c2aa48bb89ee144c45d48ef805e134a44bc13501ed2176477855a90af00c426844b781d2215c4244431896e10c227cc1dd09f11f960b487e50eba225c3e1441f865a106a1fdc3cf0e66104c299852f09ce217420f83fb1085248e1118372916708d409f443587a212fc4598434924305c409e491f82a2235248ec14b027d246e1d6883c92330304044486d87920e4c4364917845a06c413d814084ab089c12a813e922b085c24840af817e02ba309c2c70c250d1612b8255068a0a4412b825500ee010a3f6c4e704421fb40754913861e0b7a274c4ad0935108607584210a5e13a2488c1c105291d563aa831a921f09ec410490d8796227e16f886c868b0124187804283d30f441a283610649045e01381e9113e045a485c18b00ed24260d2811b03b6044a483c283098d2416222830b0821240e1e9876c920307cc0d648ff831605ca47ec72b02ae))) (q (ReplayFast.packedGroup 6 0x5560df88e4825f014c0778233046a08b403380db003202041c140f983960f8407c405180a210942ca410b8006037c08585a30b561bc435b80b109be15f420b849a80b316b42ef88b500b223fc2e24125814a0bf2040c87906a207d4040838e824303bc1168213070a2232052c06701de014c1168233014a036c067c1f302d200dc09e853f120102960778053045a089c05280cd82c20a540f1802702be06b2052c0ef00a608b411381f3004e027404a8219025d019e077801907620eac05280cd00a600641d683af07620eac03383c301de08d41168227027a033c14a838502ca0482067c0ef019e03860f281ac819b014c00c83ad075e0ec403383c5027203840928193019a112a070c053027203bc06781ad00320eb41d783b100ce08b411387eb03c60a540c880e0819f014c00c83ad075e0ec403383c501de08b411381a702aa04e429f81790fd61f3408983eb088e21ac067417981de04940c9891082ab03bc0e0805300320eb41d783b10756019c1e180ef046a08b41138295027a0e140b281610241049606e80df08761704366406781de0724077822d044e037c0d68155114a083414a8189032a065c033858b08761704092869882ab0f1406f8139029200d4066881b0b821b9a097c88b115d00d6077822d044e237c14a81e301de089c11681ad037e00d2091c2170359048606e80df0d1e1b340778173052606340c5810b0242177c0aa838f03ea11ec23f81cd07ce1242090c0dd01be1b3417580510d8e16644398154821716b42d384250b55014e0a0805301de05bc0b28123028e0a52029c141025e0484077810b00a605ca085c10b028105de41088b282eb097446a415d81de06fc0f1806a825f0504097815d01de05d4461802102bd05d612a80ee82bf079410a809c82bb06bc077415581ba037c11f412f828204bc0778155117e230a0aac0ef028f09540d7412f82820a0400c83b101de20dc09f8123104223ca091c8bf01dd04863f380ee8217061c09f40e18326033a01fc191007e0552067c0dd075a0ebc21d858b0b821a52066c43d08760f9422740cb895a1b8a01ac8df0529006601a80190b121eea04dc139114900d601a801901de037406f80cd019e08b411a809b02e20e1406581e70da1026e077803503ea16f40778035019e069c2e48235045a089c06680190096037406f86d10196108c09e80e1052a06443e4809b0652178c17786ca81c3037407080df03fa084410685e70b5e05dc0af850909fa146409184830379033e0668035003203bc06e80df119a1b34085827b04fe07c403b80ce821703bc0d7810b006a082c410813e8217006446680dd01be033401a80ef0ef2032c0fa86d0819b03bc0f98034819711a406f80dd0da61b3426180ca806b00d406640cf8da21b4c065c4b90bd500d60658035003203bc12a88c2812f08b40a04035806a006404b821301de0504116888c812f17342de8267009603bc06e80e101be16bc0bb820102b6142427e851f0246078401b81c101de073423483f901ba037c24586cf0906179a01bc023022100d607781c9019900660778037006a00640e28096803300dc07781c9006a01ac00c80ef045a0a5401b8035037e03360d680ee806b006401a827b01de00dc05680c983ca0a52056c2270ba5025e11381a880d706a4077403781de037406f80370d1e01ac0f980c880d7037406f80370d1e01ac00c80ef03e6009c04b809d044e0a54036c215035900de07780ad03e602b40358037006a006407780dd01c2173406485a904d2025c1138139052a16d40fe806d0a42147427f8517019a172412281ba819b07f406e80df0426033a064c06b003203bc06481a90196071c14a40cb838203ba064c0ef00d6173401a816b003203741198227116220dc2c88295004e20142f183c5077617ac051844d0bb211b410e85e508f6109436d40ad80d600d400c80ef02e6108c05685a9019217340658295012e08cc45888370b22178c1dd85eb0bb209ac23680cd074e13642c340cb81de089c064813f01de089c2e7828f0b9a03740358037006a20843c985c8819301ac01a801902e603bc0658295044e1e9406440cb83ca03ba064c0bb006a03bc41b81f508d502b6035801901de032442886b30196042c0f28295044e173c056859f04ae06ba085c0ef00d600dc01a80190b9a025c113823502720a542da81fd00da146c2948245049609242e485e90b3e070c1ce84b0812f06c4077406b806a03bc116805384f606c201bc0350032037406f80530b2606142f28097006e0a040b3816f0b521a3c02887ff0bb100de0298593030216bc01a817d0b6a04e404b8037003203bc06e80df0a7e0a540a881a902161a3c035866e806f03bc1098036812f00d4029859302fa16d409c81810b5e03bc076803700a6164c0be85b5030216bc076814d006a04e40c285e501de1e6c0d5405380320b542f2817f030616d42d78053029e01ca029c035027203bc029810b02ce14fc0d44053806a04e400c80ef025e1e5c01bc20d035100d62de803502f605e42f282d50b2500d62de8097003203bc06e80df006a164c02985a9009e056c28484fd0a3e00dc113822d052a07f403685cd041a033e09085ae80db07f407080df03bd00de2de80df012e00d42c980530b52013c0ad85070a4a141400c807701c2173c01b859f019e) (q (ReplayFast.packedGroup 6 0x93c118829483e30b3c3c841ed84ba16da0f4c0210f59079e12682750529078e0a488af01ed01e6184807880bf0364068805f0282227411d41e181a202720d5c01d066606aa0efc7d911e608cc3f481c10397243c09f41c7875a0b620e2c3f7098a0c141d683cc83870fa401487a90e620d3c1308349075a06f41828375079906fe18182cd055906f6192891b065106ee147821300b106ae158832481af0f4416183ad060a0c940f488f480c7035c03141a78552066639d80de832f0fa43f94195853a1d5a0c9c335039a119a0c8c1cd11ed063616282ae830f1cb40664185864202820c1c0cb0f0d0606199887882ff00bc038417d85921e420bdc76102f315c407040038006219a038c00300e105de001892882eb000c4924165800611ca0afc00311dd0576001875e82b7000c3b2415580060fea0a3c0030e6d049600188088243000c26841198006155a089c0030881042e001855e81f3000c17c40f180061272077c003099103b6001855a81c3000c3a240df8006104a06ec0030e65036e00183ce819b000c2a940cb8006134a002c0030009032600184ca815302a419c8088818f0cdc19d83cc816300a42f640ad843602960c781348137123c43e83630649025e1af891480f3065403c409581da03c423340778d82251c3854075877e15241b840718536134a035c20b1166243c3bc40678ada1cb439a834303ba0ff42c04059810e022c1cb80c6809f0d0c27c403787d20f5a01ac16f085d006635c870106de1c1a001c0350032000c1b680ef046a12ac01b804f035609fc09f881f0281013e00c8077006e0064001836d01de08d4255828302ed011e11a8766806f00640778235117d00d6077801900060db411a817509510066077804700b206b40d8822d0032013c0778059036208b411381ad008e0584488401981de01640d8822d044e00d402380cd003203bc06e8037008e0fdc1f886d900ce0bd402c81b1045a0fd4261803512a61702033c0dd0d21016607781f3008d00d602380ef03e603bc01a8047006e019c1db805902ce058401380a301de24040d882150a6101660778035008e00dc03383c5022a016406e80190db216442e08027012a04640cb83eb0899019e02980da80b30bd444183bb106e1dfa01bc04701de1f0c0f980371201014e116878e80a3089c0a3403782d2048401b404f822614fc09e404780320bf201ac00306da03bc4288035009e011c13e805110422312028c7e901dd013e07781c1006b03bc119800306da02ec42881a904fa1fa409f818704b6032200cc0ef118e006407781bf006a013c10688a4809f006407781bf035900d600c828f006a01440a780c701de06fc0d6820f0036021a01cc01f0f4100d601a815c803303bc00c80530072089c116829511be12cc001836d01be0e540274039803200e402c404f864e013a02cc5d3095d014e46380ee803303bc4638018808f03bc001836d10a208cc0d487e9027e0a044104019803203bc09f81410ba6052402382948033014c00c80ef045a089c14a88df00060db406f804f06960ca2029c0ef0072089c11680748073050407781cb035e03bc01c822702720a540c480f8807308b413d8880803303bc00c8149029a0a541168039008f09ec0e4806a8073025c077401981de02b400c80ef11be0a5411688928033000c1b680df0032013c194832700a20d6c1e68039061e011c3b982e1003e0f8c06f8003009e0a84456800a808f03bc063805903921d9c0d6822d0f460624446403980a203bc01c80c7002e07243b38047035a01c43d1403981be219401c86ec80a3000c1b680df101a013a01cc0df0cea12b401c404f8dca1bb41b786b48033037c374400381de037c00c80530466089c116823500ce049404d815511a602940018051009e0a540a480b1019619e437082dd0832066408540cb824a03bc029822d044e013c03ac295029201d2058c12501de014c1168227009e0a540a48235003208f403ac8af01f1013e027812480a3026c41e8564809f03bc0df80e0800703bc0298235044e0064228823d0466055446980670136000c0278039095a03bc029823501be1bb201cc5a10bae00e42dc404f8006049400c80ef00a608cc11a80670136089c228823d02aa234c1168149052a06fc41e8565035a013c10885cb0bc211542f8404f81de06fc06f80cb05ba171c22985d5003608740434003824a00640778053046608d4028822708a208f40aa88d3045a088400180df0cd219ec27484ad0afa15d42d084df0aba02c40af81430272052420e85c3052a09b40bd81fd037e172c12382890a16056c025804f00ea165a0afc01901de014c119823500ce014404d8419027a0c1c219883882ab03bc092814f002e072424b812f827a03dc0d683dd0b75042e2d8858f0b39026e1c6838080a304940778053045a089c0288295037e06b4106809b01de014c116822700a20a5400c8233024a06fc0d6820f027a053c469808700360492028c1250292216c0af80ef00a608b4119806702aa036c09288df0292006409788b9046a089c11080df031206340c580f9021608f402c88d300a21bc437788a90ced016600b83bc80a308f4469816500b20144172416581be1a7434d88a90cc1057e442812482ab04940a48163027904be0778053024a08b41138155052a052409783850279) (ReplayFast.packedGroup 6 0xf9614f800d0f5d0f26495829481cb151c28a85410e5a20b4072881c872b07741f240b1872a07bc2068013001a18ec14e83c90c8a0fbc2b4830501620f5a182c6330c9a194c1828650879302fc322439583de10341e4864f02b20e5432643c98026003431d829d07b61efc05f87110e1a0f2437a440f87ce2222206c3a70c1d10260ed81eb03f213340a5829488030c44329410585d6056408243fd8c66194447d865287f700c4498435b853e1a141ad868687cb0e3c07281f4863300a40ca4285924e0a12046c32b0632023204bc3ed012d051e06585130372051c3a0411385d6044a1e7c94b08e216020c5c18b02790f2e0d18636836308840d843c9830e250214bc031052d0e9e0188120862b07741d3429781960c52083c1db052e041a1dfc84f01bd0e5608e838c836304741ca81b084a7150c3fd419383261f1446d8253021d07360ac87d0824712344088122828f1fbc0a3409b839a026a131c26311190ef614e83df0ef90ee627680ec876f05641c643b5804206521d9c8e3123e245c14a43b18e76037a14bc0cb09ed043606684b701bd02c61aa88f1016211dc0f5810c82f30a5c0bc4113852e044a0c3c297030d05ee14b817a875f0a5c49143a9852e1d620c1c2970305000e14b8002874f0a5c42e4165852e05921d2c29710ad051e14b8146873f0a5c4674125852e04921cec29711a103e614b80f881e30a5c07840ef852e03ba076c29701d9037e14b80de81bb0a5c06e40cd852e0332065c2970195001614b800487030a5c39f4377852e1d42090c297024102061a88080820b15840824347867a1e9a155c375003a0ccc3bb8325068e0d2c1c083c910de0b5c15541bf881a148c0df8376872f14440704373852e0dca1cac1db03e90e160ee81f48147027445880a2848f0a5c09284ad05b61fdc22c40ad87c6075c19e82d9015906361238766803f007c1f1875d031906a61f18803025a07240d48244855b007c19e808a831b007c1f182b7031a160205fc029017d09b614f826c83eb0a5c3e941a7852e0b740d3408186520c9415681f501021dec1c2438f852e1d0a064c2c70191038614b80e081b70a5c06d4323869e0c8a1c6c2970ee1082614b832d04110e162d2883c8537195c08e86248533088c0d1429785320a5c14d8375869e0d8a14bc2970c750dc61f1849686d7009c0ca436386660c921b0c38d07260c8a1afc30f1215096647084b304b21562057c02b03290236057808c85330a643224283850605021aec0150e790d6e1f487fc85370a6c32541c587ee0c940e2832883cf0b740f3434d802217da152c3dd092d066614b81990549032600880c8850b17f4007862083cf249c152416d87da0a12020c25b008207fc39740d781ae1f7a086c4010219058e0b1816d1042079c09f409b866a026a0b0c1610a61071601581c4864f006c48140b181620dac49a42b18682213204dc32707b206bc158809a86930a843e04337868609fc2a28780842300544a8409b864a06b4231821108ea026a034c02100d1084e10a8820841f083410981ac80db083c036432187be0f6c21a83cb05f105e6241817908dd025e25f877b0efa025c23c431583ba22ea188c1dd11d90c0e0ee8302860b077408e83038e921ef2180c82d03ba046c23784810821032616e802d019107161c5836103890b4624283d907ce102c207831105a10bf600e880a812f117404b4079804201e217cc29d06b9092e14c824a828b00440a24255829a09520f1c29303c5018e1e2806285df238c2f742ed853203820e2c02b0389049e00d81268087005402142e580260a9a16cc3d912750ac612982b0824f237c09342cf890a0f642308259127502fe1f480be8317062c438817285970ecc1da843c84eb12d413a407d80fa02da164c29b00e2211213ac28304ea1292161c4a9075e129215fc6210c7e047431442ad83ea1dbc1a884a1035a0ca419282ad08fe0f9c22f42a980520c12100c1d70e99010e0608042837f0fa416483db08120b2c2438363040102fe16481be8077136c39d803b055202fc3b442b1893e043a156c1b108fa11ec1f684a082270564089428986660c8a13fc29901b502b60eb8551048602b4232427988fa11e413c848884fb0f6c0d5427b818221d2123c01d07c6072412381ac84e70f7c0d5415b8022056a125c0db05d6201a112c2c7044a1ec20dfc3db05820afc0df83db049509c6010874e84df007419d808a84db00a43a5426b839a0e3a134c397067d099e14f864484c70fc40b381f684c30b1c2c0425f8542209a12ec3cb0f29095e00383f3069a0ca419282c3060a0eb41c58361079909560a488b7052909360c48293051a2232125c3b31145092614f8036848f09cc07f889501f908d61b1894c83df08d40e5c1af039606c20c6c32b0319072e10581cb028106a60f7822d0351091600d856f01fa1e1407f424380361ed2120c219026908fe4538035027908f642f84ef0fc501e63e4807900d1051616e8145084108de1e8835108f908961a08829054d02ee04c80bc810720d41bd8239010602ea0ecc2910526076210ec2c70c8d035e1a780d684370dd4406420988ae135406f4207866620d206bc3290052035a102c7d70b660202035c23700d623ca101c3ad05ed07b60f684ae84030f6c0be875b081a001c10d87f50ff107fe46b87e283fb)))) (q (q (ReplayFast.packedGroup 6 0x37c1c084e703b625240744063875a018a09bc169004605043f2889d026d081e163864c832709f40c9406181a2018202dc05b008501863f58061040b0c2443f41cd839a1a4209bc3eb04760a2c1468137110d07360e6812084070cb40bc40cf80a6033a0e6c02d0ce1071616380cd0e6a0ae441581a4838725042798190837b0a840f441b186a20ca20c8c2eb0399061e24888a10786241a07cc2eb01f105660ac864082f7034405b4159872a048206bc1dd02c901fe0458269010d01d628a8754800f0d3c1928007004a0a7c03f80d707d20d3c192832902b2001c01282ab00e901fe068807e82b3001c012829f02f6003c3a58622820f19540b2864e802f005c3b140f1824200a60088600800f09b41ba81870c46001c1a781c5038600a438186ab0dce1c7c009811d03be16cc30b876b0062041a014c0070e620db41a781c50386081401486af03221a5c35886a9036203c2014c00703be001c2d9876b03b60d3c192832b038a00a40ac8013040606f415e82c50349080e1a781c5001e18aa0acc3a90dbd001e0c381590d3e056437c81590a9e001c36a820307d20fdc37b86dd023a0eda0acc64f02b2183a0a2c1b9095a05120acc6230a9e095c003817b02b20ea41c681dd023a250c101c34f053e0aa43d482f70406081a0bdc17b0c55081e19183bb00fd064634b800f0d21026e0c8809a837f06fc31741ff83ba079e0fa8819071d078e31780130c3d071e1a6860c837f00442fd41bb8c86004430441b58c2a00442fc41a78c82004430340a581fa029407f41a587620a9a0d0c1cf0f3d064e0ef82aa80eb01d441e418787de035a07cc15901f105ee1fb80d68137026c0c941798022069a019c03303cd058610c81ba823f0fa40df40b182ce0582055c39904b1020614881e280eb0eac0e340718fae020201fc25b007d003e071800e8077004401d406b8372037c3f6837280bb0f1444f404f83ba0e3c1c0817b02f207d40db81b504ca0e8c08f84ba8083061c395400f801e0ed4209810d0c9a0104007807100ba217c0a180830156124c1da86510c76192c19681b9002602c2020c00f00e208e43f1885f00820174041804f0c76192c0d0807480bb01ac0384041832a0d1c02e8041016d0686055849304fe1514168821306560b3c0ff4147881e100c20540b185ca03aa038c00f01620034038814705421ce20a3c1ef002618f414e83db0f7e18d41ca865a816302c430b800f03de0a843198147005e07a430041478196051c27b85130ca20c443e086528163192c038c071001e104c14e87e080e302c417c8617001e01c401781a080eb01d432941a184e21802038c0710a2613dc45e840081630be431d80b1083e1942058c1a101da13b426b80b083430e5c0d18747034a06cc0ed8653073a0f9c24282d908fa150c2bb40b1844204fc0a0814302ae24fa027c3d90492191201bc02d0cfd003e0d0804f0c2e097401b80b1047a003c3a7810104ce0a6c11c87e3123a03cc1c282810132196c1778172801f003c1038602847b02c401b804f0c2e08ac11c87e310be055c326884909e2084a115c00f0c0103961a082ee816300dc12e804f0c2e02c40d080e50106192a072c3db05d2003407283cf0a760c0a0d0c413006d02c605881a1006e00340278617017e020c32340b1834200dc006822b017e02c2115c25d006e003c006804f0c2e039405f85ff04721f8c109885e834300dc00983e50c7101d61a181dd06ee03841108252806f183c0278617047a013c30b825d045600dc03a81a107b60a74027861702021efc137871a834307741ed88fd03ba13dc27a80030a221ef40d081b303561a0c17f871880eb01d4174c3db053a1efc329407589260d0c181853b0a8a1604417894b063e0bec1748359070e01d2181c4f7060502c61ed829d016100de0278617006e08f611e864c85ff0cf442a4037809e185c12e822b024200b41ed803703560654014870a806f0f6c14e82ff006e02c217fc3f9060613dc27a85450a22207447d87470366088418d82ff06b50c6e17f86808607077447e422b8456183a172c2d109d5099e0608015060508ae31d826704ba013c30b82e504721f8c115891d010600540798281052a029c13d891903a20cac20d871886072094411809910c10b96027861704ce08e43f1885f0456247417281b301e609ec14080a705290b960a1804f0c2e027c2758545042700542b180f305fe0db4140831d04260cac48c42d18a66151442582e506360b4418e42ff90aa205c2b142d187420e241ab82ff00e9099e300825d009e185c001851309ee13ac016885f047a051c188863b0c9a050c421809f023606cc13382b30ca6194416c833905a1099e329865104ce1f02137c37b04be02ee11c87e310c6217a041c2a106f6209404182390176002a12ec04f0c2e01ae035863281631efc388404f8c1e013c1d380130c760be419981ab04fa0f7c3268651023a0c0c43c8652812f135c28a8310809f183c325840d0162104c14e82b3001e02ac17c83210c0208ac3d6804f0ca612fc12e83bd117a102404b8353012609bc251404f833603941fe864d023a013c18182c5026619421fec469053a00341ed887b079e1f741fe43218642194c32788bd082b044c3264321868607742bd864e85f307bc319425d853a1df41de82f904ba0c82209c0130c75) (q (ReplayFast.packedGroup 6 0xec344401f84da007c3224061829e163409e82210156018407b40ab82ae02b2030c1b3072e068a00fc64b015e007c121855112720524030406b8042031a030c11b003604041c681570fc6058409a403187a61ce200fc0af00c2006c05d801f006201ac39386af00422164101893c80d7007c064893300970774329401f8036012c00f83d30155012e025893303ba1972025c04b00d5018605780bb0c9a006c03083d30e7204ac0a788710c1e0b1c32881130a6e0394327412b8036193403083d30e72183c08fc0c90c99018600d8101092e018424b860f0193032430040e38cce080c35640618042018407e80a5018f08640f580c680d71c84342806b0d51031e0f081608177007431d401f8e42007c391409d81a2008404e40af80ce02bc2a8814903fa090c08d80b18b060e32057c06707ba15bc08682950462006c1ee8141027e055c1c6811b01c603f201cc6a5034e1c2401b82c8803f0cb415b401d8072003c00e81ab07c6188a00ec01d0072003c311401d8632007400f818d0c61007618c801c80eb0774324401d803e02bc00e83e301da01d432440af853a0f8c1eb83f30c8a007e1da801e815315bc033810d11860f22027c0d301e5007e0808039001e188c027801f026d013e05480b0803f040400e8039001e188c1f1804f0ade217c0a4801f0fc60a743be80bb02e61e7413a404f8072003c31183e3092e013a030c1cf023d007e329801f0c95013e0278039001e04dc311404f818e040401c800f0c4601840588493015e108c329801f0e2a013c38c40af80c202bc30740c7818e183a08fc0e301f6093409a40e3829209540fe8812818f0a7401c800f0c460f8c3be8061015f105432740618072003c311806707c615bc05480af059a01842b2833b018e003c31183e3021a0a5411884b50585018601c80a9059a0f8c03040af8072003c31183e30ade019c054810d052a08c4157883b06761f2c3c1837f095102a614e813307fe090a044c035087901862b78067021a0a5411888cb0f060a0c253403980c20dc401c833300c20abc464830b003a0d8c04482e280c300e40c9862300c200e41398305030200e2044c39b0112024c0ca40618072195431982fd000e0b14066873500c20d0415c864480c3188c17e82cd06661e9c1398361051201841bc80af0c2d00e605480e3007104461f682cb08f504360a4812b106103a630781c30ca502fe0b1813c8153192c0548623053a007439c864f0c1e0edc066811d0c9a0f6c05f864504960d0c08283e70ca502a607488dd02661ecc185833d003a047c15982d7078e0da4054808b03a2075401a87c7027903a632586230caa0444098811d003a0a7439c810d01d218cc328855511c603b430b821109da050c3ed415582aa183a098c1110c46195446e81010262077c1c1861706de04740f685f5095a194208fc3190c89044646e864c81571ce43544061803a018201cc039015502b608d838c81570ed430740398c4602ac056803907c60074076863300ea194a01cc3e30202007446381c90072005c0b080a48163154412180b1031e0902056c0ab0c46195408080ad02d60404056818d01be135406e87750a5e0f8c211856f003a18cc326864b0ca2155425681e70c2e04b411f81cf014e050c0458247083a0cac0ce81b70886042c25e84988157012c311801d0156044408f81a911ba05f40d0815b0e4e1c3c00f86fa82b70f8c0ad80ed0e4a01d437c417d8e521c74389801f0df9047e05583e3003a05f4407811f06760c3404282e28223188c32a8197026e044432541a18e2e056c38c41118096188c05581110c4605ae00e865102b6193a088c3e30ade0f9c033801d092e00d4096861706de088c0888149052a130421e8437060e0bcc3e5883b0f561014195884101f9056e1f180e1076e153408d80fd01f606cc0a18246826f063431940858f72005c0a7812b010a15ca096c035047e04960a08149022b08bc14a411187c608fa055c33d0266090c3d981d7080e02ac23140e98456188a058c1d70559028e00a891880cf04b40d0400d801a00aa02bc17500ad01761e0805c8063077403382610a1e150429c80310e8d01ae196815a80c3031c0f883cc80a70e7c02b402b8056077c01381f300a6072c0d68061027a14fc088402f805e1a32030c1f3004e02c410a80a280af14d429e822480ab1444176402b8056188a01dc2dd007500c62b88221026d00b6018802d0cd5013616e812480570dac20986330c1e01ac030802b01d20b9c175812100ae013402a864f022a05ac44782d50be503a60e680e90a760ac415d41cd8c9e0ac4125406180560184325864f05d6092c06e83410686133c32985dd03f60fd4218406b80d61942057c3af0ca100ae05786d70ad602bc0158195050a07320b4c015123220cc42a40e989d6144c07440af815e1912074c3f102d6226c0a081430442242407440af8c1e02bc31d802b00260a7c3d680db02ab000c300412987260b7a08bc393067d01861f88060819f00b4496406182d6214c08a811704c5008e0038644801b05a403087c30ef208e409e87b7004600340a182210c46033c0ca81e9042618bc0aa85fa819f018409481690ef208e43db86f70c4605a4011813d0f86003406741378686152a067c2210286084a030c0cf026e008c11c87ad00c108e61ea87e48427) (ReplayFast.packedGroup 6 0x18cc004802f003a004400f810100320024003801b00161a9c350868d006202940d98055053100c600580090022007c00e86a70d1a088c00c801d0062014a005c01f001200740088497005a040400d800b00ee0292005c019000e0074018825f0c72125c00f801b003a03b426b851500160e7c40081a680171afc35d80f90d7900260088019000e0a8400d801d0166002c01c829300ce073c053804100e60b4c07e832f0662046c106805b05c20f340fa806103ba00243204039803a004400c856f00720a54351801d0032006c2b7812d003e001c02b86ff0e0e1c0c0e1870480230044307403b8076184c0d2401180960044017c627018d004600881010036029402580190ade007c00e849711d609540a482950f1a0134076807b02de00ba026c35110f2117c23d404b8032001c150801b0016004400e80b305a6012c0268293039e029c020807301fa0cbc198811b041a016c17083cd00c2002403a81f4809b012c00c856f00720a5402b807c8097006400382a10036002c008801d01660b4c0268293039e029c020807301fa0cbc198811b041a0b8402d83cd00c2002402581f480c3112417a831680b70d2c06a80a0809b00642b78039052a015c03040398542006c0058149115900463078067003e006401c805b00f201f400f856f0032001c076849711d600440a1839f0d861b14026866c80fb15bc00c8007003604b407684d70e222504386407980ce018400d801d01da135c28a82a5100201e203dc51509ae006c00e8141044201e40ee882d1032067a017c4d7092e00bc4a08079834e0e7c30d402f8c3200bc14b865e80c315bc00f801b025a193c074865480b7006400383e705421df400d80670ade043414a805700c203b430b839f0022021443c4057845e0d4443c81f901a601f4050405386ee1a9201cc3350aa2090c3e280a9012a096c08740318542176a00cc01b00fe007c080801907a60f740188035829e16343d68053027a23a402d80b28063006401a801b006100d600e80350c5e007401a801907ba0f841e8810101da145404b805700f600e202bc1b301ea22aa020c01b039e239a00cc4970032007c020856f0115010600f80890033007401a863d003a00d4020802d015a007401a8041003e006400e802d003e006c00e80ed01b604840f38057023213842a281b503660674046831e80ef06cc02bc0ed024214540dd829903690106020801d006a18f2020c01d006a1bcc06d854501da145400d801f03ce076c02b80fd023601041c6824502ae029c03c40578ade006c0d981cf00ae068c14a822100ed00d600d803500ff072400b88c701010166113809100b100d601a814f00fe007c08080b7092e00d600d8035006215bc01a801f00fe022e06380c480ff006c00e807f029e24e405980c10ace02f4045874d010e0d9408b407f8036153c00d807f07a61ce401a408b81ea073c05f4035806a02ac06d86110006180a03fc01f011200d4055807f003603f408d80350082091403380a701160cac0d2821d0cad01fe2b7801b006a007c0e7812d01da135c32c8611108e1d4c08d81db01f6015c03f40b787ba02da01ac26d003600d40e480c9002f005c0a7812e819300d40e488c7003602060d7822d044e016403680810529031647581490189031e00d81cf02c203f2062c8c3052a036405840bd829e006c060806f0ade189c49b40898ade006c02380d10162022409c88a6816f014c47540b3829e010c2b3835f027900d601a863301da025c32940af829a251203cc08b010e0cac0a080b3102a0282035c3fb0c2d00d600d8035015e00c400d801701fa15bc0358161048a230c0a0827700f101ae2b7801b01fa005c0358088815f00d40e781d3118602bc07a813c815f073c01a81d31186007c0578497028208ec13b80b180d208143e440af839e074c044c8c300c501fe0a4829480c7049409e4035803a040401a806307a20f841ee807b803601fc040807a8107029c02c407f83d6029c045823500fd01ee09a80f7029a095414a81f91141018e01a80170051010611780b0806b007c0eb81cf03a6010401a81d3039e007c00d810100c601ec14681350f7200a606d802902a901ee11d829500ef05243cc80fa80c7074c0e781b3003e03b428a8063052a07e402b40638036052407d8189027608840d18632806b073c0e981d7021a0a5400f81f900ae00d403b815d0e1d00d60d9810d052a0f9c01a849700c500d6076851507ce00d426084370112111417983bb02220a1c240822104120f2a031c0e300c30334082864e80af034c11780bd016e0e4403d837d07560282020c3d107ba03d409f813d02ae00d402b81db0081015e0c38278802300442ff405380360a4414781d302a6225a023c7cf004205ec062806306f900ee0bc8664803f011c00f80230c66006c030801f017600ec041861700ae180201dc03b07ba193201dc03b0046007a01dc6330176007c04184970c2e00ec05780530cce015c35440a9866a0802029c01f0106185c24b864d0052014a01dc01f0106185c24b82a1003602a42ed83fb018e199c357801103ba00ea063c1ff0d1200441d240af85421eea02bc01100ad007e023801e815b06fc090401f803e18ca055c0110c0500be0088604805b00b4017866280770f7400d8183019603bc0d984f70f3e03fc08d8143105a))) (q (q (ReplayFast.packedGroup 5 0x6c01182a107b2209c005800f109a0d241a0802f0ca5008e0118011005a193400981c48017002c319402f83ba041a008c0110035002e00d80050c46002c016c0bb0035002e00d80cd005a18042b0809b001e008c00d82a10caa01c447c81e90ca6048c30781910016193a016c0db02be077c30b402b8002185a014c05f0161009e16280cd0e5a03842b880dd099e12e40ee830102ca10fc15a842c8037006c3158029024e059c01381f707aa1d2a014c62b064e006a00fc02101a223340b88921018608bc058857f0af2238c01f803d05e20a5405c8859021e0df41c588c08017014447183b30016070410781e5043d007600080468017245c005401b801a18aa000c001003a0a7400a876d0c55000600a801b000200a40068903024d000600d800101820054051827b003e052c0a882950416074404e886d121a0cfa00fc0a30ace007c09440298036030400a80a7005208a414a814b11c6010c037818a8053029c00d8891123a0a5200dc22f009d006621d816d087100060de8019065e0cc41998015018201741e6801f029e00641978331002a0ccc060802900ba0f3400f81431046099c19a801b005a09ec0d981d90f12082c145802f0132085c015878b00022414222804506261042000c623098e11ec1dc809f01d600043f8815903c500ae1978331079a007c00a8823005a09ec0d983330c46050c015402f830a02e2016c0a7011e03cc127814b022900ae07684ed013e0afc0734029802a00ac00c832f06620ccc060805d079a053c00fc043061e159a00cc0151046006c00f81bd0032028c049884c803f03040a787730ace0dc410d8912803708cc07988c50282052c0a88281117e0a5200cc01502d20d1442a401783720efa008c0050c45002e0368294801303b40ba8616800f0dbc30b4005803200143b381c9035a0a8400d88c7002e0162002c0190542006c39c80050c16001400c801d00120f74150801f020200d433e80ac800b002c00483dd00320a8400f801d0202001401a81c7000e0104195803b0d450016004800b039e0a3c1ee80190542007c00d8101006a00440768083003a025c01b8005014e069c04381eb03620d4405a80a08023040400f800907ba006415080350051002e319800b0012040400f83dd00320a8401a83e1002200740168121037606d411183770702069c0ed88f9092208da008c0090202007c1ee8019054200d403580f080170024080801f07ba0064150803507c20074057806302ae23e4248800b01da0c5426b872b03b608dc357400b802200dc076812109ae025c395800b034d004600380ed023e135c04b872b0e22002e0ed82368013) (ReplayFast.packedGroup 4 0x185c1b3832d04d61942001c633003600143118003002a006c001800f01da1454009800100120cac003819900520cb400c86550c2e194439e80110532191432981b305b2081a003c0030002001c00d800f01be139c076801305b6002c0a180171086046c08e80190ca2193400881470ca5002606d85450011002e0248021027d002600d800f0c2e00a41b386548007002c32586010012191400680db0026006c0018533001e001430780250022194c1f982c1058a00ca008c00b0caa0ddc1108223003900360048645000e006c1a0800f0c9e195406b83550ca5002600d80db0a76003c003800500120d043d882b9021605dc162832b0c9e1954328864d004e00343294009803600240ed802f0701002630080130012036c00187d50c1d001e0038011003e183c0678600803f18cc00880ed000e004c00cc60f073e00aa003c00b0c66004400d800f000a248446681710286088400b80df09ce210c32a864b0ca2006400f81e907020e0c00381030b7d003616c800d081e253c46c401d803a185a011c0230053002c32540238016194c00286450c4618cc0078655066e185c119801c80430944475401982e200a40b880690042019400c400b802200b4011800b0036003c01886510caa0ebc01540318ca219540a28600805f21a408440238022)) (q (ReplayFast.packedGroup 1 0x4c0aa40098036001400386230026185c1d2860e800f0a8c00d8005000e0a1406d860103be05fc30b400786ba066c00d802303de195406d85450002) (ReplayFast.packedGroup 0 0x2d000600a400480010036001c06d80050c46)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14326 : (runProg 6 (evenMask 217) (s14326,get4 s14326 0) p14326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h37 h50 h51 h53 h57 h68 h69 h74 h75 h85 h101 h117 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z5997 u4 4) u37 37) u68 68) u101 101)
  have u80 := (R (R (R (R Z5998 u4 4) u37 37) u68 68) u101 101)
  have u64 := (R (R (R (R Z5999 u4 4) u37 37) u68 68) u101 101)
  have u128 := (R (R (R (R Z6000 u4 4) u37 37) u68 68) u101 101)
  have u54 := (R (R (R (R (R Z6858 u4 4) u37 37) u68 68) u101 101) u118 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s14326 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u32 Z1418 32),Z2668,(R (R (R (R Z6723 u4 4) u37 37) u68 68) u101 101)⟩,⟨(R u74 Z501 74),(R u96 Z1606 96),Z3052,(R (R Z7001 u37 37) u101 101)⟩,⟨Z936,(R u48 Z2050 48),Z3527,(R (R Z7741 u37 37) u101 101)⟩,⟨(R u32 Z1218 32),(R Z2345 u101 101),Z3880,(R u32 Z1218 32)⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),Z1466,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R (R Z6796 u4 4) u68 68)⟩,⟨(R u75 (R Z561 u73 73) 75),(R u113 (R u65 Z1705 65) 113),Z3147,Z7128⟩,⟨(R Z1010 u4 4),Z2110,Z3577,(R (R Z7805 u37 37) u101 101)⟩,⟨(R (R Z1278 u9 9) u57 57),(R u48 Z2402 48),Z4181,(R (R Z1278 u9 9) u57 57)⟩⟩,⟨⟨Z293,(R u32 Z1522 32),(R u54 Z2841 54),(R (R Z6846 u4 4) u68 68)⟩,⟨(R u74 Z702 74),Z1815,Z3255,(R (R Z7453 u37 37) u101 101)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z2189,Z3699,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u74 Z1336 74),(R u112 Z2472 112),Z4405,(R u74 Z1336 74)⟩⟩,⟨⟨(R Z347 u69 69),(R u32 Z1573 32),(R Z2993 u121 121),Z6888⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z1973 u101 101) u118 118),Z3449,Z7594⟩,⟨(R u85 Z1175 85),(R u112 Z2279 112),Z3820,(R u85 Z1175 85)⟩,⟨Z1382,(R u113 Z2557 113),Z4665,Z1382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1431 32),Z2675,(R (R Z6730 u4 4) u68 68)⟩,⟨(R u74 (R Z507 u73 73) 74),(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3092,(R (R Z7014 u37 37) u101 101)⟩,⟨(R (R Z962 u3 3) u51 51),(R u112 Z2065 112),Z3539,Z7752⟩,⟨(R u96 Z1232 96),(R u48 Z2350 48),Z3954,(R u96 Z1232 96)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u85 Z1500 85),Z2797,(R (R Z6808 u4 4) u68 68)⟩,⟨(R u75 (R u74 Z595 74) 75),(R Z1737 u50 50),(R (R Z3156 u117 117) u121 121),(R (R Z7146 u37 37) u101 101)⟩,⟨Z1024,(R (R Z2135 u73 73) u121 121),Z3614,(R (R Z7817 u37 37) u101 101)⟩,⟨(R (R Z1301 u73 73) u81 81),(R u48 Z2411 48),Z4233,(R (R Z1301 u73 73) u81 81)⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1533 32),(R (R Z2888 u118 118) u128 128),(R (R Z6854 u4 4) u68 68)⟩,⟨Z724,Z1847,Z3317,(R (R Z7493 u37 37) u101 101)⟩,⟨(R u85 Z1122 85),(R u75 Z2224 75),Z3735,(R u85 Z1122 85)⟩,⟨(R u74 Z1341 74),(R u112 Z2478 112),Z4449,(R u74 Z1341 74)⟩⟩,⟨⟨(R Z352 u69 69),(R u32 Z1578 32),Z2999,Z6933⟩,⟨(R Z906 u50 50),Z1995,Z3491,(R (R Z7609 u37 37) u101 101)⟩,⟨(R u85 Z1186 85),(R u112 Z2286 112),Z3842,(R u85 Z1186 85)⟩,⟨(R u75 Z1394 75),(R u113 Z2604 113),Z4701,(R u75 Z1394 75)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u96 Z1446 96),Z2679,(R (R Z6741 u4 4) u68 68)⟩,⟨(R u75 Z546 75),(R u96 Z1649 96),(R Z3104 u128 128),(R (R Z7087 u37 37) u101 101)⟩,⟨(R Z983 u81 81),(R u112 Z2073 112),Z3559,(R (R Z7774 u37 37) u101 101)⟩,⟨(R u96 Z1241 96),(R u112 Z2378 112),Z4017,(R u96 Z1241 96)⟩⟩,⟨⟨(R u1 Z205 1),(R u85 Z1507 85),(R (R Z2813 u51 51) u53 53),(R (R Z6830 u4 4) u68 68)⟩,⟨(R Z644 u9 9),Z1763,(R Z3207 u128 128),(R (R Z7151 u37 37) u101 101)⟩,⟨(R Z1038 u68 68),(R u74 Z2169 74),Z3632,(R Z1038 u68 68)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R u112 Z2431 112),Z4333,(R (R (R Z1306 u73 73) u81 81) u121 121)⟩⟩,⟨⟨Z309,(R u96 Z1548 96),Z2946,(R (R (R (R Z6860 u4 4) u37 37) u68 68) u101 101)⟩,⟨(R u75 Z761 75),(R Z1866 u68 68),Z3325,Z7499⟩,⟨(R u85 Z1129 85),(R u75 Z2231 75),Z3765,(R u85 Z1129 85)⟩,⟨(R u74 Z1349 74),(R u113 Z2506 113),Z4601,(R u74 Z1349 74)⟩⟩,⟨⟨Z395,(R u32 Z1582 32),(R (R Z3023 u51 51) u57 57),(R (R Z6951 u37 37) u101 101)⟩,⟨Z922,Z2023,Z3500,Z7629⟩,⟨(R u85 Z1190 85),(R Z2319 u37 37),Z3855,(R u85 Z1190 85)⟩,⟨Z1399,(R u113 Z2614 113),Z4721,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u96 Z1456 96),(R u54 Z2750 54),(R (R Z6789 u4 4) u68 68)⟩,⟨(R u75 Z556 75),(R u49 (R u1 Z1675 1) 49),(R (R Z3127 u53 53) u57 57),Z7103⟩,⟨(R Z988 u81 81),Z2084,Z3566,(R (R Z7800 u37 37) u101 101)⟩,⟨(R u96 Z1247 96),(R u112 Z2388 112),Z4045,(R u96 Z1247 96)⟩⟩,⟨⟨Z267,(R u85 Z1512 85),(R Z2836 u117 117),(R (R Z6839 u4 4) u68 68)⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z1789 u3 3) u51 51),Z3222,(R (R Z7445 u37 37) u101 101)⟩,⟨(R u85 Z1070 85),(R u74 Z2178 74),Z3647,(R u85 Z1070 85)⟩,⟨Z1316,(R u112 Z2435 112),Z4361,Z1316⟩⟩,⟨⟨Z320,(R u96 Z1558 96),(R (R Z2971 u50 50) u57 57),(R (R Z6865 u4 4) u68 68)⟩,⟨(R u75 Z767 75),(R Z1870 u68 68),Z3339,(R (R Z7542 u37 37) u101 101)⟩,⟨Z1167,(R u48 Z2253 48),Z3773,Z1167⟩,⟨Z1355,(R u113 Z2550 113),Z4629,Z1355⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R u96 Z1602 96),(R Z3047 u121 121),Z6968⟩,⟨(R Z931 u81 81),(R Z2029 u101 101),Z3506,(R (R Z7708 u37 37) u101 101)⟩,⟨(R u32 Z1209 32),Z2334,Z3868,(R u32 Z1209 32)⟩,⟨(R u75 Z1405 75),Z2628,(R (R Z6716 u4 4) u68 68),(R u75 Z1405 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u32 Z1419 32),Z2670,(R (R Z6724 u4 4) u68 68)⟩,⟨(R u74 Z503 74),(R u96 Z1607 96),Z3054,(R (R Z7009 u37 37) u101 101)⟩,⟨Z941,(R u112 Z2058 112),Z3528,(R (R Z7744 u37 37) u101 101)⟩,⟨(R u32 Z1219 32),(R Z2346 u101 101),Z3881,(R u32 Z1219 32)⟩⟩,⟨⟨(R u65 Z126 65),Z1485,Z2787,(R (R (R (R Z6798 u4 4) u37 37) u68 68) u101 101)⟩,⟨(R u75 (R Z562 u73 73) 75),Z1712,(R (R Z3152 u117 117) u121 121),(R (R Z7129 u37 37) u101 101)⟩,⟨Z1011,(R Z2130 u121 121),Z3579,(R (R Z7806 u37 37) u101 101)⟩,⟨(R (R Z1279 u9 9) u57 57),(R u48 Z2407 48),Z4193,(R (R Z1279 u9 9) u57 57)⟩⟩,⟨⟨(R Z294 u69 69),(R u32 Z1523 32),(R u54 Z2853 54),(R (R Z6847 u4 4) u68 68)⟩,⟨(R u74 Z703 74),Z1817,(R Z3259 u128 128),Z7458⟩,⟨Z1095,Z2203,Z3703,Z1095⟩,⟨Z1337,(R u112 Z2473 112),Z4413,Z1337⟩⟩,⟨⟨(R Z348 u69 69),(R u32 Z1574 32),(R Z2995 u121 121),Z6891⟩,⟨Z883,(R (R Z1974 u101 101) u118 118),Z3460,Z7596⟩,⟨(R u85 Z1177 85),(R u112 Z2280 112),Z3821,(R u85 Z1177 85)⟩,⟨Z1388,(R u113 Z2558 113),Z4673,Z1388⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R u96 Z1440 96),Z2676,(R (R Z6737 u4 4) u68 68)⟩,⟨(R u74 (R Z509 u73 73) 74),(R u96 Z1644 96),(R Z3100 u128 128),Z7069⟩,⟨Z967,(R u112 Z2067 112),Z3540,(R (R Z7769 u37 37) u101 101)⟩,⟨(R u96 Z1235 96),(R u112 Z2375 112),Z3981,(R u96 Z1235 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1501 85),Z2807,(R (R (R (R Z6810 u4 4) u37 37) u68 68) u101 101)⟩,⟨Z618,Z1760,(R (R Z3157 u117 117) u121 121),(R (R Z7148 u37 37) u101 101)⟩,⟨Z1028,Z2136,Z3615,Z1028⟩,⟨(R (R Z1302 u81 81) u121 121),(R u112 Z2428 112),Z4237,(R (R Z1302 u81 81) u121 121)⟩⟩,⟨⟨Z300,(R u32 Z1534 32),(R (R Z2890 u118 118) u128 128),(R (R (R (R Z6856 u4 4) u37 37) u68 68) u101 101)⟩,⟨Z738,Z1852,Z3318,Z7494⟩,⟨(R u85 Z1124 85),(R u75 Z2228 75),Z3756,(R u85 Z1124 85)⟩,⟨Z1342,(R u112 Z2481 112),Z4461,Z1342⟩⟩,⟨⟨Z356,(R u32 Z1579 32),Z3005,Z6936⟩,⟨(R Z908 u50 50),Z1996,Z3495,(R (R Z7610 u37 37) u101 101)⟩,⟨(R u85 Z1187 85),(R u112 Z2287 112),Z3847,(R u85 Z1187 85)⟩,⟨(R u75 Z1396 75),(R u113 Z2605 113),Z4705,(R u75 Z1396 75)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z1450 96),Z2680,(R (R Z6742 u4 4) u68 68)⟩,⟨(R u75 Z547 75),(R u96 Z1652 96),Z3105,Z7088⟩,⟨(R Z984 u81 81),(R u112 Z2074 112),Z3560,(R (R Z7775 u37 37) u101 101)⟩,⟨(R u96 Z1242 96),(R u112 Z2385 112),Z4029,(R u96 Z1242 96)⟩⟩,⟨⟨Z247,(R u85 Z1509 85),Z2823,(R (R (R (R Z6831 u4 4) u37 37) u68 68) u101 101)⟩,⟨Z647,Z1765,(R (R Z3208 u118 118) u128 128),Z7398⟩,⟨(R Z1039 u68 68),(R u74 Z2171 74),Z3639,(R Z1039 u68 68)⟩,⟨Z1307,(R u112 Z2432 112),Z4337,Z1307⟩⟩,⟨⟨Z310,(R u96 Z1549 96),Z2959,(R (R (R (R Z6861 u4 4) u37 37) u68 68) u101 101)⟩,⟨(R u75 Z762 75),(R Z1867 u68 68),Z3326,Z7500⟩,⟨Z1138,(R u75 Z2234 75),Z3767,Z1138⟩,⟨(R u74 Z1350 74),(R u113 Z2509 113),Z4605,(R u74 Z1350 74)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R u96 Z1599 96),(R (R Z3025 u51 51) u57 57),Z6962⟩,⟨Z925,(R Z2025 u101 101),Z3501,(R (R Z7689 u37 37) u101 101)⟩,⟨Z1199,Z2327,Z3861,Z1199⟩,⟨(R u75 Z1400 75),(R u113 Z2615 113),Z4770,(R u75 Z1400 75)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u96 Z1457 96),(R u54 Z2754 54),(R (R Z6791 u4 4) u68 68)⟩,⟨(R u75 Z557 75),(R u49 (R u1 Z1679 1) 49),(R (R Z3130 u53 53) u57 57),Z7104⟩,⟨Z989,(R (R Z2107 u9 9) u57 57),Z3572,(R (R Z7801 u37 37) u101 101)⟩,⟨Z1254,(R u112 Z2389 112),Z4101,Z1254⟩⟩,⟨⟨Z272,Z1515,(R Z2837 u117 117),(R (R (R (R Z6840 u4 4) u37 37) u68 68) u101 101)⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z1791 u3 3) u51 51),(R Z3235 u64 64),Z7449⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u74 Z2180 74),Z3649,(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1328 u10 10),(R u112 Z2436 112),Z4389,(R Z1328 u10 10)⟩⟩,⟨⟨Z332,(R u96 Z1559 96),Z2985,(R (R Z6867 u4 4) u68 68)⟩,⟨(R Z774 u80 80),Z1924,Z3372,Z7562⟩,⟨(R Z1169 u21 21),(R u112 Z2269 112),Z3774,(R Z1169 u21 21)⟩,⟨Z1360,(R u113 Z2551 113),Z4633,Z1360⟩⟩,⟨⟨(R u74 Z497 74),(R u96 Z1603 96),(R Z3048 u121 121),Z6970⟩,⟨(R Z932 u81 81),(R u48 Z2035 48),Z3508,(R (R Z7709 u37 37) u101 101)⟩,⟨(R u32 Z1210 32),Z2340,Z3869,(R u32 Z1210 32)⟩,⟨(R u75 Z1406 75),Z2647,(R (R Z6720 u4 4) u68 68),(R u75 Z1406 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),(R u32 Z1424 32),Z2673,(R (R Z6727 u4 4) u68 68)⟩,⟨(R u74 Z504 74),(R u96 Z1608 96),Z3080,(R (R Z7010 u37 37) u101 101)⟩,⟨(R (R Z959 u3 3) u51 51),(R u112 Z2061 112),Z3536,(R (R Z7746 u37 37) u101 101)⟩,⟨(R u32 Z1221 32),(R Z2347 u101 101),Z3884,(R u32 Z1221 32)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1487 u21 21),Z2795,(R (R Z6799 u4 4) u68 68)⟩,⟨(R u75 (R Z564 u73 73) 75),(R Z1735 u50 50),(R (R Z3153 u117 117) u121 121),Z7135⟩,⟨Z1016,(R (R Z2133 u73 73) u121 121),Z3591,(R (R Z7813 u37 37) u101 101)⟩,⟨(R (R Z1280 u9 9) u57 57),(R u48 Z2408 48),Z4197,(R (R Z1280 u9 9) u57 57)⟩⟩,⟨⟨(R Z295 u69 69),(R u32 Z1530 32),Z2872,(R (R (R (R Z6848 u4 4) u37 37) u68 68) u101 101)⟩,⟨(R u74 Z704 74),Z1818,(R Z3260 u128 128),Z7460⟩,⟨(R u54 Z1114 54),Z2217,Z3704,(R u54 Z1114 54)⟩,⟨Z1338,(R u112 Z2474 112),Z4417,Z1338⟩⟩,⟨⟨(R Z349 u69 69),(R u32 Z1576 32),(R Z2996 u121 121),Z6892⟩,⟨Z897,(R (R Z1975 u101 101) u118 118),Z3465,(R (R Z7605 u37 37) u101 101)⟩,⟨(R u85 Z1178 85),(R u112 Z2281 112),Z3823,(R u85 Z1178 85)⟩,⟨(R u75 Z1389 75),(R u113 Z2602 113),Z4693,(R u75 Z1389 75)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1444 96),Z2677,(R (R Z6738 u4 4) u68 68)⟩,⟨(R u74 (R Z510 u73 73) 74),(R u96 Z1645 96),(R Z3101 u128 128),Z7072⟩,⟨Z968,(R u112 Z2070 112),Z3542,(R (R Z7772 u37 37) u101 101)⟩,⟨(R u96 Z1236 96),(R u112 Z2376 112),Z3993,(R u96 Z1236 96)⟩⟩,⟨⟨(R u1 Z195 1),(R u85 Z1503 85),(R (R Z2808 u51 51) u53 53),(R (R Z6816 u4 4) u68 68)⟩,⟨Z621,Z1761,(R u54 Z3163 54),(R (R Z7149 u37 37) u101 101)⟩,⟨Z1030,Z2144,Z3616,Z1030⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R u112 Z2429 112),Z4249,(R (R (R Z1304 u73 73) u81 81) u121 121)⟩⟩,⟨⟨Z304,(R u96 Z1546 96),(R Z2891 u128 128),(R (R (R (R Z6857 u4 4) u37 37) u68 68) u101 101)⟩,⟨(R (R Z747 u11 11) u16 16),Z1856,Z3320,Z7497⟩,⟨(R u85 Z1126 85),Z2229,Z3759,(R u85 Z1126 85)⟩,⟨(R u74 Z1343 74),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4493,(R u74 Z1343 74)⟩⟩,⟨⟨(R Z377 u16 16),(R u32 Z1580 32),Z3018,Z6937⟩,⟨Z920,Z2002,Z3496,(R (R Z7611 u37 37) u101 101)⟩,⟨(R u85 Z1188 85),Z2295,Z3852,(R u85 Z1188 85)⟩,⟨Z1397,(R u113 Z2612 113),Z4713,Z1397⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u96 Z1451 96),(R u54 Z2748 54),(R (R Z6783 u4 4) u68 68)⟩,⟨(R u75 Z548 75),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3109,Z7091⟩,⟨(R Z985 u81 81),(R u112 Z2076 112),Z3561,(R (R Z7797 u37 37) u101 101)⟩,⟨(R u96 Z1244 96),(R u112 Z2386 112),Z4033,(R u96 Z1244 96)⟩⟩,⟨⟨Z261,(R u85 Z1510 85),(R Z2834 u117 117),(R (R Z6832 u4 4) u68 68)⟩,⟨Z648,Z1770,(R (R Z3210 u118 118) u128 128),(R (R Z7415 u37 37) u101 101)⟩,⟨(R Z1040 u68 68),(R u74 Z2172 74),Z3641,(R Z1040 u68 68)⟩,⟨Z1311,(R u112 Z2433 112),Z4349,Z1311⟩⟩,⟨⟨Z315,(R u96 Z1556 96),Z2962,(R (R (R (R Z6862 u4 4) u37 37) u68 68) u101 101)⟩,⟨(R u75 Z763 75),(R Z1868 u68 68),Z3327,(R (R Z7514 u37 37) u101 101)⟩,⟨(R Z1147 u118 118),(R u75 Z2235 75),Z3769,(R Z1147 u118 118)⟩,⟨(R u74 Z1352 74),(R u113 Z2513 113),Z4609,(R u74 Z1352 74)⟩⟩,⟨⟨(R Z403 u80 80),(R u96 Z1600 96),Z3035,(R (R Z6963 u37 37) u101 101)⟩,⟨Z927,(R Z2026 u101 101),Z3503,(R (R Z7697 u37 37) u101 101)⟩,⟨Z1201,Z2328,Z3865,Z1201⟩,⟨(R u75 Z1402 75),(R u113 Z2616 113),Z5410,(R u75 Z1402 75)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u96 Z1458 96),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R (R Z6793 u4 4) u68 68)⟩,⟨(R u75 (R Z559 u73 73) 75),(R u113 (R u65 Z1695 65) 113),(R (R Z3131 u53 53) u57 57),Z7106⟩,⟨Z993,(R (R Z2108 u9 9) u57 57),Z3574,(R (R Z7802 u37 37) u101 101)⟩,⟨Z1255,(R u112 Z2390 112),Z4153,Z1255⟩⟩,⟨⟨Z285,(R u32 Z1520 32),(R Z2839 u117 117),(R (R Z6841 u4 4) u68 68)⟩,⟨(R (R Z670 u69 69) u73 73),Z1813,(R Z3236 u64 64),Z7451⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u74 Z2182 74),Z3651,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1331 u10 10),(R u112 Z2437 112),Z4401,(R Z1331 u10 10)⟩⟩,⟨⟨Z343,(R u96 Z1560 96),Z2987,(R (R Z6872 u4 4) u68 68)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u54 Z1943 54),Z3397,(R (R Z7580 u37 37) u101 101)⟩,⟨(R Z1170 u21 21),(R u112 Z2273 112),Z3810,(R Z1170 u21 21)⟩,⟨Z1375,(R u113 Z2552 113),Z4641,Z1375⟩⟩,⟨⟨(R u74 Z498 74),(R u96 Z1604 96),(R Z3049 u121 121),(R (R Z6984 u37 37) u101 101)⟩,⟨(R Z933 u81 81),(R u48 Z2039 48),Z3510,(R (R Z7711 u37 37) u101 101)⟩,⟨(R u32 Z1215 32),(R Z2342 u101 101),Z3871,(R u32 Z1215 32)⟩,⟨Z1413,Z2648,(R (R Z6721 u4 4) u68 68),Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1430 32),Z2674,(R (R Z6729 u4 4) u68 68)⟩,⟨(R u74 (R Z506 u73 73) 74),Z1624,Z3086,(R (R Z7013 u37 37) u101 101)⟩,⟨(R (R Z960 u3 3) u51 51),(R u112 Z2064 112),Z3538,(R (R Z7747 u37 37) u101 101)⟩,⟨(R u96 Z1229 96),(R u48 Z2349 48),Z3886,(R u96 Z1229 96)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R u85 Z1497 85),Z2796,(R (R Z6807 u4 4) u68 68)⟩,⟨(R u75 (R u74 Z594 74) 75),(R Z1736 u50 50),(R Z3155 u117 117),Z7136⟩,⟨Z1017,(R (R Z2134 u73 73) u121 121),Z3613,(R (R Z7815 u37 37) u101 101)⟩,⟨Z1281,(R u48 Z2409 48),Z4221,Z1281⟩⟩,⟨⟨(R Z296 u69 69),(R u32 Z1531 32),(R (R Z2887 u118 118) u128 128),(R (R Z6849 u4 4) u68 68)⟩,⟨(R Z721 u80 80),Z1821,(R Z3261 u128 128),Z7492⟩,⟨(R Z1116 u21 21),(R u75 Z2219 75),Z3706,(R Z1116 u21 21)⟩,⟨(R u74 Z1339 74),(R u112 Z2477 112),Z4433,(R u74 Z1339 74)⟩⟩,⟨⟨(R Z350 u69 69),(R u32 Z1577 32),(R Z2997 u121 121),(R (R Z6893 u37 37) u101 101)⟩,⟨(R Z905 u50 50),Z1977,Z3488,(R (R Z7608 u37 37) u101 101)⟩,⟨(R u85 Z1185 85),(R u112 Z2285 112),Z3830,(R u85 Z1185 85)⟩,⟨Z1390,(R u113 Z2603 113),Z4697,Z1390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1445 96),Z2678,(R (R (R (R Z6740 u4 4) u37 37) u68 68) u101 101)⟩,⟨(R u75 Z543 75),(R u96 Z1648 96),(R Z3103 u128 128),Z7082⟩,⟨Z972,(R u112 Z2071 112),Z3555,(R (R Z7773 u37 37) u101 101)⟩,⟨(R u96 Z1238 96),(R u112 Z2377 112),Z4013,(R u96 Z1238 96)⟩⟩,⟨⟨(R u1 Z199 1),(R u85 Z1506 85),(R (R Z2810 u51 51) u53 53),(R (R Z6829 u4 4) u68 68)⟩,⟨(R Z643 u9 9),Z1762,(R (R Z3206 u118 118) u128 128),(R (R Z7150 u37 37) u101 101)⟩,⟨(R Z1036 u68 68),(R u74 Z2166 74),Z3617,(R Z1036 u68 68)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R u112 Z2430 112),Z4293,(R (R (R Z1305 u73 73) u81 81) u121 121)⟩⟩,⟨⟨Z308,(R u96 Z1547 96),(R (R Z2892 u118 118) u128 128),(R (R (R (R Z6859 u4 4) u37 37) u68 68) u101 101)⟩,⟨(R (R Z749 u11 11) u16 16),Z1858,Z3322,Z7498⟩,⟨(R u85 Z1127 85),(R u75 Z2230 75),Z3763,(R u85 Z1127 85)⟩,⟨(R u74 Z1347 74),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z4533,(R u74 Z1347 74)⟩⟩,⟨⟨Z382,(R u32 Z1581 32),(R (R Z3021 u51 51) u57 57),Z6946⟩,⟨Z921,Z2022,Z3498,Z7627⟩,⟨(R u85 Z1189 85),Z2314,Z3854,(R u85 Z1189 85)⟩,⟨(R u75 Z1398 75),(R u113 Z2613 113),Z4717,(R u75 Z1398 75)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 Z1452 96),(R u54 Z2749 54),(R (R (R (R Z6785 u4 4) u37 37) u68 68) u101 101)⟩,⟨(R u75 Z555 75),(R u49 (R u1 Z1669 1) 49),Z3121,(R (R Z7099 u37 37) u101 101)⟩,⟨(R Z986 u81 81),Z2079,Z3564,(R (R Z7799 u37 37) u101 101)⟩,⟨(R u96 Z1245 96),(R u112 Z2387 112),Z4041,(R u96 Z1245 96)⟩⟩,⟨⟨Z263,Z1511,(R Z2835 u117 117),(R (R Z6836 u4 4) u68 68)⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z1788 u3 3) u51 51),Z3211,Z7419⟩,⟨(R Z1041 u68 68),(R u74 Z2177 74),Z3644,(R Z1041 u68 68)⟩,⟨Z1314,(R u112 Z2434 112),Z4353,Z1314⟩⟩,⟨⟨Z316,(R u96 Z1557 96),(R (R Z2970 u50 50) u57 57),(R (R Z6863 u4 4) u68 68)⟩,⟨Z765,(R Z1869 u68 68),Z3328,(R (R Z7531 u37 37) u101 101)⟩,⟨Z1148,(R u48 Z2247 48),Z3771,Z1148⟩,⟨(R u74 Z1353 74),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z4613,(R u74 Z1353 74)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R u96 Z1601 96),(R Z3046 u121 121),Z6967⟩,⟨(R Z930 u81 81),(R Z2027 u101 101),Z3505,(R (R Z7706 u37 37) u101 101)⟩,⟨(R u32 Z1206 32),Z2333,Z3866,(R u32 Z1206 32)⟩,⟨(R u75 Z1403 75),(R u113 Z2617 113),(R (R Z6713 u4 4) u68 68),(R u75 Z1403 75)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1463,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R (R Z6795 u4 4) u68 68)⟩,⟨(R u75 (R Z560 u73 73) 75),(R u113 (R u65 Z1701 65) 113),Z3141,(R (R Z7120 u37 37) u101 101)⟩,⟨Z996,(R (R Z2109 u9 9) u57 57),Z3575,(R (R Z7804 u37 37) u101 101)⟩,⟨(R Z1275 u9 9),Z2401,Z4169,(R Z1275 u9 9)⟩⟩,⟨⟨Z287,(R u32 Z1521 32),Z2840,(R (R Z6842 u4 4) u68 68)⟩,⟨Z671,Z1814,Z3248,Z7452⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z2183,Z3686,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1335,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4404,Z1335⟩⟩,⟨⟨Z346,(R u96 Z1561 96),Z2988,(R (R Z6879 u4 4) u68 68)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z1971 u101 101) u118 118),Z3447,(R (R Z7589 u37 37) u101 101)⟩,⟨(R Z1171 u21 21),(R u112 Z2274 112),Z3813,(R Z1171 u21 21)⟩,⟨(R Z1381 u11 11),(R u113 Z2556 113),Z4645,(R Z1381 u11 11)⟩⟩,⟨⟨(R u74 Z500 74),(R u96 Z1605 96),(R Z3051 u121 121),(R (R Z6993 u37 37) u101 101)⟩,⟨(R Z934 u81 81),(R u48 Z2041 48),Z3512,(R (R Z7733 u37 37) u101 101)⟩,⟨(R u32 Z1216 32),(R Z2343 u101 101),Z3875,(R u32 Z1216 32)⟩,⟨(R u32 Z1414 32),Z2664,(R (R Z6722 u4 4) u68 68),(R u32 Z1414 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14326 ok14326)
