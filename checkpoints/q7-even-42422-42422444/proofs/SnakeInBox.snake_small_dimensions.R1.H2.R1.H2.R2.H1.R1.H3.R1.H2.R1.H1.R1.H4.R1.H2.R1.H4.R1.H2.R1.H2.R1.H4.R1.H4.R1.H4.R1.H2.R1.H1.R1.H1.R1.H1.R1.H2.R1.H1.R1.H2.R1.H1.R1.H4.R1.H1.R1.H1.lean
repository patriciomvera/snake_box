import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s12900 : Store4 := (node (node (node (node (node (lf 548875) (lf 128107668906183) (lf 1139548161054572732) (lf 8560235084195285319694)) (node (lf 10404369013426366930954) (lf 134154915848402) (lf 3342675) (lf 10404369013426366930954)) (node (lf 12483674284) (lf 6376087583) (lf 927828389891956766) (lf 12483674284)) (node (lf 16711622809) (lf 201219084517454) (lf 1144046255204073539) (lf 16711622809))) (node (node (lf 13356032135) (lf 121509793849485) (lf 3260675) (lf 90170288537626)) (node (lf 122058542669978) (lf 999917878962176198) (lf 3228003) (lf 122058542669978)) (node (lf 11745419407) (lf 1827025) (lf 918828887084392492) (lf 11745419407)) (node (lf 16980091061) (lf 1675405039931916340) (lf 90169080578056) (lf 16980091061))) (node (node (lf 112711552868493) (lf 5436465225) (lf 3178789) (lf 115459861659686)) (node (lf 1026919682362613892) (lf 51133398278219) (lf 3178869) (lf 1026919682362613892)) (node (lf 20535754804) (lf 16577798375) (lf 1116991671687995444) (lf 20535754804)) (node (lf 1564849) (lf 9372063017957968232630) (lf 84671790792716) (lf 1564849))) (node (node (lf 10035389090457605750792) (lf 1522263958689046594) (lf 3359035) (lf 127557442535506)) (node (lf 57727112224777) (lf 138003407790235) (lf 783705504496336912) (lf 57727112224777)) (node (lf 7986405415) (lf 9150666052579048063144) (lf 1144026463994478659) (lf 7986405415)) (node (lf 1468220762757849154) (lf 69827377979451) (lf 1163278) (lf 1468220762757849154)))) (node (node (node (lf 1597573) (lf 1044953874766045320) (lf 8523833463) (lf 135250265948186)) (node (lf 981871590655615122) (lf 52232641470535) (lf 3408215) (lf 981871590655615122)) (node (lf 1417261) (lf 14967070935) (lf 1116979577060089886) (lf 1417261)) (node (lf 12685107355) (lf 925777) (lf 6862999529118679597084) (lf 12685107355))) (node (node (lf 7379382255801213173892) (lf 1695823) (lf 3350935) (lf 115459056353306)) (node (lf 160531650773029) (lf 8120901719) (lf 3178857) (lf 160531650773029)) (node (lf 7583703057) (lf 122060556402896) (lf 1135001672419401772) (lf 7583703057)) (node (lf 4228341815) (lf 9298276040563618513108) (lf 115457848393736) (lf 4228341815))) (node (node (lf 918828892453707908) (lf 7583965201) (lf 3162407) (lf 137450094542886)) (node (lf 161631833489447) (lf 67626072629275) (lf 3211639) (lf 161631833489447)) (node (lf 434213) (lf 16577781927) (lf 963872580610580538) (lf 434213)) (node (lf 104466222612656) (lf 2039929) (lf 111060070252556) (lf 104466222612656))) (node (node (lf 936845489248256136) (lf 120410953375891) (lf 3293511) (lf 135255500439656)) (node (lf 128104447402149) (lf 8389369947) (lf 1134986279256612880) (lf 128104447402149)) (node (lf 135252682408119) (lf 9150666052578913616040) (lf 1135020364117164099) (lf 135252682408119)) (node (lf 127008023109831) (lf 1702429936633724986) (lf 9076491716680959082510) (lf 127008023109831)))) (node (node (node (lf 9463472261) (lf 120410416455883) (lf 140204511576254) (lf 1622086)) (node (lf 1946378253) (lf 12618104422856315822150) (lf 3539291) (lf 1946378253)) (node (lf 11611185293) (lf 14967038159) (lf 927833887450095656) (lf 11611185293)) (node (lf 16845856923) (lf 16577896691) (lf 7822230227550390878248) (lf 16845856923))) (node (node (lf 7379454317793767399556) (lf 114912858300615) (lf 3211535) (lf 137449289236506)) (node (lf 95119098552453) (lf 16711885015) (lf 3244397) (lf 95119098552453)) (node (lf 16174686383) (lf 1876163) (lf 927837185984978990) (lf 16174686383)) (node (lf 17114325179) (lf 2023543) (lf 137448081276936) (lf 17114325179))) (node (node (lf 9961593105863934074890) (lf 14027448465) (lf 3326247) (lf 134153707094086)) (node (lf 1035927981531660455) (lf 138003542139083) (lf 3195259) (lf 1035927981531660455)) (node (lf 134702591025317) (lf 66528037642281) (lf 1144016568389754938) (lf 134702591025317)) (node (lf 680003) (lf 136905775554745) (lf 135249326424076) (lf 680003))) (node (node (lf 5704491033) (lf 8929206032956583854226) (lf 3457353) (lf 5704491033)) (node (lf 128104447402121) (lf 14832853197) (lf 810733699330375708) (lf 128104447402121)) (node (lf 12416639157) (lf 8389238829) (lf 1117010363385823299) (lf 12416639157)) (node (lf 8486466154191170060422) (lf 1144052860663513306) (lf 108861181181966) (lf 8486466154191170060422)))) (node (node (node (lf 11208302727) (lf 119860593516738) (lf 3195139) (lf 1998964)) (node (lf 120958896808090) (lf 122609976631495) (lf 3473761) (lf 120958896808090)) (node (lf 3154436111) (lf 14966972575) (lf 1116985074618228776) (lf 3154436111)) (node (lf 12685107373) (lf 16577880275) (lf 76974940848136) (lf 12685107373))) (node (node (lf 1812062219) (lf 122609439694991) (lf 3277077) (lf 111061680865316)) (node (lf 125906229502117) (lf 14564368537) (lf 3285391) (lf 125906229502117)) (node (lf 16174686377) (lf 16443580645) (lf 1135002771931029550) (lf 16174686377)) (node (lf 12819226783) (lf 1684412239320891446) (lf 7453124193896525578252) (lf 12819226783))) (node (node (lf 927828394321764486) (lf 16174948553) (lf 3277107) (lf 127556905664586)) (node (lf 1384489) (lf 138003676356811) (lf 3416479) (lf 1384489)) (node (lf 134152768102564) (lf 1621361843598065704) (lf 1135017065582231619) (lf 134152768102564)) (node (lf 1630279) (lf 1121531562716496056) (lf 9076842996352382992396) (lf 1630279))) (node (node (lf 32437673631771) (lf 12544308438262711230546) (lf 3195219) (lf 32437673631771)) (node (lf 8560081976655523119240) (lf 16980353237) (lf 1144000075715338268) (lf 8560081976655523119240)) (node (lf 12416622761) (lf 8523751503) (lf 1135026961187029059) (lf 12416622761)) (node (lf 12101532535098593321030) (lf 2072701) (lf 134149948997646) (lf 12101532535098593321030))))) (node (node (node (node (lf 17314627594) (lf 119310502125705) (lf 139104999932092) (lf 9076842997451894620174)) (node (lf 120409073901723) (lf 134155184283858) (lf 3391829) (lf 120409073901723)) (node (lf 1425580) (lf 6376054863) (lf 954849988058832926) (lf 1425580)) (node (lf 1531963) (lf 201218144714798) (lf 1144050653250650179) (lf 1531963))) (node (node (lf 1122313) (lf 114362968260748) (lf 3293443) (lf 91269800181786)) (node (lf 999903581552459918) (lf 1108007568621101266) (lf 3260771) (lf 999903581552459918)) (node (lf 12819226767) (lf 1810649) (lf 927836086473351212) (lf 12819226767)) (node (lf 12684992669) (lf 1675407238955171892) (lf 91268592222216) (lf 12684992669))) (node (node (lf 112711552966797) (lf 7583965263) (lf 3260709) (lf 127554489745446)) (node (lf 1026919682631049348) (lf 67626072694859) (lf 3277173) (lf 1026919682631049348)) (node (lf 20535787572) (lf 15638257863) (lf 1116992771199623222) (lf 20535787572)) (node (lf 1548473) (lf 9150697582724241866934) (lf 7748326142271943819276) (lf 1548473))) (node (node (lf 79724190736521) (lf 1522266157712302146) (lf 3506491) (lf 134154512400466)) (node (lf 97318121824421) (lf 9224371956933029675162) (lf 927820693310562320) (lf 97318121824421)) (node (lf 11437512784544570728486) (lf 8855486620552901755048) (lf 963883575726948419) (lf 11437512784544570728486)) (node (lf 118211393167559) (lf 68727731871803) (lf 135249460641806) (lf 118211393167559)))) (node (node (node (lf 1204359) (lf 1663051) (lf 8523833439) (lf 1343524)) (node (lf 981886983952629915) (lf 65426781003847) (lf 3424599) (lf 981886983952629915)) (node (lf 3020201997) (lf 14967070927) (lf 1144001175226966046) (lf 3020201997)) (node (lf 16845873339) (lf 16175136976) (lf 8043591149838238384156) (lf 16845873339))) (node (node (lf 7379454313395251101828) (lf 5302214727) (lf 3547567) (lf 127553684439066)) (node (lf 160532187643941) (lf 5973385289) (lf 3211625) (lf 160532187643941)) (node (lf 11879702701) (lf 2900034) (lf 1144008871808360492) (lf 11879702701)) (node (lf 12819325111) (lf 9298276040563618513076) (lf 127552476479496) (lf 12819325111))) (node (node (lf 1171471) (lf 14027448525) (lf 3211559) (lf 111063962566726)) (node (lf 161631833538599) (lf 104576584825608357357895706) (lf 3252619) (lf 161631833538599)) (node (lf 7852171301) (lf 15503777959) (lf 1080966172667043898) (lf 7852171301)) (node (lf 1597507) (lf 66528440393833) (lf 115458116829196) (lf 1597507))) (node (node (lf 936845489248239752) (lf 8929206034056162730178) (lf 3342663) (lf 137454523727976)) (node (lf 128104984289447) (lf 6241820749) (lf 1143993478645571600) (lf 128104984289447)) (node (lf 135252279746726) (lf 8389533773) (lf 1144027563506122819) (lf 135252279746726)) (node (lf 8486466157489772093634) (lf 139105067229371) (lf 9224065669270903930894) (lf 8486466157489772093634)))) (node (node (node (lf 11074084997) (lf 981897982156300482) (lf 140204243140798) (lf 1654858)) (node (lf 10478164998020038606860) (lf 119311441748167) (lf 3318163) (lf 10478164998020038606860)) (node (lf 97318390243469) (lf 17114587351) (lf 954855485616971816) (lf 97318390243469)) (node (lf 1126004373065261210) (lf 16846332147) (lf 8043618184630142189620) (lf 1126004373065261210))) (node (node (lf 1006739467) (lf 114912858300559) (lf 3293455) (lf 9076843004048964386842)) (node (lf 125905692598437) (lf 14564384921) (lf 3162479) (lf 125905692598437)) (node (lf 11879686313) (lf 1990887) (lf 963865983540813870) (lf 11879686313)) (node (lf 12819292335) (lf 69827109511255) (lf 5682236762817187397644) (lf 12819292335))) (node (node (lf 9961593105864873598986) (lf 14027432137) (lf 3162419) (lf 135253218738246)) (node (lf 1035923583082487942) (lf 121510733373595) (lf 3219847) (lf 1035923583082487942)) (node (lf 134702859460773) (lf 62129453998121) (lf 927851479636181059) (lf 134702859460773)) (node (lf 1630403) (lf 136905641238745) (lf 137448349712396) (lf 1630403))) (node (node (lf 151738242203676) (lf 8929206034056095482002) (lf 3539273) (lf 151738242203676)) (node (lf 97318121808009) (lf 16980353243) (lf 981870486714081308) (lf 97318121808009)) (node (lf 12416639145) (lf 200119438671948) (lf 1135024762163740739) (lf 12416639145)) (node (lf 8486466157489704943750) (lf 1144052860663316666) (lf 111060204470286) (lf 8486466157489704943750)))) (node (node (node (lf 13355786375) (lf 1679437) (lf 3219847) (lf 2015350)) (node (lf 990895282651873420) (lf 135804653068499) (lf 3514795) (lf 990895282651873420)) (node (lf 11879702695) (lf 1585318752055656528) (lf 1134999473396146216) (lf 11879702695)) (node (lf 12685107357) (lf 16846315731) (lf 7453115184498247565320) (lf 12685107357))) (node (node (lf 5033287691) (lf 999913480378728590) (lf 3244315) (lf 115459727441956)) (node (lf 810742502202318980) (lf 16711885001) (lf 3309935) (lf 810742502202318980)) (node (lf 16174686353) (lf 15638241445) (lf 1144009971319988270) (lf 16174686353)) (node (lf 17114325167) (lf 136905775308983) (lf 7748272099076415275020) (lf 17114325167))) (node (node (lf 927837190414786694) (lf 14027399313) (lf 3309875) (lf 134153975529546)) (node (lf 22542605918217) (lf 122610245001371) (lf 3383707) (lf 22542605918217)) (node (lf 134153036538020) (lf 128108608430249) (lf 1144024264971190339) (lf 134153036538020)) (node (lf 47834058006599) (lf 1121530463204868280) (lf 9224416948942327840780) (lf 47834058006599))) (node (node (lf 50029859676187) (lf 134704738771155) (lf 3227987) (lf 50029859676187)) (node (lf 8560118005452542083208) (lf 16980353229) (lf 756691603313459230) (lf 8560118005452542083208)) (node (lf 12416622745) (lf 8523751471) (lf 1144034160575987779) (lf 12416622745)) (node (lf 12101460473106039095304) (lf 8389615733) (lf 135249460641806) (lf 12101460473106039095304))))) (node (node (node (node (lf 1106053) (lf 128106595147913) (lf 139104597278908) (lf 91269800181786)) (node (lf 120409073868947) (lf 134155184308437) (lf 3473749) (lf 120409073868947)) (node (lf 1523884) (lf 8523604055) (lf 963857187447791646) (lf 1523884)) (node (lf 8254873627) (lf 201219084238894) (lf 1144052852273938499) (lf 8254873627))) (node (node (lf 40134926016521) (lf 120960038027404) (lf 3318163) (lf 108861986488346)) (node (lf 122058542669966) (lf 1777753) (lf 3309923) (lf 122058542669966)) (node (lf 105015105872015) (lf 1810641) (lf 981879282807103532) (lf 105015105872015)) (node (lf 16980091053) (lf 139104664576213) (lf 108860778528776) (lf 16980091053))) (node (node (lf 774704907479523460) (lf 5436448785) (lf 3309861) (lf 134151559610406)) (node (lf 1368103) (lf 50033349713947) (lf 3309941) (lf 1368103)) (node (lf 20535787574) (lf 15638257831) (lf 1144014369366499382) (lf 20535787574)) (node (lf 1548465) (lf 9372063017957162926262) (lf 91268860657676) (lf 1548465))) (node (node (lf 936828446616682632) (lf 1522266157846519874) (lf 3350935) (lf 135254024044626)) (node (lf 101716168335525) (lf 9224362949183415074970) (lf 981863889644314640) (lf 101716168335525)) (node (lf 135802102669479) (lf 9150634525732254580904) (lf 981897974504865859) (lf 135802102669479)) (node (lf 127007486189767) (lf 69827243499579) (lf 84671925010446) (lf 127007486189767)))) (node (node (node (lf 1597587) (lf 12175256454401242972170) (lf 140204511772894) (lf 1359910)) (node (lf 981886983818403986) (lf 103367511432038939215151174) (lf 3391835) (lf 981886983818403986)) (node (lf 11879686309) (lf 17114587355) (lf 783718698635870248) (lf 11879686309)) (node (lf 12819325083) (lf 16174940336) (lf 6862999530218191224862) (lf 12819325083))) (node (node (lf 7379454317793297612932) (lf 5302214671) (lf 3178765) (lf 134150754304026)) (node (lf 160532187676709) (lf 14564384981) (lf 3228009) (lf 160532187676709)) (node (lf 11879702697) (lf 1892581) (lf 819750794189783086) (lf 11879702697)) (node (lf 12819325103) (lf 9150688575524852891828) (lf 134149546344456) (lf 12819325103))) (node (node (lf 25840603766799) (lf 14027448521) (lf 3227943) (lf 115462009143366)) (node (lf 96218610196615) (lf 121510733439179) (lf 3449251) (lf 96218610196615)) (node (lf 958517) (lf 1908841) (lf 1116994970222878778) (lf 958517)) (node (lf 581699) (lf 136905775554793) (lf 127552744914956) (lf 581699))) (node (node (lf 14161240211) (lf 8043744303020015894674) (lf 3375433) (lf 135256305746036)) (node (lf 101716168335497) (lf 6241820701) (lf 1143997876692082712) (lf 101716168335497)) (node (lf 135252682399910) (lf 8389533741) (lf 1144030862041055299) (lf 135252682399910)) (node (lf 7896134315035445444742) (lf 139105067032763) (lf 90169483231246) (lf 7896134315035445444742)))) (node (node (node (lf 11074117765) (lf 113263389532354) (lf 3162371) (lf 1720402)) (node (lf 103914386186381) (lf 135804250415315) (lf 3375457) (lf 103914386186381)) (node (lf 103915460010125) (lf 14967038111) (lf 963862685005930536) (lf 103915460010125)) (node (lf 8389107741) (lf 16443662547) (lf 8855355988668131672116) (lf 8389107741))) (node (node (lf 1812045835) (lf 122609439695047) (lf 3522833) (lf 9224416956638909235226)) (node (lf 125906229469349) (lf 14564368585) (lf 3211631) (lf 125906229469349)) (node (lf 11879686289) (lf 1892547) (lf 1080959575597277230) (lf 11879686289)) (node (lf 12819292319) (lf 66528440148023) (lf 78074720927756) (lf 12819292319))) (node (node (lf 113811198828687) (lf 16174948557) (lf 3195187) (lf 137452242026566)) (node (lf 1035927981128999046) (lf 122610245066955) (lf 3244411) (lf 1035927981128999046)) (node (lf 103366442524836) (lf 66527500509225) (lf 1080973869248479299) (lf 103366442524836)) (node (lf 1663171) (lf 1121531563521933528) (lf 7453376395475658784780) (lf 1663171))) (node (node (lf 14497022105) (lf 1744981) (lf 3244363) (lf 14497022105)) (node (lf 101716168319113) (lf 14832853149) (lf 1080949679992627228) (lf 101716168319113)) (node (lf 12416639129) (lf 200118633070636) (lf 1144031961552699459) (lf 12416639129)) (node (lf 1646665) (lf 1135045111048782010) (lf 115458251046926) (lf 1646665)))) (node (node (node (lf 11208351879) (lf 5167996941) (lf 3227907) (lf 2048122)) (node (lf 120958896808076) (lf 135804116164807) (lf 3162467) (lf 120958896808076)) (node (lf 11879702671) (lf 1827037) (lf 1144006672785104936) (lf 11879702671)) (node (lf 16980091067) (lf 2007157) (lf 1114120) (lf 16980091067))) (node (node (lf 5033385995) (lf 999913480378695822) (lf 3375389) (lf 127554355527716)) (node (lf 1026919682631073957) (lf 16711884953) (lf 3342703) (lf 1026919682631073957)) (node (lf 3959873589) (lf 16443547813) (lf 819754092724666420) (lf 3959873589)) (node (lf 1564861) (lf 140204310323415) (lf 8559928838321111941132) (lf 1564861))) (node (node (lf 927837191354310790) (lf 16174948497) (lf 3326259) (lf 135253487173706)) (node (lf 57727112241189) (lf 138003407855819) (lf 711647910458277904) (lf 57727112241189)) (node (lf 1499191) (lf 128108474212521) (lf 1080976068271767619) (lf 1499191)) (node (lf 1468216364308684866) (lf 2056315) (lf 84671925010446) (lf 1468216364308684866))) (node (node (lf 50031738724379) (lf 134705007206611) (lf 3277139) (lf 50031738724379)) (node (lf 8560118009301034123400) (lf 14832738461) (lf 783713201077731358) (lf 8560118009301034123400)) (node (lf 16711622837) (lf 7583948847) (lf 1117024657037197379) (lf 16711622837)) (node (lf 12101532530700077023240) (lf 8389615709) (lf 137448483930126) (lf 12101532530700077023240))))) (node (node (node (node (lf 1204357) (lf 1044953874766045382) (lf 2089087) (lf 1261594)) (node (lf 837756402579759250) (lf 1761367) (lf 3359063) (lf 837756402579759250)) (node (lf 1523886) (lf 6376054815) (lf 1080950779504255006) (lf 1523886)) (node (lf 11585104751533025091610) (lf 925801) (lf 6641539521041959993372) (lf 11585104751533025091610))) (node (node (lf 6198790635083801870468) (lf 120960239378572) (lf 3326211) (lf 111061009776666)) (node (lf 1351717) (lf 5973401673) (lf 3342691) (lf 1351717)) (node (lf 855780697969049742) (lf 1777873) (lf 1080958476085649452) (lf 855780697969049742)) (node (lf 1564735) (lf 139104664461525) (lf 111059801817096) (lf 1564735))) (node (node (lf 918828891648401540) (lf 7583965257) (lf 3326245) (lf 135251071254566)) (node (lf 161631296618535) (lf 67626072694811) (lf 3342709) (lf 161631296618535)) (node (lf 1482805) (lf 16577781959) (lf 927843783054745658) (lf 1482805)) (node (lf 1515697) (lf 9372058511608756486326) (lf 108861046964236) (lf 1515697))) (node (node (lf 936845489248256140) (lf 120410953392339) (lf 3211591) (lf 137453047332946)) (node (lf 92919941079177) (lf 9224371956382669815962) (lf 1080943082922860560) (lf 92919941079177)) (node (lf 135802505322663) (lf 9150666052579047833768) (lf 1080977167783411779) (lf 135802505322663)) (node (lf 113812943986823) (lf 1702428837122097210) (lf 7748326143371455447054) (lf 113812943986823)))) (node (node (node (lf 106662426886276) (lf 12175256455500754599946) (lf 140204511772862) (lf 115459861659686)) (node (lf 981886983952621714) (lf 12617996333166656897094) (lf 3490139) (lf 981886983952621714)) (node (lf 12684992677) (lf 14967070879) (lf 900812289283219496) (lf 12684992677)) (node (lf 16845889723) (lf 132506722107568) (lf 8043591150937750011934) (lf 16845889723))) (node (node (lf 7379454317793767399558) (lf 5302181903) (lf 3244301) (lf 135250265948186)) (node (lf 99517413531813) (lf 14564384969) (lf 3178861) (lf 99517413531813)) (node (lf 11879702673) (lf 1990885) (lf 900815587818102830) (lf 11879702673)) (node (lf 12819325087) (lf 9298262528114529304756) (lf 135249057988616) (lf 12819325087))) (node (node (lf 43432789811215) (lf 16174948559) (lf 3309863) (lf 127556637229126)) (node (lf 819750800968704134) (lf 138003542139091) (lf 3187075) (lf 819750800968704134)) (node (lf 7852171301) (lf 66528037642313) (lf 1135009369000796218) (lf 7852171301)) (node (lf 614467) (lf 136905775554777) (lf 134149814779916) (lf 614467))) (node (node (lf 14094123155) (lf 8929188018558074372242) (lf 3408201) (lf 137455463252086)) (node (lf 128105521160359) (lf 14832853205) (lf 756690503801831452) (lf 128105521160359)) (node (lf 8120639543) (lf 7583932461) (lf 1080981565829988419) (lf 8120639543)) (node (lf 8486430125394151096454) (lf 140204578660539) (lf 91268994875406) (lf 8486430125394151096454)))) (node (node (node (lf 9597689991) (lf 119860459299010) (lf 3187075) (lf 1900648)) (node (lf 103364630364300) (lf 135804250415303) (lf 3440993) (lf 103364630364300)) (node (lf 1433647) (lf 17114587343) (lf 1080956277062393896) (lf 1433647)) (node (lf 12685107381) (lf 16846348531) (lf 5239505895649074839560) (lf 12685107381))) (node (node (lf 5033271307) (lf 113813078204559) (lf 3227925) (lf 91270471270436)) (node (lf 125905424130181) (lf 16711885013) (lf 3244399) (lf 125905424130181)) (node (lf 16174686381) (lf 133056343867586) (lf 1116988373153112110) (lf 16174686381)) (node (lf 17114325175) (lf 69826975031351) (lf 7305550241306580729868) (lf 17114325175))) (node (node (lf 783713206245908614) (lf 14027432081) (lf 3227955) (lf 115462277578826)) (node (lf 1035927981531652230) (lf 138003676356819) (lf 3277179) (lf 1035927981531652230)) (node (lf 134153036562613) (lf 1621357445551554600) (lf 1117002666804314179) (lf 134153036562613)) (node (lf 1728707) (lf 1121531563521802424) (lf 8560199054298754662412) (lf 1728707))) (node (node (lf 1269787) (lf 7852433491) (lf 3162451) (lf 1269787)) (node (lf 128104447385737) (lf 14832804045) (lf 1134992876326379548) (lf 128104447385737)) (node (lf 16711622839) (lf 200119438377004) (lf 1080983764853276739) (lf 16711622839)) (node (lf 57729259986953) (lf 1144052310303523002) (lf 127552879132686) (lf 57729259986953)))) (node (node (node (lf 13355835527) (lf 114912724082829) (lf 3252619) (lf 135254024044626)) (node (lf 1288081174635470862) (lf 135804653068487) (lf 3195235) (lf 1288081174635470862)) (node (lf 12819226791) (lf 1827033) (lf 783720897659125804) (lf 12819226791)) (node (lf 12685058221) (lf 68727597867093) (lf 84671522357256) (lf 12685058221))) (node (node (lf 9887797121271134789642) (lf 1712209) (lf 3359007) (lf 111061815083046)) (node (lf 1026915284316102788) (lf 1794139) (lf 3482023) (lf 1026915284316102788)) (node (lf 168229171806260) (lf 134155989721252) (lf 1080962874132160564) (lf 168229171806260)) (node (lf 1564857) (lf 9372063017957968363734) (lf 1146892) (lf 1564857))) (node (node (lf 9346855575561) (lf 1728595) (lf 3522871) (lf 137452510462026)) (node (lf 57727112241161) (lf 120410684874907) (lf 756683906732064784) (lf 57727112241161)) (node (lf 4228309031) (lf 9150666052579048063176) (lf 1135019264605519939) (lf 4228309031)) (node (lf 1468220762355195970) (lf 69827377979483) (lf 91268994875406) (lf 1468220762355195970))) (node (node (lf 50031738740763) (lf 120960776315090) (lf 3293523) (lf 50031738740763)) (node (lf 12550791341) (lf 6376087639) (lf 918821190502998046) (lf 12550791341)) (node (lf 12416524441) (lf 8523472943) (lf 1135039055815114819) (lf 12416524441)) (node (lf 128107132035271) (lf 139105000128732) (lf 7748524301755060109326) (lf 128107132035271))))))
set_option maxRecDepth 524288 in
private def p12900 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3de1a18013003603da3a6c197025a07223a5c2fd01391d260618179017d1d1e00980f5017d131613184c50d091d1608880150dfa05e4061471f80421c7a3a1c01301ce02fc0cf80c08e8303a41a280bf0e7f001406a473d804207ca39dc19d02091ce60cb8104844b0cb406a4223844a0c9411147378336011218bc31708251b9e1a586e6841f0b0c107473585ba1b32399c1070332040a398c31708211cbe0c480870e5b068c082472b81e21bb223ac2af0d5d083e107847504c905ce1a580210e5504ce08181ab02e604ca395c0d302e6041c0d58729820e040c099c13303320722393c0e9068a0d92392c0cf0e4706ac0834721821a040a38fc34b03dd1c7612c838a8e370ab438cc3110651020e0d7830f010602821ddc12f020505b61dd816c8e2f0ac41ec435d834a100a15ec2bd00e90d6e1ae835a8e2b0cec05e471385ba085a388c103035a04120adc2f105ee09c20acc15b03860562387c183020d1c360198422898b11fc26244a5893e12941ab470b80c600a2360c191020913260c18142886300dc1dcc1cf08490d6625284c906b21b041dc40518862014225bc4b707091c2601080d48e0f1a1c382c45902811a3e0e8868e8d17045c081444b88961a2a219c1cd0849014e21980528e070064007470185be085a37fc02103e11bf60888015017d1bee00c801301ce00b237cc0130df11b3e1cd833686ef1b3c1bb40c781ba031a37cc0e7017d1b2e06c86ca8def006c35346c38d8613520eec45103b91bd60b480d48de704640634085810a003a378c2c304c91bbe07386ed8032034a375c107042a015405146e982620e32373c02101ad028e0dc80a28dcb0ad415681ea8dc70e1c367837488cb04bc035440584120c84151413782ba035207bc33b01ee081420280bf03de04dc363446388ca118a370c1c5038e055a36fc0a100b91b760cf812b03911b6e0b081408db304dc1c646cb828e0302064c1610192036436580c08dab0d1436a46d7849e07ba36ac0e901a512760a8849c8da7095c12e4405867603dc102836287af0d0c0f742d787ee0fc40ce840482db05dc1eb416b82da06fc0b542cf859e0b5c19446d187ea10140de84128d9f11e41b446cd873609ca365c14702811b2612a838c8d8f093c1c64357870e0d5a130c27704c11b161c98339066d1b0e15f826483bf07dc0ef46c182ba036406a468587960e82247c48f065513660b9816889a70544072849c899f05340a044cd84ae01a2265c1470175130e0a38142898307d411481ee8973052c0a08685015912c606c811701a5126e1e582770741123e23f826083bf07340ef420f839e083a232c49b091d000e232800288bb119422e448b899a122a246c4d9091912ae25c84c2887312e421c44a9899612c2217c4cb085d129626984aa8933133c2604497899e12a2195c4a506550c6e24c831a884f125c18d4003884e000a130c1d104c109960e8826483c307340f046bf862a029210ac1d5042909be0eb826e84db075c136426b83ae09aa0f8c1d303e107b60e981ec83df074c0f7427183ae09c2139c1d704e5084e0ea8212842f075410b409b8346026a35ec3f907e919ce00f81f2896f0cac33984b68d77060c08481048d73048400e805c88cf08bc23346b78242007406b46b583aa0cda249c191020d10ce249843284330b7c10c469b8222089a26bc4b909ad07760e681dc888302b4195869b088112861fd832b07ce12bc25046b3899612da346c1cd0d191ac608b841a8d1b1a3413244b5889603221c2c4090709129e26984b4874f129c19540318026003a017c031000a00ba1d2c3a5074e0cda12ec13500cd04ee12e813b00d11abe12982f106511ab612d80668d570e5c351445f849a0ca221fc1c7037e117a04fc31b087e027a354c121020d1a9e008800e8d4b0e4419c86a386820cda1adc35b066d136e1c8833688bf0d2c093442b83a608dc10c416382c610ac22f4495803a003a21fc49509b610fa264c4d3099112fe19e83aa893b0cf40604435885610d21b4c49d06550d9e1b4832d06cd11c625f84708d430054007469f802619e234ec395066d1a6e267849c83e7074c0f9469987260cda34bc259071d0f161c3838287830f0419983c481370bf4021809a89071364241443b899610ea34ac32304111a4e1cb83368d230ad4129820888f70bec202447588ea11ea26ac1d50431118626d846083d7074c0f544af89961352243c4db090d11e626784ae882f105c257837288d3112c0634451892611a2224c683089110a621484508863134c218441b8836032a210c4210005119e0e8828b03c2099423384d308f111d62658474882b105400144478852111a131c1d104c500fe01a803e8cf7000c33d80ac810300d404880808947128c0e8832a88ff124c23f468d8d1a0caa347c32b04c61a36251847d897211f224fc49f0655112e195844b09a6127a345c119019519f60b08455865619f40a2441b8896106c22a81448d130244039468789460caa342c4530d07133c220442d899e10b2340c1cf041919fe0a6832b028619f625184598972116233bc677041d107e00f800e841b083423a841f083b107400146778cee11d2212c32b094a108e2128423000519ee22084cf082900fe048803e8cf3005c00744198832000a33bc41f0ceb1284195467389961282338c4d30895) (ReplayFast.packedGroup 6 0x2a606e80a887ef1d4c17083f68b7300d42dc40ed823e03b216cc32d00161cda168c77705b20b442c9405380a60f12098c13105051ac608181830d611dde26a84cd042d1dc614b820303e11cde11b87508e63135435e82148e5b0f0c0dbc1b70e611af6108871f08ea1bfa1f7c697046e1c7c3bb86fe8117010c045426384ee098a1edc17707b502661c3809880c70fbc310860700c607343cd86128cdf0b1434743ef8e5a0fbc0e6832f065a0cac343847f095606a413b814d0b161af43c0848f07421c1c161878d0cdd1af60a68277065e1a1c2c586bd0cfd1cb603186128deb09dc247462180da1852242c4710909170e39b80448993132437d406388661e1403180350b7d018e031806d0c0d131e19e8620828b10a422e8144894305340a14047808e016a031c0630c29124601c85c28903198c19e863a889f0c6405041a98c160cf430c4097812e066c396416f867a0cbc17086c10322085c087805882c70b1c25040638ee2058c19e8063039a0cbc196861904ee05341b4848f0f521264143828b02ba0e843c5861a80c70cf430686190dda018c2f041638f0a16fa0a0c44f08b60512031c14d04ee082c0e6803300c6000c21086f50902131c22c828b0512098c1d183a102860504165816f0352058c24847af8072018a3d6c03508451eae16e84d482db05b431b47a9839a109e21383a68f4f0b8426a40ab829202aa3cec27b04d51e661fa83c30cdd1af62558183057e1af41d147858ee20cf40e686fb030619fc30c4771839a05b430540a981521e6406344cb88ba036426581428e7300e421246f5839a1bd2385c16501ad1bd6001846b88d612040f046ed865a04ce09086b701f604cc35440ad888e117405646d7839a0caa23dc12102050fbe0e6816c82ff111c3ce413f820a04fc06a416d86d21a1c34184590d75018e00187710902098a015c0630016001c385817f005502661c183ef018d016623d83f4808f01640dc80a0808b011402382fd013104c601082eb01e21bb406a816d0261164e03f8329046208522c7c4d5042a0c2417882e2899b08d403f4049808a1334024458d89560e8a2c4c49906d1161e192823c833f067c39c43f387f60f9a075c1c1038e03ac37a41ab8356072203fc21f0f0901f6197832d0dad01ee03d807f0b0e01f42c7407f80fe0fca03dc5890b2601ec2c647a58336026208ac325022a1daa200c3ed08011b5e14986d704dd10060ce84008f47135435f871881db07240b280ec850b0c7418f828481db03b406a47a183720292098c1e30262078c36383668f3f0a4c10082bc8e0b02ac3828442882306ec208413182620d9a09bc0ab01b204dc0a0447788ee1204341879d88ba1aea3cdc03d084912860c284a08d870bbc17b821683c3078411486c28f33042434546cd85ba1c4c36684d48f2f0bbc1944283803608140f8428185060c8c14043f783220fda224c449015504fe0c1815d027d1e56161868e884f10a422a80cb884e032a3c9c68308b202b23c8c4c902091e3e1d0878d850e05743c5c3c907851e1611083288eef11d426a472585ba1c4c11082d6891f0744247427f85ee09fa0bac0e702e91b9e08f872482e705cc373472182361c82385c0110e151d061a0878481f700743bb40f981f6071c07c473d86761d02393c33b0e4d0c360d8830c8087068c02146ff86961cf2175c34305d50af61a586fe82db0ac40b6418183020af21aec2fb06b91d7e06a80d701ca038c3af417f82fe01d213fc27f064e089a3c4c1a505f2100a3c3c1d306960cda173c33d02a602f2172c2e7063a0b922c5c2770d1d0fbe359844c87d706741f58400861b0fbc186841087e701e42c5435987960d621cbc349066d0c5e1fa83f3072e0c5a230c399053a09ca165c2e907c60b2a21ec18708c210f23c2c339079a0d7a3c1c40907f616123c0c28b04c11dfe00582dd0e2609ac17b877d8dae0ca23bdc1d10b511de60e886608ecf09343b347778242034a021c0430e9504d609a806a8eeb00e400147738462135233bc03b0ced09360f8824d03e50ae615c826a8d7f085c12584d485671afc15981bf00e91dc6210843908b201cc03e81428cef073c11686768433075410c471b824604740e446bb829202b605686bb02851b36125839b02b60e6c366871b04e11dbe33a876d8d660f120a2c0cb028a109e08b870e86ef0fec1bb417982f205c406a42f5810e0bd404e42eb840a006c0f74245848a0bac21346d7856a0ab40f84115863a0c9411d4113822604540e44697846e08521c7c6970dae0e3a3b5c34b00421c7c0f982af04111da61a486928d5b0ac41ea425b84b601a225dc30b0479089612a86e882f703540d981710db9014e02984ba82eb006400986ad02f605d411280c08df7044408246ad804e1ab437d4767841207c23b2c2f308051a561298695044d1d8e20183ae8ebb04343ae4761820a041c087810d0ebf047c0e4473f868a03a419d817d02ee1cfc060475d821e0d14074833b01fe1b540688005035603040b881c88e230444388475b849e0e2a3acc33b0d551d363aa841089b70cf426d471182060414388874c8e770bec39d4757863a089a3aac1bb0362041a391c1b30e451d4e0dd83168e770d7439d84028ea3085426a81ef03e611d61848474862b0c54051474d802a044437e87450e9a030a3a7c3fb0745)) (q (ReplayFast.packedGroup 6 0xe1c33f8183020e1bec082811d044616fc05c838f043a1652056c6170676182c30b83390c32053c05681a2862b111c3db42d98fde0cbc1968687095606a413b827d029a114c247815d0742186c143878a8347068c3f64269867a196a0d1c2d90c25046e0e8832d00160da42478497050e07c40f981f5045212c41ab40ef807a0ee203dc32d00f61fbc08d862080f7185c19d860b00f60574077411b83a2118c1d340ef8c2e0ce4196800b0fda04c430c84b90e0a0364069810900ee001c08585bf0f36046c08280490b8601a63d2832500d101ee03b861706720cec197832d001a002c06a83af01ae03641ad80ef0fde02ac0a487ed02b2110c15e84590c3212840c1879b023e01bc0828315039209a40d1807a8fdf185c19d860a815b02b43db45c3800e170a3f6c0630c211fae196800b03de0cb400581f309aa11d410a47e98cb6052419e86388fcf135435c80830d511bce06f86f28fcb1efc08247cd859a0ca20edc1db054e07ea384c0e90e11103e15d840e88a709dc229434186720d023e0c1cd0d0d096e1cd825a889f004c22740f3802603ca1afc33906bd06760ce87cc83570e640d544ad80da1f02200c2b509590bce17984008e570d14395473780361cda3f1c01b00261c2a106c1d1043a00dc106448d852e0ca2244c48d09111f86245828e8c3f058430f47df8c0a058430447b186261ec204fc303013d1f7617883090651168e2d085ab01ba168a3edc347053a07aa20fc011083d1e161a381d507320a7419b877f0e5a1d2c16687848e970a7411a8231068e0ca412e82b703e2002c3a547d984aa1b623ebc1cf043a1b8a20bc369070e105a3eac39904e51f4e30c82770c291f4615e816a8b43168431e80df0c6d1f3e37080bc8f9b0fb43b242a186420c9c15047cb83a20da2342c1190edd12c6258876e80fb0cbc03e45898b121a12040c03501010eb61968333075904a61a38128854707c415181ee86330c6402a87a08f930afc2c547c785ee0ca2092c01d02491df61a480e502ca0342177c22d0edd06ae0038005068e0a74139826f03e6093418582ef0ef9065e0cb81aa86cb121c14741ff86860d940ff83608593074c1644453829a114c36d474b873209c413782cd052a0ca2044c08f0112066c3a547c586961c223a4c331020a040c0618749025a12a2340c0890d0202323dac105020606340c487c4845708ac0ee87b48f830cbc16f87c104e51f1608d81c88f8716241d0407d80fa09ca3e0c32f05be0ab4138425b85ba09c2097c12f04b503b600c80ec881f0c9c15882bd047906ee08c84090a5a15140dd840e8f7f064c0d68102833306643cbc18f03911a060d780a4895b0bdc129832880c3092403044a9832e06b40e4445f85861a021bac38706ae0dd425484ac87771c840e4818d0ec1097615d845e82530a7c0f940618252018203ec32d03e60c2c126826f00fa1e5a033c06704ba0eea3dec39b04d51ad614e86fe841b0b0c106443b86861ad220ec41305ad0206040843b08391c5e0b084ce8e0b052438246ef8696074c34c467983aa19e2151c311054510de1ec8717056e09ba1d7c0d5025a035a057c0af01660eba080c111020103ce08680f3017d10be2178436889f0d2c37741ab82e206aa164c343066d0b1622782c9058a0b1c32f42c98cce0b2432b444f8c6218a4161862685cb1df411e42ad8d860ab2127c24f0dd1016e17282e305e2085202bc057089e016a067c01d019d1eee1ca827087ab0aec1ea47a38666085c138827305ee0ab615687a287ef0fdc3d347b98d7e1d0617e822686830d043a040ed869203b20cfc39b033d058e0e881628d6f006435b4167802a059a3dbc1cf074d1ed60e7832a8eff1dfc39a4771839a108a075c34501d51b3e0ea86ce8e4b075434946ef80321bba1afc34306bd18863108606898f131c31641c787361c920bac1c702e904961a48124879b0ce41e6474383ae1b3a39bc3470ee10a0e1a18282837306e4093472984021aba385c1d5001d1be600e800f066b0cd4099441f83a6107a07dc349003a048438580fa84b3096436c46738ce60ce4098417b867605ea098c345026119ce1a282eb05060814078831106ca0ac415140fb81f60484092872888d708dc3394429803e1cda064c429019105161458161028a11aa35bc74301ce1be4086867082cf030406180e5022504960b3812501ad1ac618984108ce31b9c0e4438d82720e3226bc3910d6905ee1a2817a879b0e441e683a887cf116426b81430d620f9a1cbc391072d136635b80fb0e4613621fbc3f7092502a633886830151032e0b0867d01960e9a231c1490f6506de1a381b687a70d1c0068692830f118c0c3435f84020f4c1af47b388ba111c00581368e5b1cb41df4741879a1d041b281390d8d1e2608880c2819710a406543ab875a1e241d541ff83fe0e323a7c18d02011bbe3a186ef01ce1be406a80c1025606cc0bc81c88dab05343a743c384a61daa0bdc6d501d203040bd80be836f0f0c1df81b703e51ec60d884128f530bec113479b824205ca0a0c16102811e361d783a902fa1c5a3c2c6c304d51db608486f88d630fe40a383ae88a7114c24c8684889b044435886fa859f1db4226427d829a1c1a0cfc329059e09f41354155833e05e40aa477f80160cb40f9824d065e08d43bf478185c2085a076c11b01d9) (q (ReplayFast.packedGroup 6 0xdec1f2853901fe153a070c29d0c350246017809108120e12048c07f00e20c940e880910cca0a7c070858e81230a4c0aa407f82a60c94125825502b60d741c28255049600bc203815300fe056c048837906f60f842a380ff0a6101fe12a824b005e054c2bf85270ace0f842a580ff05dd01c6017840702a60c940e881cd0caa1934204865305360e6414a807f0b8e0184038824b02b60d7404883fb0272194413382df079a189404d864f070e09a20adc527071e148a09cc3df074215da048c3af0afd01c60e681d10c9a0c9432a87dd06520bec17e815b00da189404884f307be13da030c2550fb21f74194852505f60f7c294404384a6081a017c02f064a0c4c3a6402f82a614ac01787d90b0100be19281530a560d742c281d1039a00bc32a864d07f619441ca8061008613e4156856d04e201c400084ed03020ea2030c32502a614ac1ae8585039a00bc32a83fd07f6074432681390a3a084423a82670ad6156c2b6824306a60aac0fc848504f100be0a9852b02721474017821108ea1af42b5855b06a6018400f83d70c2d01861a98243039a0104275802503fa11cc21a8061009e0d6c285812b037100be19281530a560d742c281390a3a07440e6842b0af6010417484eb049213540f1855b055a00941a9856d03fa0aac237847109060c6c13c830107f6142c2d882b3005d054e0e883830212040c11282af064a054c208873b0272072c08582b106ce199c31d84090cca0d1c26d866307f615fc1c383af0cc2078c19d836286cf0e141c1810902a60a74192873b0206104411282b10812186a158c58506da1602157c38302a60abc149807f0b7d0abe1c181530212040c0e881390b96087c11085930dd20abc158835106ce19821d7c58506f215a21d0c3df06f215921adc37906b50e761b58526871f0c941bc837d0a561ac428f413987060e1418a832502a61d340e08293053a08b430d873b027210242c2858107f60e1c30c8617072a0ce421d4385864a18721c1c1cd0c210c7600a870a835301b40d4413982720c54184c6c70d9208520a9c31d06420c7c18483110eee054a1adc37d0a750d661fd805f09d10d56000800e86a30d442be855706a614621a8c3510a1e0d3c28b435186aa0d442aa435787ea1ec41f8433f85ae1ec4368429f853e1232198c1190c810c960e681c1062a0b74366800109aa1b3c0f48610862b073c30942ef86fe14d20e0c1d10c29011e023806b08ca070436f4269812213d2130c3430d8908b610a821704620562109c29d0f6107ce0e881cf0cae10ac03384e483df1a5c178842a83bb1b5c11781dc827f0d0c126813f03e106a616f87a281c30b4c26a40db8b46168406d80e10c85068e2e2859901be17320b6c60d0b3a037c30b416789aa056616a87cc82ab1f7426a41538652089c184821281b7036c2d0414f85ee089a09fc2010651038e07180e50391046e07180e5067a059c0a981c881af1b0c15a832881ab047409186dd029d031e01e803b0b6502d6000833100261c0a056c001053a01f2055c0cd03d6007c1a1801b087e03f2020c0410da5026619e869c812f08e4194407984ee01e203dc1d1065e0cb40a6827704fa1e3c130406f81aa035c06c811700dd01e60e887ae80df1dbc26084a480c7073c01d842480a7121c146400180a6000430b83390c31000605685e100a600043f680b50c1a06a408c80988003014c08d80ad0bc2018c0008039074e01bc036817f090101be0bf84c680c701ec3f6832d001601e4053814900de1ecc25e8063022e034c0d180d680c70d34196800b070e0f1411481ef0e3a018a03cc053035101be196800b084619ec222845b021202ac06c813e80c7055429f405380c6184408d862100de02b42f0805302321832029c0ad0bc200e403b80b5018e182c0a6833b0c2e0f143b784bd08ba014c0a1818300f2041437d80b9012e13c205ac0ad0bc208a411687eb0c2501be031861100de01ec114814d073a0d3419f80b50c2608c41c5807b065a002c1c382d90ede14d429f86e1017205e40a7c4a9020902d6196800b039e1edc383845d02ba050c06a8183062901be037807b065a002c0f781f30fd61ad40fa82870c26073c24f83590c3501be03780c7023602b42f08063001601b43f7864d0c760b6405a87eb0cae03760e782ee816b0e1c0a6834d065a08a43b783c5039e12f432b845d0462133c1c5815d0a7e02d406a40c782da073c1ce811b014e05640a780630c22185430987eb018e01ec306878502d6186c0b0853c818f053c05685e104d2183408c80dd0892031a134c34d00c618440e786130fd608a408d8615073a029c0ac814f065a1ecc25e81730f0a045c30d8385079618742a086ad0efd05b608d80ad0bc21ce4310411b82da01ec3f6811b02da01ec3f681d1015a1784196800b070e0da41d386750d0611743598325070608a411687eb0fd204dc1348638864b05b43f682d9822e05ca0b6c1d1064a0b64322833d02d90b660e883a7088e117435d82d8864b074413e832f065a057413b814d03a2162c1d38687091e0afc22e84ab050e050c1d183a103060fe41f183c9076a1e6218ac0b3020902b637680ac823709dc08d40ad815a1832111c4390945068e0ae80d90e0902b6056822301ba068c18a80aa844706a40a680ad069a068c0e7820b00c60cb4005860b0c22) (ReplayFast.packedGroup 6 0xbcc0824047805200441c18217045a041c13d82f280830e0c0268047008208d43a68785010614ea023c3830082093c0338235005f00441c18701082204ac1188029045a014c3c280ff01ae0adc15e81270e4618740178091013500be0c280650c5d00a600882150022011c16683830e020b5434b871303a207341188159054a0a4c014840d009e060c38786eb005e080c12e812f013e13fc28585050a06142426e830500c1027e041809e80c30ecc0308244813f00440e881cd0aea15b42b084eb060e1f84122402f80221c4c1c1804704620564149870f0306041409582cd00521a5c15e81270e4618742f0861b005e1832027c0110e26011c16a8383059a08c40ac8293005210343808697009e0af4041809b809a154429d81ad0326025e0e281268107186c204861c809f1034149804d039607940f3820104ba013c1c58337072a025c2998537010614ea04bc09b012e154204dc091012f0fac07f8066812315242a680838766186a033c01100ce020c1b683710ab9020e008855f06de15fa03fc185028501f6119809680cf0044294839d0a4101361c1804d00220c5410a811703a205cc34b87850105013618a81170022074402681730d2e019c03e840900fe1c4c041c3310be901f60088315042a08c408b8217020e0c340818561033a1b642c2836b0b01019e2fd81190c8d013618a81170022085c083830d03060afc10a822903a207343268653009a195420483e909a2129c1c080110ac206741b5858480a70a4c116404f800201f2026c0110e25011e00882168083004410a402f82c206ea013c333004e0f640e1817d0ec5009e19983ad004e0ea2008c1cf0c2600bc0088053008e040c020804d0a6213f4270804f0bc10136008802f00a6011c081804100ce138c280804d0bc1019e00881c10f56086401781070e66064c3aa81030fb20dfc1be858080a700bc00881cd008e017400f8610808f00bc008810701061352017c38300a6004401781c10f56135416a8411008e0c9c129825504ae087c0f581ed0fb60d0c00f80ab087e0f641a885ab0bee173402f8090808f0704017801109aa0b5437f805304320564033846b003e0cb4199834303da1a4415d8047002207043d587110e76036c07c83a90a36144c28c839f0c31019e0e0802f0022019c0f581ed0fb60ccc1a1843f001602ac1c5843706a2185a033c011005e1bfc0e084d505aa08640518159054a1eac20882f100a6045c2008729057604bc1c580670306041434d812b0136036c07c812709be145c27785130a2a144427d81a704920bb4027809e80cf038420d85ef0c860e1c03340e182ba0f0430d80650c39014e0118011005e07043d581cd01c2054c32a813f047e0c8412a84110272158c2a982a700a504e60e881cd027204ec15381db06060d942364153803607b209fc011005e07043d581cd0caa08940b381d1039a0c7c152841100a604e412081fb08da121c09d8303051d04ee2ba83790add04e62ad83790aa9014e0e881cd0ad6158c2a98567081610241c4805303f5038612980110382073426a815904061842055c12d0155024627184e706f213aa033c5670a0e013c273406189160a32013c1a108050096139826d072a0a12008c383004a00bc03083dd046a004401383230052103430b861b04021e7c20487d10c1a05842a24029868e0e643a5872c804f0044108802500c20f7411b8235049600bc266832905f60bdc1358399072a103403380270506185a013c0270bc216fc1ac8618804f16b43c185ae8023009411a8211049600bc1a68011004e0ca410482f704da09ac005833303e1009e0088211004a018411a8229005e009c2ce8029056a0af43068119059e1bca014c34d07ba09b4135800b06660e641ca81f1081a186c1ea8619081200a2032c409012215d41da854480530f2c2c14027846e1782008c065022e00bc012801b042201841ee8237046a092c10d8103020e1ccc084804100220ca417b826d04d6001c0368333032607c40df81f500ea009c06c83748023006c1918203044e07c40088333057200a2032c21100c208d410d80e0804b018411a82110436009416c806501c21de2032c1d1046a00bc01282370bea0b64010806107ba08441258283027e1dec11082fb00ca172a012c06107ba08dc11a81d10422092c017821b004a133419485f50c82172c17d811901c21984141877b00cb019402f81f309c213a420883df09d500960308237046a0744108802f0bea190408c81d10496086c0708661050608043bd8139071a089409d84e10a5e0094286413983a2198410082a506460f740e6835f0cc60ffc1fd85790a7215cc2ac857f08220bfc123858503f21024029c05308d903861ee8229069a0f141c3875b096615dc29a847908220dcc1ef85808123160c2b883b70a850186108824b005e01840e080910c3a0c8c3de82b5056e09ec3bf86cf068e0e6c3c3816b05920e2c070875305ad038629785330a6e14b429a834f076a19a2048c323046e08d4108811700fe0e6c3bf87bd0d9e09ec1a38107031e107203fc5fd022e04640b9864880c300bc108823504960ca417b8061038101c6000833680c31ef430e402f870a01c40e8807f012208d410881e3005e054c20480e10cca0a5c14f806105f604e41ef83fb0aee198c1c383410cc104e6294857f0af2)))) (q (q (ReplayFast.packedGroup 6 0x7cc13240a18142038206ac0d50205042e083810d031a072207cc059054503de0ba81e0804f0cb401340f18642089a077c0350bc9029618780a480f3053403c4039807200cc2e040ed806e16d2075c00b0d9903862f380350b75017e1ca805f0f7503760ad85f681af066c02440cb85c21e043dc808c8157053424d40a982b61802050c0330921022605086b880ab0154044402580b20092036c34709ad011e03682df008d009603682df04321afc11e83110049024610b84d50d7e1d5c11e408183060702028c03300a101fe185858705c5017e156827280a3017c028813e806306140184063806a04e2018c2c70101008e0fb81dc8037006c309401184ee004200dc0230036018c048802b0c3a01fc2df401b804602a4018801b012202ac015c0370b7d006e305801b03a61a9c0488737015600ec30b8283040a0a1c01585fd08ee1bc2055c61705060bac1438229041e1872018c0a900b2008c01880ab018a18ec06b80f88157019422c80ab0c7a19a40a486da8157019423e80ab0c3902a601880a90c15024602c86148047008c04881e101ee185a048c01b03a6078400986c102ee04243eb85be80ff087422f406f8e36041a031c01b03a6032c35340318c1a00c4227860b0696006c09b40318062018c000807e80c71bb403780228063018c37680010036074c01880630dda000420f85c50216052407040638002018c03fc01b03a601fc018c0310c6d01fe00d81d30d4e171401b810b02f9018e05a806302e6045c09885ed01ba18f2008c14d0021008e011860680df006c000817301da1cbc3d083190251008e01180eb01de074c03783470d26197c19b839102c6196a037c06f004603bc09586390026024432e406f804603bc03b80590c7e069c037865b029603c4162865f030a01fc22b84af07e503c6077865b004603ac0e987690cba018c32c827702d101be31f834b03a61a6432f818501e219640e0806e834f18fc2278638804703bc000802303b204640d281e481d703bc02c86568193117406440d78c3e183a031c67300b3016400f81d300c60d1c07540d38d42032e000871080c7018c30d40ad886216fa038c0150f11018e05180590c1a0d2c26c405980c601c402c81a7036e177202cc1a7015a01640c285e30196177a02cc1a700b217f2056c1a700c60d2c01081b3039a02b406985e903f617aa069c063036602b40d381e101a6018c0d98021069617f40c280d702ba07ec1a5806f0c05069e031818f036e01c4304818f036e06ac0d38604836f018c0f082df0e0201b425682190d7e1c4411a87410d0106ae0c7806300e201640f081730e62034c0e68117045206ac398822902e6045c010834b03f6056c31941ab82b618d2038c1d300e1025e0818105035a025c3df405980c6016416e86cd0e2613543b980010d9e089c0f482f70f7905560d5815502b619a20d5c15b0cd502b60d58399053a0d1c0f0802102f61ad415e80ad036e0934227820104110736010806300da06a416f87010e621afc11a81cc83f705cc3a88117045205520e6c68105fa0b94194829304d901c61a3839900e207320d3c161034d07ae0fa8142839b0d1c14e839908c21e1413782d5042a07ac37286ae80c7018c30941b385ba0e6c0e9834b00421e1c05680010efe096c1ab83a5039905de1aa87108137060c06b409182c2026c365809080c7018c2f0416982960042075c399015a0cda069c02103f60d0c07480d303660cec075816902ee07fa09dc42d027501be010806e80530d740144201863e103a0fec0b50d6d03c61a280f0818f00dc06341fb868a1c22004c0090e9107e6145868c83eb116403241f38516186a0f8c03b006617220f3c00107a5079632585c90b4e074c37b419f83a6098201ec03d007216e202cc6cd00021b3c1cd81db033e01620acc0330081037e0fb80df02b1078e1a3842883c304ac30541db868e1c920e8c6d708fe114414581e0839f0d0c21441c7845e06ea0dec035008106c6051865280b30b7416881c7042e0c7c02c419f86660b740d884d50d7e07a411a819e83630a4c3ce4059882606f40d88058839b096c39a839b05ba118414c833f05f20fd410983f083971b3c00086cc82ff07dc115413182fe1eda095c12b02921e4c03240f181e21cac098820505d60ce41278362838b0b0c33b4137829201940978459088e04da0e0c15d01ad05f60a4817c81f3052404840a981f202a40954011802216220ddc0110d0901be008806e8373004420b4081802202020d3c0110895069600887ac83430044386419d8022109a0c7c0110e710606008827c82fb004433d416b80221dd20b3c01106ed056e008876e82b300442524155802212da0a9c0110dc504fe00884188277004420a413980221082097c011074d04ae00883688233004419540f98022127a001c01100050386008844081b7004433f40d780221152065c0110cf902ae14182870de1028e00880ca813f09dc3e584990da9026e00884b481330e6419d86a281230044383408f80221f0a041c1d70131019e19e871080cb00443434061842e1afc3d4405384961f1a027c01108d1013617a808e808f0e6413882ad0fa901062128011839e0044309402f877e0f6c1e34029834a1d9410b4011838200441c186970e26004410b8041008e00a41c1801105aa0854116802f04f6) (ReplayFast.packedGroup 6 0x1442d2805900e90146022805100b2063c3124051814e01443148631013e131a028c073008a0cf400080510c9a19540b1865080a300843988173063a08a408b80510b7d011603986ed0bc204bc05a833b02d6167c02281dc806300c408140758b5216b42d881630b3d01ce001860c80df04fc05e406d8e7e0d82016c125005901a604d810480cf0234052808680cb078419e833b00ca11f4255807a80c71d9c20280f880c30454010834b0ed608ec18f87190ecd017605f80bd000a05e40ab405387861c7a027c0e502f202f2023c1050e7a065c05e404583ee18aa021c71103c1007e113801e807f005408886fb009201a4022403580560782018c0cd017500b600a833d09a6046c089401381ce02d40fe8013018203dc0b88121019d00a639080288057075407580d301dd00a63b0818b0f2d009e3c082e10f4e064424986c10632022a00fc2170976085200bc12b0c16000e0018067005600a400b80030062009c1c983f700720e4c1fb819f00b20cf411b801f08561a5c016821b04fe1a540f6878d07f20fb4082810901b206e43154027806200ac01480170006009c05180c8804f016421481cf0d2e07bc13f8227064e009a018c0b3005300ac02180178052005c015813100a6171a014c02b002e04c4001833d00c600a41d88145028200d401840298056005c0988003067a018c0148031037a18ba014c017005607543ac80290056005c098803f007300e4020403f802e00ac0ea8759000604c401681bd007e18aa014c0030b9a037c0e38599005a16d200bc029002e06c201ac1a50c5100a60148017014600ac105810d0cc900a601480170056000c04181a9018a10cc0ce80350fbd00c62e581450ba100a605980178056000c0278017008e017401486550c4a00c4326405d82b217c2023c02b008e013c00b8053837a1892027c017086600d401986070056000c01485e0807f037c2cf40178b8e00ac00181d50d4a173400b802b00060cf41c8803f0436085410b8229057e174c2e587c102b61a3c08b82750e1e0f9a01fc1530212040c08281170306013a00bc02b03aa000c352833d018a011c00b8053021200fc0498096802f00ac00181d50d4a086c10a82290b9a00ac00181d50d4a037c0dd8599002e16d2029c1d50d4a054c2e6404380060cf4036402d867a01ba014c3910052040c0828123023a06240e4815107a212fc3b2806080530e4419e810f011e042a00bc391067a004c01f807301e6005c08780290e36072404c8107035e01f403a805d008600b411c8053015d01f610a8217059a01f204cc391079e09ec1d4409382061f9408e8098805700ac0494099838603f4173404f80060cf4097804f08ba02aa037c01300dd024e0568612811f05441e883aa80df03cc039808f021e01ba047c0d5018501ce07a849c80c71c4c16e839b0e861afc03083f5029e1ef41f883bd0f6100fe0798013020604143a384a90185000e015861900c6024c001833b018a073c04c810900e6076405c8277029a04b401f809f0416010404780330072001c06585fc8173027c0ea85d30d5602ce05185d0812701cc0318003012604b409b80b3021202e2059c04102a600cc2fb409380e6018c00180b30fc6000409680928167000c0318073029a01641408277018a04b404980b3017304140c180da816702cc05c81a30b21024e001806300e6053409380c501320424049412d84361f2410b412784ee10ac0f182bf0ba213142e64099820604140d68127025a1f3a049c14d04ee02640ed8153030205842ec40738006018c039805900ca046422c81a10272078c2fa407380b2172a031c0030126018c32885c700e60534098813a80c7186404980630b7d04ee13b862504461a22098c1910f4e0b8424980610122048c18b4073813e195201fc03f085e1a22031c277029a018c001820b00e502660a9813080ab015401240938126198c2e780030146046433681a5008e18b202ac2df0e02015410c40938126026419d800303aa04ec35581f5027104ee0a686670fa6052204cc0990146186a049c0930c2d04c60a485da8127024c32680030b96037c0e386d70b5217d40d280130c4219e2077c39b05ba1c4c35f8061029e1ef40e583f1077a0d5a049c14d000607542df80650232028c22c81a50342050c310809303061a7c083811701dd036601a813b007d03260ac85fa8127179402385fa800700ac30980d90862000c04985ca811f09dc0a68065025e162c37a80db011e12ac06482ff05520e8c1658489052101ce04f8277029a01942c586f50302036c21c84ab0512057c03983a3032a061c165409384ee19bc13b8795029a162c032818101b60b0421c84ab02be01cc1d18195087a024a001c0030c25036621885ce8007000c015c111002a1134015813d0d1604c2015c06508b21322001c059005604bc00185c68157036426180bc805700ac219407b8bee17d42fc80ab00f617ea09bc7c90855044e00a811281c3098c070865080c704dc031414987f61634032413f828e07aa09cc6630e2e1992001c037000504de21c86888133075c04c40c7828e02e43c8403d807a031c313410b8e36042c0814131825e132c0274129807600dc2de40ed841607c407640ef818a05b40274039807203bc2da4113822602fa065c191019501be0cc806e821b186c0a2861281c3)) (q (ReplayFast.packedGroup 5 0x10c0098027000e00bc00d85f4805f01840f04027803e07840088043007200b40138118805b00040f080130e42075402840278bfe02843b8401f8022078402c83ef0e6205cc0168229022e00e402380a8802300040f0802b000e070c072801100421cc40b987c5063a0c64040804c8023078401584ad016a0cec008801b8c9a198401185a88017000430681e1004e04bc22e800b063a005408880c70061002e12f81e1004e0cec00d800b023211fc196802b0dda0cf41978091057e0b6c169874d003e0c9c150802f01c1009e000801b04be07843908043004e013c00380450df2016e00e847b0162043c338404f83c2006c02e804f0086039402d806280bb013c07d85e0809f00040f080430036075402580390122001c15f82d3037e070c072809d009e0e5c1a4805d0efa03fc033404f809e0102032c0e5068a01b2027c0330b8e119c2e8402783c2010c00d81d50ed2013c09980270072018a027c1e10052006c0ea87690086004c390833307ee00e403181bf003a04840274063812217ec15f81f90be10186072805b8242014e3548081019d014600e849508f6048405886e7009f1f9c02b823300d5006e0f083ef0e6205cc1148117003601dc01c804701b9006e00081e100420c7402780cb003600b2027c3ef00721792016c00100420c740b987310696001c0e1804f063203fc026401b800200843858173022e1cc4114833b005602dc00387c502ca0552008c6ed0be900363b081e0801705bc0154007877606243b04003837a1712000c1e10016001c001860d02f6185c0068613002200040bf859c8003000402d8012802318440f0800b000e000c306817b001a016400d834b0022018c193879b00c1004600681e10c26016430a81e70c3a0714161820d0b1617842df802d0c31003600680170c19003603286070c420034005800703c205ec30b805300a2186c0088619042e134c042876080a30194310805100e5014e02880650c42014c039c3490c3a078400684db013e1862029c0650c42097c0f0800b000e05ec30b86070002186c008861909a601cc1a5844f00a6018c11883230d361ed2039c61b0c2201940e8862080a3019431081e10016001c0bd86170c0e0004006878104361da430d80110232186422886ef00a216743b6815280cb000408c81a5008616fa02dc0e70df9014630b861103e6077a023c721005603a41848047068a03a41b0875d0e7e1d82022c09100fe085402d82f101e100e60158711009600e2015c001067a01cc376804500a200ac03280750c9a189403c865080eb008418e803880a3011403986ed00a217c402c806480a301cc02280b5067a) (q (ReplayFast.packedGroup 4 0x2c08880150dfa01c40048147001e033400f81008017183400580030e42000401e833500b6006a005c0070006183400081bf03861d140c986a90079001e001860d000200a40df80e5000a1bf4009803d003a11ec0908057026a0c841288088800b18340e180030e42000437680b5007e00f2001c60d0e42000c1a280e906761bf4002810f0eba001c0e4811f01a206d401240078676019439f82590e4d0016306800301d21c8438a873d032e0412001c60d0e42000c23d8007000a00640058049012a004407180bb028e041400fc18303d5004608f874e8017001c30680190042000c23d8001001617cc01985d70b36008c2ea400b8032008401b803b0252165c0bf85b6800f18340018007065a1ed408280e5030601ba003c60d0006001c0e1875f02ba01a2003c60d0f6a000e306800302420cd400d80b100a5000e088800101da07c42f94001802200040f08711095a00aa000c00b000e000c311800b000e004401a8649003e1914380821b02ce04240008102803f000c00580070022007c16f86228007002c00380028003000402a40258002013200fc00100bd006e0008494801f0004007401180161904003c01103c21c84184801b008e0194003401b8022010c00d801f0bc204cc0d4802c803f078402580250071006e0f0801f0022) (ReplayFast.packedGroup 1 0x5c02081e10c1a00043908003000e002437680b5000a003401e8111002a035c3f240098c1a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12900 : (runProg 5 (evenMask 217) (s12900,get4 s12900 0) p12900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h11 h25 h34 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u16 := (R (R (R (R Z6253 u11 11) u34 34) u75 75) u98 98)
  have u80 := (R (R (R (R Z6254 u11 11) u34 34) u75 75) u98 98)
  have u64 := (R (R (R (R Z6255 u11 11) u34 34) u75 75) u98 98)
  have u128 := (R (R (R (R Z6256 u11 11) u34 34) u75 75) u98 98)
  have u10 := (R (R (R (R (R Z7178 u11 11) u34 34) u74 74) u75 75) u98 98)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s12900 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1852,(R Z3207 u128 128),Z7152⟩,⟨(R Z643 u9 9),(R (R Z2186 u74 74) u98 98),Z3706,(R Z643 u9 9)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u48 Z2405 48),Z4223,(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u96 Z1458 96),(R u55 (R (R Z2808 u51 51) u53 53) 55),Z4719,(R u96 Z1458 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1959,Z3323,(R (R Z7401 u34 34) u98 98)⟩,⟨(R (R Z773 u75 75) u80 80),(R Z2237 u75 75),Z3769,(R (R Z773 u75 75) u80 80)⟩,⟨(R u85 Z1186 85),(R u112 Z2474 112),Z4335,(R u85 Z1186 85)⟩,⟨(R u96 Z1558 96),(R (R Z2970 u50 50) u57 57),(R (R Z6796 u34 34) u98 98),(R u96 Z1558 96)⟩⟩,⟨⟨Z289,(R u48 Z2035 48),Z3488,(R (R Z7590 u34 34) u98 98)⟩,⟨(R Z933 u81 81),Z2300,Z3842,(R Z933 u81 81)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u113 Z2603 113),Z4459,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1645 96),Z3048,(R (R Z6936 u34 34) u98 98),(R u96 Z1645 96)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z2107 u9 9) u57 57),Z3589,(R (R Z7748 u34 34) u98 98)⟩,⟨Z1005,Z2341,Z3995,Z1005⟩,⟨(R u25 Z1375 25),Z2676,Z4619,(R u25 Z1375 25)⟩,⟨(R (R Z1791 u3 3) u51 51),Z3109,(R (R (R (R Z7058 u11 11) u34 34) u75 75) u98 98),(R (R Z1791 u3 3) u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1870 u98 98),(R u55 Z3222 55),(R (R Z7305 u11 11) u75 75)⟩,⟨(R Z666 u69 69),Z2200,Z3718,(R Z666 u69 69)⟩,⟨Z1095,(R u112 Z2428 112),Z4243,Z1095⟩,⟨(R u85 Z1500 85),(R u55 (R u54 Z2843 54) 55),Z5116,(R u85 Z1500 85)⟩⟩,⟨⟨Z189,Z1977,Z3328,(R (R Z7446 u34 34) u98 98)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u48 Z2248 48),Z3793,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1221 32),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4363,(R u32 Z1221 32)⟩,⟨(R u32 Z1573 32),Z2993,(R (R Z6841 u34 34) u98 98),(R u32 Z1573 32)⟩⟩,⟨⟨(R Z298 u69 69),(R u48 Z2050 48),Z3498,(R (R Z7596 u34 34) u98 98)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2315,Z3852,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u25 (R u10 Z1315 10) 25),(R u113 Z2616 113),Z4531,(R u25 (R u10 Z1315 10) 25)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3052,(R (R Z6993 u34 34) u98 98),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨(R Z404 u80 80),Z2122,Z3649,(R (R Z7757 u34 34) u98 98)⟩,⟨Z1019,(R u48 Z2351 48),Z4043,Z1019⟩,⟨(R (R Z1409 u75 75) u89 89),Z2680,Z4643,(R (R Z1409 u75 75) u89 89)⟩,⟨Z1808,(R (R Z3131 u53 53) u57 57),Z7080,Z1808⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1899,(R (R Z3261 u119 119) u128 128),(R (R (R (R Z7353 u11 11) u34 34) u75 75) u98 98)⟩,⟨(R u10 Z676 10),(R Z2214 u11 11),Z3741,(R u10 Z676 10)⟩,⟨(R u85 Z1127 85),(R u112 Z2432 112),Z4283,(R u85 Z1127 85)⟩,⟨(R u85 Z1512 85),(R u113 Z2921 113),Z5345,(R u85 Z1512 85)⟩⟩,⟨⟨Z193,Z2004,Z3384,(R (R Z7452 u34 34) u98 98)⟩,⟨Z921,(R u112 Z2274 112),Z3813,Z921⟩,⟨(R u96 Z1236 96),(R u113 Z2509 113),Z4391,(R u96 Z1236 96)⟩,⟨(R u96 Z1602 96),Z2999,(R (R Z6847 u34 34) u98 98),(R u96 Z1602 96)⟩⟩,⟨⟨(R Z323 u3 3),(R u112 Z2065 112),Z3506,(R (R Z7738 u34 34) u98 98)⟩,⟨(R Z984 u81 81),Z2329,Z3867,(R Z984 u81 81)⟩,⟨Z1348,Z2646,Z4551,Z1348⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3082,(R (R Z6999 u34 34) u98 98),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u10 Z472 10),Z2134,Z3656,(R u10 Z472 10)⟩,⟨Z1025,(R u112 Z2376 112),Z4139,Z1025⟩,⟨(R u96 Z1440 96),(R u54 Z2754 54),Z4683,(R u96 Z1440 96)⟩,⟨Z1815,(R Z3152 u117 117),(R (R Z7128 u34 34) u98 98),Z1815⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1923 u69 69) u117 117),Z3319,(R (R (R (R Z7359 u11 11) u34 34) u75 75) u98 98)⟩,⟨(R (R Z720 u74 74) u80 80),Z2226,Z3761,(R (R Z720 u74 74) u80 80)⟩,⟨(R u55 Z1167 55),(R u112 Z2436 112),Z4303,(R u55 Z1167 55)⟩,⟨(R u96 Z1547 96),(R u113 Z2933 113),(R (R Z6721 u34 34) u98 98),(R u96 Z1547 96)⟩⟩,⟨⟨(R u1 Z205 1),Z2018,Z3417,(R (R Z7523 u34 34) u98 98)⟩,⟨Z927,(R u112 Z2281 112),Z3823,Z927⟩,⟨(R u96 Z1245 96),(R u113 Z2550 113),Z4415,(R u96 Z1245 96)⟩,⟨(R u96 Z1606 96),(R (R Z3023 u51 51) u57 57),Z6893,(R u96 Z1606 96)⟩⟩,⟨⟨(R Z348 u69 69),(R u112 Z2073 112),Z3559,(R (R Z7742 u34 34) u98 98)⟩,⟨Z989,Z2335,Z3875,Z989⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z2652 u50 50) u51 51),Z4583,(R (R Z1357 u74 74) u89 89)⟩,⟨Z1765,(R Z3103 u128 128),Z7025,Z1765⟩⟩,⟨⟨Z621,(R Z2157 u34 34),Z3699,Z621⟩,⟨Z1038,(R u112 Z2386 112),Z4187,Z1038⟩,⟨(R u96 Z1450 96),(R u55 Z2795 55),Z4703,(R u96 Z1450 96)⟩,⟨(R Z1839 u34 34),Z3158,(R (R Z7134 u34 34) u98 98),(R Z1839 u34 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z1853,(R (R Z3208 u118 118) u128 128),Z7161⟩,⟨Z660,(R (R Z2187 u74 74) u98 98),Z3708,Z660⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u48 Z2406 48),Z4227,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1466,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z4727,Z1466⟩⟩,⟨⟨Z141,(R (R Z1973 u98 98) u118 118),Z3325,(R (R Z7413 u34 34) u98 98)⟩,⟨(R Z774 u80 80),(R Z2238 u75 75),Z3771,(R Z774 u80 80)⟩,⟨(R u85 Z1188 85),(R u112 Z2477 112),Z4339,(R u85 Z1188 85)⟩,⟨(R u96 Z1559 96),(R (R Z2971 u50 50) u57 57),(R (R Z6808 u34 34) u98 98),(R u96 Z1559 96)⟩⟩,⟨⟨Z293,(R u48 Z2038 48),Z3493,(R (R Z7591 u34 34) u98 98)⟩,⟨(R Z934 u81 81),Z2312,Z3847,(R Z934 u81 81)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R u113 Z2604 113),Z4503,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1648 96),Z3049,Z6939,(R u96 Z1648 96)⟩⟩,⟨⟨Z380,(R (R Z2108 u9 9) u57 57),Z3595,(R (R Z7751 u34 34) u98 98)⟩,⟨Z1016,Z2344,Z4019,Z1016⟩,⟨(R Z1385 u11 11),Z2677,Z4627,(R Z1385 u11 11)⟩,⟨Z1796,Z3115,(R (R Z7066 u11 11) u75 75),Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1871,(R u55 Z3225 55),(R (R (R (R Z7310 u11 11) u34 34) u75 75) u98 98)⟩,⟨(R Z668 u69 69),Z2203,Z3719,(R Z668 u69 69)⟩,⟨(R u54 Z1114 54),(R u112 Z2429 112),Z4251,(R u54 Z1114 54)⟩,⟨(R u85 Z1501 85),(R (R (R Z2887 u118 118) u119 119) u128 128),Z5122,(R u85 Z1501 85)⟩⟩,⟨⟨Z190,(R u55 Z1989 55),Z3339,(R (R Z7447 u34 34) u98 98)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u48 Z2253 48),Z3794,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1229 96),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z4367,(R u96 Z1229 96)⟩,⟨(R u96 Z1599 96),Z2994,(R (R Z6842 u34 34) u98 98),(R u96 Z1599 96)⟩⟩,⟨⟨Z300,(R u112 Z2058 112),Z3500,(R (R Z7733 u34 34) u98 98)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2319,Z3854,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u25 Z1316 25),(R u113 Z2617 113),Z4539,(R u25 Z1316 25)⟩,⟨Z1659,Z3054,(R (R Z6994 u34 34) u98 98),Z1659⟩⟩,⟨⟨(R Z405 u80 80),Z2130,Z3651,(R (R Z7758 u34 34) u98 98)⟩,⟨Z1022,(R u48 Z2359 48),Z4047,Z1022⟩,⟨(R (R Z1410 u75 75) u89 89),(R u54 Z2748 54),Z4647,(R (R Z1410 u75 75) u89 89)⟩,⟨Z1812,Z3138,Z7081,Z1812⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1919 u69 69),(R (R Z3262 u119 119) u128 128),(R (R (R (R Z7354 u11 11) u34 34) u75 75) u98 98)⟩,⟨(R Z695 u16 16),Z2217,Z3756,(R Z695 u16 16)⟩,⟨Z1133,(R u112 Z2433 112),Z4287,Z1133⟩,⟨(R Z1515 u89 89),(R u113 Z2924 113),Z5603,(R Z1515 u89 89)⟩⟩,⟨⟨(R u1 Z195 1),Z2007,Z3388,Z7477⟩,⟨Z922,(R u112 Z2275 112),Z3818,Z922⟩,⟨(R u96 Z1238 96),(R u113 Z2512 113),Z4399,(R u96 Z1238 96)⟩,⟨(R u96 Z1603 96),Z3005,Z6886,(R u96 Z1603 96)⟩⟩,⟨⟨(R Z326 u3 3),(R u112 Z2067 112),Z3553,(R (R Z7739 u34 34) u98 98)⟩,⟨(R Z985 u81 81),Z2330,Z3868,(R Z985 u81 81)⟩,⟨Z1351,Z2647,Z4559,Z1351⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3092,(R (R Z7000 u34 34) u98 98),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z2135,Z3660,(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1027,(R u112 Z2377 112),Z4171,Z1027⟩,⟨(R u96 Z1444 96),(R u54 (R (R Z2755 u50 50) u53 53) 54),Z4687,(R u96 Z1444 96)⟩,⟨Z1817,(R Z3155 u117 117),(R (R Z7129 u34 34) u98 98),Z1817⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1924,Z3320,(R (R (R (R Z7360 u11 11) u34 34) u75 75) u98 98)⟩,⟨(R Z721 u80 80),Z2227,Z3763,(R Z721 u80 80)⟩,⟨(R u85 Z1175 85),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4307,(R u85 Z1175 85)⟩,⟨(R u96 Z1548 96),(R u113 Z2936 113),Z6723,(R u96 Z1548 96)⟩⟩,⟨⟨(R u1 Z207 1),(R Z2027 u119 119),Z3445,(R (R Z7524 u34 34) u98 98)⟩,⟨(R Z930 u81 81),(R u112 Z2285 112),Z3824,(R Z930 u81 81)⟩,⟨(R u96 Z1247 96),(R u113 Z2552 113),Z4419,(R u96 Z1247 96)⟩,⟨(R u96 Z1607 96),Z3035,Z6894,(R u96 Z1607 96)⟩⟩,⟨⟨(R Z349 u69 69),(R u112 Z2074 112),Z3560,(R (R Z7745 u34 34) u98 98)⟩,⟨Z992,Z2336,Z3881,Z992⟩,⟨(R (R Z1358 u74 74) u89 89),Z2664,Z4587,(R (R Z1358 u74 74) u89 89)⟩,⟨Z1770,(R Z3104 u128 128),Z7026,Z1770⟩⟩,⟨⟨Z622,Z2165,Z3701,Z622⟩,⟨Z1039,(R u112 Z2388 112),Z4191,Z1039⟩,⟨(R u96 Z1451 96),(R u55 Z2796 55),Z4707,(R u96 Z1451 96)⟩,⟨(R Z1840 u34 34),(R u54 Z3163 54),(R (R Z7135 u34 34) u98 98),(R Z1840 u34 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1854,(R (R Z3210 u118 118) u128 128),(R (R Z7294 u11 11) u75 75)⟩,⟨Z663,(R (R Z2188 u74 74) u98 98),Z3712,Z663⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u48 Z2407 48),Z4231,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u25 Z1485 25),(R u55 (R (R Z2813 u51 51) u53 53) 55),Z4731,(R u25 Z1485 25)⟩⟩,⟨⟨Z160,(R (R Z1975 u98 98) u118 118),Z3326,(R (R Z7444 u34 34) u98 98)⟩,⟨(R (R Z775 u75 75) u80 80),Z2242,Z3773,(R (R Z775 u75 75) u80 80)⟩,⟨Z1191,(R u112 Z2478 112),Z4351,Z1191⟩,⟨(R u96 Z1560 96),Z2978,(R (R Z6839 u34 34) u98 98),(R u96 Z1560 96)⟩⟩,⟨⟨(R Z294 u69 69),(R u48 Z2045 48),Z3495,(R (R Z7594 u34 34) u98 98)⟩,⟨Z936,Z2313,Z3848,Z936⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R u113 Z2605 113),Z4511,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u96 Z1649 96),Z3050,(R (R Z6961 u34 34) u98 98),(R u96 Z1649 96)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z2109 u9 9) u57 57),Z3613,(R (R Z7752 u34 34) u98 98)⟩,⟨Z1017,Z2346,Z4031,Z1017⟩,⟨Z1395,Z2678,Z4631,Z1395⟩,⟨Z1797,Z3121,(R (R Z7072 u34 34) u98 98),Z1797⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1896 u53 53),(R (R Z3258 u119 119) u128 128),(R (R (R (R Z7322 u11 11) u34 34) u75 75) u98 98)⟩,⟨(R Z669 u69 69),Z2210,Z3735,(R Z669 u69 69)⟩,⟨(R u85 Z1122 85),(R u112 Z2430 112),Z4259,(R u85 Z1122 85)⟩,⟨(R u85 Z1506 85),(R (R (R Z2890 u118 118) u119 119) u128 128),Z5236,(R u85 Z1506 85)⟩⟩,⟨⟨Z191,(R u55 Z1993 55),Z3372,(R (R Z7450 u34 34) u98 98)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u112 Z2269 112),Z3795,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1232 96),(R u113 Z2506 113),Z4375,(R u96 Z1232 96)⟩,⟨(R u96 Z1600 96),Z2996,(R (R Z6845 u34 34) u98 98),(R u96 Z1600 96)⟩⟩,⟨⟨Z308,(R u112 Z2061 112),Z3501,(R (R Z7734 u34 34) u98 98)⟩,⟨Z968,Z2326,Z3861,Z968⟩,⟨(R u25 (R u10 Z1317 10) 25),Z2628,Z4543,(R u25 (R u10 Z1317 10) 25)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3080,(R (R Z6995 u34 34) u98 98),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u65 Z450 65),Z2131,Z3652,(R (R Z7766 u34 34) u98 98)⟩,⟨Z1023,(R u48 Z2361 48),Z4119,Z1023⟩,⟨(R (R Z1412 u75 75) u89 89),(R u54 Z2749 54),Z4671,(R (R Z1412 u75 75) u89 89)⟩,⟨Z1813,Z3141,(R (R Z7085 u34 34) u98 98),Z1813⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1920 u69 69) u117 117),Z3317,(R (R (R (R Z7355 u11 11) u34 34) u75 75) u98 98)⟩,⟨Z705,Z2218,Z3758,Z705⟩,⟨Z1138,(R u112 Z2434 112),Z4291,Z1138⟩,⟨(R u32 Z1535 32),(R u113 Z2927 113),Z5621,(R u32 Z1535 32)⟩⟩,⟨⟨(R u1 Z199 1),Z2014,Z3399,Z7478⟩,⟨Z924,(R u112 Z2279 112),Z3820,Z924⟩,⟨(R u96 Z1241 96),(R u113 Z2513 113),Z4407,(R u96 Z1241 96)⟩,⟨(R u96 Z1604 96),Z3009,(R (R Z6891 u34 34) u98 98),(R u96 Z1604 96)⟩⟩,⟨⟨Z346,(R u112 Z2070 112),Z3555,(R (R Z7740 u34 34) u98 98)⟩,⟨(R Z986 u81 81),Z2332,Z3869,(R Z986 u81 81)⟩,⟨(R (R Z1354 u74 74) u89 89),Z2648,Z4575,(R (R Z1354 u74 74) u89 89)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z3099 u128 128),Z7001,(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u75 75) u80 80),Z2136,Z3665,(R (R (R Z614 u74 74) u75 75) u80 80)⟩,⟨Z1029,(R u112 Z2378 112),Z4175,Z1029⟩,⟨(R u96 Z1445 96),(R u54 (R (R Z2757 u50 50) u53 53) 54),Z4691,(R u96 Z1445 96)⟩,⟨Z1818,(R Z3156 u117 117),(R (R Z7130 u34 34) u98 98),Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u54 Z1934 54),Z3321,(R (R (R (R Z7361 u11 11) u34 34) u75 75) u98 98)⟩,⟨(R (R Z723 u74 74) u80 80),Z2229,Z3765,(R (R Z723 u74 74) u80 80)⟩,⟨(R u85 Z1177 85),(R u112 Z2472 112),Z4311,(R u85 Z1177 85)⟩,⟨(R u96 Z1549 96),Z2946,(R (R (R (R Z6769 u11 11) u34 34) u75 75) u98 98),(R u96 Z1549 96)⟩⟩,⟨⟨(R u1 Z212 1),(R Z2028 u119 119),Z3451,(R (R Z7525 u34 34) u98 98)⟩,⟨(R Z931 u81 81),(R u112 Z2287 112),Z3825,(R Z931 u81 81)⟩,⟨(R u25 Z1255 25),(R u113 Z2557 113),Z4423,(R u25 Z1255 25)⟩,⟨(R u96 Z1643 96),Z3042,Z6895,(R u96 Z1643 96)⟩⟩,⟨⟨(R Z352 u69 69),(R u112 Z2076 112),Z3561,(R (R Z7746 u34 34) u98 98)⟩,⟨Z993,Z2338,Z3983,Z993⟩,⟨Z1360,Z2670,Z4607,Z1360⟩,⟨(R (R Z1788 u3 3) u51 51),Z3105,(R (R Z7053 u11 11) u75 75),(R (R Z1788 u3 3) u51 51)⟩⟩,⟨⟨Z628,Z2168,Z3703,Z628⟩,⟨Z1040,(R u112 Z2389 112),Z4199,Z1040⟩,⟨(R u96 Z1452 96),(R u55 Z2797 55),Z4711,(R u96 Z1452 96)⟩,⟨(R Z1841 u34 34),(R u54 Z3166 54),(R (R Z7136 u34 34) u98 98),(R Z1841 u34 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1865 u98 98),Z3211,(R (R (R (R Z7297 u11 11) u34 34) u75 75) u98 98)⟩,⟨(R Z665 u69 69),Z2189,Z3716,(R Z665 u69 69)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u48 Z2408 48),Z4239,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1490 u21 21),(R u55 (R u54 Z2841 54) 55),Z5060,(R Z1490 u21 21)⟩⟩,⟨⟨Z188,(R (R Z1976 u98 98) u118 118),Z3327,(R (R Z7445 u34 34) u98 98)⟩,⟨Z883,(R u48 Z2247 48),Z3774,Z883⟩,⟨(R Z1199 u119 119),(R u112 Z2481 112),Z4355,(R Z1199 u119 119)⟩,⟨Z1572,Z2989,(R (R Z6840 u34 34) u98 98),Z1572⟩⟩,⟨⟨(R Z296 u69 69),(R u48 Z2047 48),Z3496,(R (R Z7595 u34 34) u98 98)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2314,Z3849,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1307,(R u113 Z2615 113),Z4523,Z1307⟩,⟨(R u96 Z1652 96),Z3051,(R (R Z6992 u34 34) u98 98),(R u96 Z1652 96)⟩⟩,⟨⟨(R Z403 u80 80),Z2110,Z3644,(R (R Z7753 u34 34) u98 98)⟩,⟨Z1018,Z2347,Z4035,Z1018⟩,⟨Z1404,Z2679,Z4635,Z1404⟩,⟨Z1798,(R (R Z3130 u53 53) u57 57),Z7075,Z1798⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z1897 u53 53),(R (R Z3259 u119 119) u128 128),(R (R Z7325 u11 11) u75 75)⟩,⟨(R Z670 u69 69),(R Z2211 u11 11),Z3739,(R Z670 u69 69)⟩,⟨(R u85 Z1126 85),(R u112 Z2431 112),Z4275,(R u85 Z1126 85)⟩,⟨(R u85 Z1507 85),(R (R Z2892 u118 118) u128 128),Z5242,(R u85 Z1507 85)⟩⟩,⟨⟨Z192,(R u55 Z1996 55),Z3375,(R (R Z7451 u34 34) u98 98)⟩,⟨Z920,(R u112 Z2273 112),Z3810,Z920⟩,⟨(R u96 Z1235 96),(R u113 Z2508 113),Z4383,(R u96 Z1235 96)⟩,⟨(R u96 Z1601 96),Z2997,(R (R Z6846 u34 34) u98 98),(R u96 Z1601 96)⟩⟩,⟨⟨Z309,(R u112 Z2064 112),Z3505,(R (R Z7735 u34 34) u98 98)⟩,⟨(R Z983 u81 81),Z2327,Z3866,(R Z983 u81 81)⟩,⟨(R u10 Z1327 10),Z2645,Z4547,(R u10 Z1327 10)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3081,(R (R Z6998 u34 34) u98 98),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z2133,Z3653,(R (R Z7768 u34 34) u98 98)⟩,⟨Z1024,(R u112 Z2375 112),Z4127,Z1024⟩,⟨(R u32 Z1420 32),(R u54 Z2750 54),Z4679,(R u32 Z1420 32)⟩,⟨Z1814,Z3147,(R (R Z7097 u34 34) u98 98),Z1814⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1922 u69 69) u117 117),Z3318,(R (R (R (R Z7356 u11 11) u34 34) u75 75) u98 98)⟩,⟨(R (R Z718 u74 74) u80 80),Z2223,Z3760,(R (R Z718 u74 74) u80 80)⟩,⟨Z1148,(R u112 Z2435 112),Z4299,Z1148⟩,⟨(R u96 Z1546 96),(R u113 Z2930 113),Z6713,(R u96 Z1546 96)⟩⟩,⟨⟨(R u1 Z201 1),Z2016,Z3415,(R (R Z7491 u34 34) u98 98)⟩,⟨Z925,(R u112 Z2280 112),Z3821,Z925⟩,⟨(R u96 Z1242 96),(R (R u113 (R Z2521 u81 81) 113) u117 117),Z4411,(R u96 Z1242 96)⟩,⟨(R u96 Z1605 96),Z3018,Z6892,(R u96 Z1605 96)⟩⟩,⟨⟨(R Z347 u69 69),(R u112 Z2071 112),Z3557,(R (R Z7741 u34 34) u98 98)⟩,⟨(R Z988 u81 81),Z2333,Z3870,(R Z988 u81 81)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z2651 u50 50) u51 51),Z4579,(R (R Z1356 u74 74) u89 89)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z3101 u128 128),Z7010,(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨Z618,(R u10 Z2146 10),Z3697,Z618⟩,⟨Z1031,(R u112 Z2385 112),Z4183,Z1031⟩,⟨(R u96 Z1446 96),(R u54 (R (R Z2759 u50 50) u53 53) 54),Z4695,(R u96 Z1446 96)⟩,⟨Z1828,(R Z3157 u117 117),(R (R Z7131 u34 34) u98 98),Z1828⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1954,Z3322,(R (R Z7381 u11 11) u75 75)⟩,⟨(R (R Z749 u11 11) u16 16),Z2232,Z3767,(R (R Z749 u11 11) u16 16)⟩,⟨(R u85 Z1185 85),(R u112 Z2473 112),Z4315,(R u85 Z1185 85)⟩,⟨(R u96 Z1556 96),Z2958,(R (R Z6783 u34 34) u98 98),(R u96 Z1556 96)⟩⟩,⟨⟨(R Z272 u2 2),Z2030,Z3460,(R (R Z7589 u34 34) u98 98)⟩,⟨(R Z932 u81 81),Z2295,Z3830,(R Z932 u81 81)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),(R (R Z2574 u98 98) u118 118),Z4455,(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R u96 Z1644 96),Z3046,(R (R (R (R Z6922 u11 11) u34 34) u75 75) u98 98),(R u96 Z1644 96)⟩⟩,⟨⟨Z354,Z2083,Z3579,(R (R Z7747 u34 34) u98 98)⟩,⟨Z999,Z2339,Z3987,Z999⟩,⟨(R u25 Z1371 25),Z2675,Z4615,(R u25 Z1371 25)⟩,⟨(R (R Z1789 u3 3) u51 51),Z3108,(R (R Z7055 u11 11) u75 75),(R (R Z1789 u3 3) u51 51)⟩⟩,⟨⟨Z634,(R (R Z2184 u74 74) u98 98),Z3704,Z634⟩,⟨(R u85 Z1070 85),(R u48 Z2402 48),Z4219,(R u85 Z1070 85)⟩,⟨(R u96 Z1456 96),(R u55 Z2807 55),Z4715,(R u96 Z1456 96)⟩,⟨Z1850,(R (R Z3205 u118 118) u128 128),Z7138,Z1850⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12900 ok12900)
