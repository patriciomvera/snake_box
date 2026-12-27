import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s28641 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1134992876326117404) (lf 286731) (lf 286731)) (node (lf 101716168335525) (lf 9150485876150976970798) (lf 101716168335525) (lf 101716168335525)) (node (lf 14966972559) (lf 6051207670890045292552) (lf 14966972559) (lf 14966972559)) (node (lf 66528440393833) (lf 9003074048749571244070) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 112711552835717) (lf 6862900443329807499280) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686353) (lf 9372081008709192351820) (lf 16174686353) (lf 16174686353)) (node (lf 6241869851) (lf 9076536751577721241612) (lf 6241869851) (lf 6241869851)) (lf 1056895)) (node (node (lf 118208171532435) (lf 8043555121041219354652) (lf 118208171532435) (lf 118208171532435)) (node (lf 1531963) (lf 725162012908371982) (lf 1531963) (lf 1531963)) (node (lf 23757406242) (lf 8707754993589701623822) (lf 23757406242) (lf 23757406242)) (lf 3326247)) (node (node (lf 86441664369572614550765582) (lf 9371783745845017919518) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 1157559255793827878) (lf 1515681) (lf 1515681)) (node (lf 1080994217999302828) (lf 1044919782925025306) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3178861))) (node (node (node (lf 13355835527) (lf 927836086473162787) (lf 13355835527) (lf 13355835527)) (node (lf 12550791341) (lf 1080980470881976372) (lf 12550791341) (lf 12550791341)) (node (lf 16174948553) (lf 891787497708077064) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979499) (lf 1099005860212703282) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 9961593105863934074890) (lf 7896134284241535614992) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1098981675520925860) (lf 9150666042126304673878) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832853205) (lf 8707754992490189996044) (lf 14832853205) (lf 14832853205)) (lf 3318163)) (node (node (lf 119309428007049) (lf 7896044218846057807900) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074909) (lf 747686058896179222) (lf 4094074909) (lf 4094074909)) (node (lf 16577781927) (lf 9224470993237368012814) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 303139) (lf 7379481348182792060968) (lf 303139) (lf 303139)) (node (lf 179226167328839) (lf 1044943976006484038) (lf 179226167328839) (lf 179226167328839)) (node (lf 16846348531) (lf 9076861018447473901594) (lf 16846348531) (lf 16846348531)) (lf 3375481))) (node (node (node (lf 110510650499205) (lf 1116991671687872547) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684992653) (lf 8043681238323460374586) (lf 12684992653) (lf 12684992653)) (node (lf 7986667591) (lf 9003074032256896827400) (lf 7986667591) (lf 7986667591)) (node (lf 1144052860663513306) (lf 9224434995226674561094) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 82208726765350394861289480) (lf 7896017195049270280216) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 101717107859607) (lf 725156514947497992) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967070935) (lf 9224470992137856385036) (lf 14967070935) (lf 14967070935)) (lf 3211535)) (node (node (lf 10404224882845128286218) (lf 8855419025868775440412) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228341807) (lf 88521021210650) (lf 4228341807) (lf 4228341807)) (node (lf 136905372803241) (lf 1062931982679687190) (lf 136905372803241) (lf 136905372803241)) (lf 3342661)) (node (node (lf 125906229502117) (lf 8043681228427855724584) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528713) (lf 17248911468) (lf 4899528713) (lf 4899528713)) (node (lf 9298276040563618513108) (lf 8707755005684329529380) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3539325))) (node (node (node (lf 1155085) (lf 1080981565829988387) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 9372080998813587701818) (lf 7583703087) (lf 7583703087)) (node (lf 8120901719) (lf 9002650696090946486284) (lf 8120901719) (lf 8120901719)) (node (lf 139104664527069) (lf 135255768875116) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18522472472) (lf 7379409283991684235292) (lf 18522472472) (lf 18522472472)) (node (lf 3825639449) (lf 725157614727577612) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 9002749776382260445198) (lf 1827037) (lf 1827037)) (lf 3490073)) (node (node (lf 1946378253) (lf 7379508364282998194206) (lf 1946378253) (lf 1946378253)) (node (lf 9371806279240076607646) (lf 891802896977936420) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 59930564993069) (lf 137449020801046) (lf 59930564993069) (lf 59930564993069)) (lf 3408225)) (node (node (lf 127004935774343) (lf 954862088592195628) (lf 127004935774343) (lf 127004935774343)) (node (lf 1786060) (lf 630578717978099720) (lf 1786060) (lf 1786060)) (node (lf 140204444672215) (lf 891803990382493734) (lf 140204444672215) (lf 140204444672215)) (lf 963849490866135056)))) (node (node (node (node (lf 1204359) (lf 819741997224189982) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 9150512897748741242926) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965261) (lf 9224047651573859532808) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955257345633878072) (lf 137450094542886) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 918828891648401540) (lf 954855489643282448) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1378133375302656034) (lf 9371909873022863589454) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 14832853147) (lf 8707610877302113878028) (lf 14832853147) (lf 14832853147)) (lf 2105599)) (node (node (lf 7895918115861830975622) (lf 7379481341585722294300) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751533025091610) (lf 88520215904270) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16242229476) (lf 9224263827654508593166) (lf 16242229476) (lf 16242229476)) (lf 3375405)) (node (node (lf 8191210140627843104918) (lf 8043699237328807100446) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105505) (lf 108862456250418) (lf 2105505) (lf 2105505)) (node (lf 13577380161132188794928) (lf 1107970178647736346) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3441009))) (node (node (node (lf 1122313) (lf 1144008871808172067) (lf 1122313) (lf 1122313)) (node (lf 1523886) (lf 8043618185729653817398) (lf 1523886) (lf 1523886)) (node (lf 2768982) (lf 1098953083654127624) (lf 2768982) (lf 2768982)) (node (lf 68727732002875) (lf 16375513138) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 96217938927759) (lf 6862891440528599253016) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675520925860) (lf 9372081014206750490710) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804045) (lf 9224263826554996965388) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 7969822190145161576584) (lf 9297996768450533867548) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 891801246972297238) (lf 8389107741) (lf 8389107741)) (node (lf 66528037642313) (lf 9076491721079005593622) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)) (node (node (lf 29140078370853) (lf 7379508369780556333096) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 1098987171535028294) (lf 127008023060679) (lf 127008023060679)) (node (lf 204517216788532) (lf 9224480007033692536858) (lf 204517216788532) (lf 204517216788532)) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 1135007169977434147) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488437388) (lf 963886880972783674) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 135804250415303) (lf 135249057988616) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052310303523002) (lf 9076897071433748742214) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 79724190736521) (lf 954873082366459928) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322663) (lf 738678858701897736) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967038159) (lf 82472901722126) (lf 14967038159) (lf 14967038159)) (lf 3490065)) (node (node (lf 120407060603027) (lf 9372062967922403770396) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 1062938033081122842) (lf 4228309023) (lf 4228309023)) (node (lf 9150666052579048063144) (lf 1125982378402398230) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342663)) (node (node (lf 1026919682362613892) (lf 7896134297435675148328) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119310502125705) (lf 1157560360003092588) (lf 119310502125705) (lf 119310502125705)) (node (lf 9298262528114529304756) (lf 9224263839749136498724) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3539327))) (node (node (node (lf 42333143932939) (lf 1144046255204073507) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288670225) (lf 8855401035659521736776) (lf 3288670225) (lf 3288670225)) (node (lf 8120901657) (lf 82472767504396) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513899808129212) (lf 137455463252086) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 47830836387863) (lf 7895918118056491204636) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 1157515273583230988) (lf 8120639513) (lf 8120639513)) (node (lf 1826977) (lf 8707610878401625505806) (lf 1826977) (lf 1826977)) (lf 3490077)) (node (node (lf 846764701413228684) (lf 6863008537417445982238) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 499761) (lf 17248321572) (lf 499761) (lf 499761)) (node (lf 68726792233005) (lf 8560027925209495666714) (lf 68726792233005) (lf 68726792233005)) (lf 3514795)) (node (node (lf 1035923583082487942) (lf 1080980470345105452) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249124504285802504204) (lf 9002641686692668473352) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 140204310421719) (lf 1098969576328544294) (lf 140204310421719) (lf 140204310421719)) (lf 783709901133471768)))) (node (node (node (node (lf 11074117765) (lf 1080950779503992862) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289445) (lf 9372026949020989390894) (lf 128104984289445) (lf 128104984289445)) (node (lf 7583965201) (lf 9224065665972369047560) (lf 7583965201) (lf 7583965201)) (node (lf 136905775456473) (lf 1044943972181000242) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1171471) (lf 954862086713147408) (lf 1171471) (lf 1171471)) (node (lf 3557187621) (lf 1144031967324389462) (lf 3557187621) (lf 3557187621)) (node (lf 1126021967399051418) (lf 891789696731332620) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3162371)) (node (node (lf 7896026205551422750854) (lf 8043591149838238384156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16845889723) (lf 1157554856136638478) (lf 16845889723) (lf 16845889723)) (node (lf 16443613413) (lf 129751902421006) (lf 16443613413) (lf 16443613413)) (lf 3522861)) (node (node (lf 270367) (lf 9150512888952648220702) (lf 270367) (lf 270367)) (node (lf 21743894600) (lf 141303082745906) (lf 21743894600) (lf 21743894600)) (node (lf 132507057856689) (lf 9002902905366661087258) (lf 132507057856689) (lf 132507057856689)) (lf 3539313))) (node (node (node (lf 40134926082057) (lf 963865983540641827) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532865974057410572) (lf 963886880704348214) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14765719765) (lf 8707754990291166740488) (lf 14765719765) (lf 14765719765)) (node (lf 69827243499579) (lf 1126034055449444402) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 927828394321764486) (lf 6641539518842936737816) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 65425170161715) (lf 9372081016405773746266) (lf 65425170161715) (lf 65425170161715)) (node (lf 16980353181) (lf 129751768203276) (lf 16980353181) (lf 16980353181)) (lf 3383707)) (node (node (lf 50029859676187) (lf 9371846795140289593372) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 10805755926) (lf 16980091067) (lf 16980091067)) (node (lf 1621361844068098088) (lf 8560027923010472411158) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3473729)) (node (node (lf 1315079681447600162) (lf 8855256902879259574312) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1035945575865450695) (lf 1157554862176436328) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 139104664576181) (lf 9002758795676143108132) (lf 139104664576181) (lf 139104664576181)) (lf 3219847))) (node (node (node (lf 7379382255801213173892) (lf 1135019264605519907) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702671) (lf 9371909862027747311674) (lf 11879702671) (lf 11879702671)) (node (lf 135804116066455) (lf 5534662810227242549260) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 9003074085033454960744) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7674638256168252850316) (lf 963886878691082264) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107989974287311014) (lf 1044923633363648520) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 17114587295) (lf 8707556835206096961550) (lf 17114587295) (lf 17114587295)) (lf 3277077)) (node (node (lf 120409073901723) (lf 8043537107742221467678) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 1098966830100152346) (lf 12819325111) (lf 12819325111)) (node (lf 9150666052578913616040) (lf 9224263832052555104278) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195219)) (node (node (lf 10846928735012546469922) (lf 1135023665605214248) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 972891882211819656) (lf 17248993398) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 69827109511223) (lf 129753378816036) (lf 69827109511223) (lf 69827109511223)) (lf 756683904920084496))) (node (node (node (lf 42334217707533) (lf 954846693550129168) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702697) (lf 9372026963314640552008) (lf 11879702697) (lf 11879702697)) (node (lf 14564384921) (lf 693631311784656908) (lf 14564384921) (lf 14564384921)) (lf 14093889002893577273406)) (node (node (lf 1252047977422454807) (lf 9297870667660967264284) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622839) (lf 891801246301208588) (lf 16711622839) (lf 16711622839)) (node (lf 1810593) (lf 891790796242960398) (lf 1810593) (lf 1810593)) (lf 3195173)) (node (node (lf 17044242358287) (lf 7379535385880762466334) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564849) (lf 891803996489564198) (lf 1564849) (lf 1564849)) (node (lf 139104396091565) (lf 9224110711864247484442) (lf 139104396091565) (lf 139104396091565)) (lf 3228003)) (node (node (lf 22542605918217) (lf 9298140892434703007788) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738445) (lf 5682236760618164142088) (lf 14832738445) (lf 14832738445)) (node (lf 135805189939383) (lf 8707755006783841157158) (lf 135805189939383) (lf 135805189939383)) (lf 1116976278524944408)))) (node (node (node (node (lf 11208302727) (lf 1080956277062172707) (lf 11208302727) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 8043618184630142189620) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448465) (lf 9002749773083725561864) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302812229816) (lf 1107994367903711282) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 43432789811215) (lf 7600959357463881646096) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 1135043459767304312) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869853) (lf 1098955282677383180) (lf 6241869853) (lf 6241869853)) (lf 3227907)) (node (node (lf 84628054252200188107210760) (lf 8043600157037493141532) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 1107974028549603342) (lf 4094124085) (lf 4094124085)) (node (lf 16577798375) (lf 134149948997646) (lf 16577798375) (lf 16577798375)) (lf 3277107)) (node (node (lf 1319071) (lf 8855419026968287068190) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 141303619682354) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153054011328954544) (lf 9003056027753991962650) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3342709))) (node (node (node (lf 1188989886728962057) (lf 1135002771930857507) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 15906250925) (lf 9150548930943806783542) (lf 15906250925) (lf 15906250925)) (node (lf 134155184308437) (lf 127552476479496) (lf 134155184308437) (lf 134155184308437)) (node (lf 139105067229371) (lf 9076843028238220197958) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1187857) (lf 7379454317788934766616) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 88519813898248) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087583) (lf 134149814779916) (lf 6376087583) (lf 6376087583)) (lf 3326217)) (node (node (lf 32437673615371) (lf 981901277469032476) (lf 32437673615371) (lf 32437673615371)) (node (lf 12684992669) (lf 1125988427595989014) (lf 12684992669) (lf 12684992669)) (node (lf 132506789404841) (lf 9224110709665224228886) (lf 132506789404841) (lf 132506789404841)) (lf 3178821)) (node (node (lf 99517145063557) (lf 9371783751342576058408) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575865442438) (lf 1157560359734657128) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136905641074869) (lf 1062939679261081636) (lf 136905641074869) (lf 136905641074869)) (lf 3416479))) (node (node (node (lf 7379454317793767399556) (lf 1135020364117164067) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 105015105872015) (lf 9371927876426256826426) (lf 105015105872015) (lf 105015105872015)) (node (lf 1108004270018969750) (lf 7305550241306580729868) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 114852675792889672121417788) (lf 137454523727976) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10335994003) (lf 6346391615862070296604) (lf 10335994003) (lf 10335994003)) (node (lf 1107989974220062870) (lf 17248092168) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761937) (lf 7305649321597894688782) (lf 761937) (lf 761937)) (lf 3277079)) (node (node (lf 981886983952629915) (lf 7895990176750040891422) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 747687708901818404) (lf 12819292335) (lf 12819292335)) (node (lf 62129722712141) (lf 129752439291926) (lf 62129722712141) (lf 62129722712141)) (lf 3342675)) (node (node (lf 100617059377319) (lf 9298140890235679752232) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044953874766045320) (lf 1126034058066739316) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1684415537855774774) (lf 134151425392676) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 819734300642795536))) (node (node (node (lf 95117487743109) (lf 7379400270195359711248) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686289) (lf 1135023668021133388) (lf 11879686289) (lf 11879686289)) (node (lf 16711885001) (lf 738667308058443788) (lf 16711885001) (lf 16711885001)) (lf 9445881521099733975230)) (node (node (lf 118207768879251) (lf 954855490448588828) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416524441) (lf 17248124940) (lf 12416524441) (lf 12416524441)) (node (lf 2105553) (lf 1098956382189010958) (lf 2105553) (lf 2105553)) (lf 3162407)) (node (node (lf 52231030431771) (lf 8043618172535514284062) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 1062940782329954342) (lf 1548465) (lf 1548465)) (node (lf 130307497500845) (lf 91269800181786) (lf 130307497500845) (lf 130307497500845)) (lf 3178857)) (node (node (lf 89462576903014139050622984) (lf 8043618181331607306286) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14027448519) (lf 8707502788712033533960) (lf 14027448519) (lf 14027448519)) (node (lf 9150697582724241866934) (lf 9224263840848648126502) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 783712100156727324))))) (node (node (node (node (node (lf 17314365450) (lf 756691601501478942) (lf 17314365450) (lf 17314365450)) (node (lf 92919941079177) (lf 9371864819434403758126) (lf 92919941079177) (lf 92919941079177)) (node (lf 999913480378695822) (lf 82472499068936) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 66528440393817) (lf 9076861025044543668262) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 112711552966797) (lf 7379409277394614468624) (lf 112711552966797) (lf 112711552966797)) (node (lf 32439284441139) (lf 8855401038958056620110) (lf 32439284441139) (lf 32439284441139)) (node (lf 8255135771) (lf 747674507313201164) (lf 8255135771) (lf 8255135771)) (lf 1056893)) (node (node (lf 118209782145171) (lf 9297933718055750565916) (lf 118209782145171) (lf 118209782145171)) (node (lf 33539064487963) (lf 725164211931660302) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892581) (lf 108861181181966) (lf 1892581) (lf 1892581)) (lf 3424553)) (node (node (lf 87421577519247) (lf 7600959365160463040542) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105529) (lf 1107976778603741222) (lf 2105529) (lf 2105529)) (node (lf 1135039063399170220) (lf 1062934181702942746) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 981879282806915107) (lf 11208417415) (lf 11208417415)) (node (lf 12483674284) (lf 1117009267901005876) (lf 12483674284) (lf 12483674284)) (node (lf 14027399313) (lf 1044909887320375304) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979483) (lf 1108013059601662002) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 9961593105864873598986) (lf 8855364976076177129488) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134153036562613) (lf 9372026971011221946454) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832853197) (lf 108861046964236) (lf 14832853197) (lf 14832853197)) (lf 3326211)) (node (node (lf 828750302635278472) (lf 8043618171436002656284) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107765) (lf 1157516373765963798) (lf 8389107765) (lf 8389107765)) (node (lf 15503777959) (lf 9224480000436622770190) (lf 15503777959) (lf 15503777959)) (lf 3408183)) (node (node (lf 319523) (lf 7895990182247599030312) (lf 319523) (lf 319523)) (node (lf 118211393167559) (lf 1062958374515998790) (lf 118211393167559) (lf 118211393167559)) (node (lf 137455464251635) (lf 134150754304026) (lf 137455464251635) (lf 137455464251635)) (lf 3408249))) (node (node (node (lf 92919001325701) (lf 1135006070465789987) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906349229) (lf 8043699252721969889338) (lf 15906349229) (lf 15906349229)) (node (lf 5839052823) (lf 9076861008551869251592) (lf 5839052823) (lf 5839052823)) (node (lf 1144052860663513274) (lf 134153707094086) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 82209907429036952849072140) (lf 7379517368183718068248) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 725157614459142152) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070927) (lf 9224479999337111142412) (lf 14967070927) (lf 14967070927)) (lf 3244303)) (node (node (lf 10404369013426366930954) (lf 9150566931048665137180) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341791) (lf 141297579343898) (lf 4228341791) (lf 4228341791)) (node (lf 132506789159081) (lf 10066739222) (lf 132506789159081) (lf 132506789159081)) (lf 3162439)) (node (node (lf 810742502202318980) (lf 9298059825442386935848) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259986953) (lf 1099008062255956076) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298276040563618513076) (lf 108862657576996) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3359103))) (node (node (node (lf 15944059559947) (lf 1135024762163740707) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288703017) (lf 9371864833728054919240) (lf 3288703017) (lf 3288703017)) (node (lf 5973401625) (lf 9076437672385918910476) (lf 5973401625) (lf 5973401625)) (node (lf 139104664527037) (lf 9076897092324469669996) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 18522472476) (lf 7526983236581629083676) (lf 18522472476) (lf 18522472476)) (node (lf 8120639541) (lf 725162012774154252) (lf 8120639541) (lf 8120639541)) (node (lf 1827033) (lf 9076536752677232869390) (lf 1827033) (lf 1827033)) (lf 3162395)) (node (node (lf 4093878299) (lf 954862087652671518) (lf 4093878299) (lf 4093878299)) (node (lf 516157) (lf 1044925284308811812) (lf 516157) (lf 516157)) (node (lf 68727060930637) (lf 9224480004834669281302) (lf 68727060930637) (lf 68727060930637)) (lf 3440993)) (node (node (lf 127005338427527) (lf 8043618180232095678508) (lf 127005338427527) (lf 127005338427527)) (node (lf 1786062) (lf 7305541231908302716936) (lf 1786062) (lf 1786062)) (node (lf 140204444672183) (lf 1044926379994791974) (lf 140204444672183) (lf 140204444672183)) (lf 1080943082922598416)))) (node (node (node (node (lf 9798992004) (lf 900806791724818462) (lf 9798992004) (lf 9798992004)) (node (lf 128105521160359) (lf 8855401021365870575662) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436448785) (lf 693629112761401352) (lf 5436448785) (lf 5436448785)) (node (lf 136905775554793) (lf 9076897053841562697766) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 918828892453732493) (lf 954857688666570768) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1378133375436873762) (lf 9150666037728258162766) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16846151899) (lf 91268860657676) (lf 16846151899) (lf 16846151899)) (lf 2105597)) (node (node (lf 7896026205551489900690) (lf 6862999529118679597084) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685107355) (lf 891801246435426318) (lf 12685107355) (lf 12685107355)) (node (lf 15906709733) (lf 8707908115977032499214) (lf 15906709733) (lf 15906709733)) (lf 3391789)) (node (node (lf 8191210140627843104910) (lf 9371864810638310735902) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 127554154201138) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 13577380161131920359472) (lf 1125984577425653786) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 810743593928343587) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 7896107283534492270646) (lf 1417261) (lf 1417261)) (node (lf 2768986) (lf 1107960283043086344) (lf 2768986) (lf 2768986)) (node (lf 68727731871803) (lf 16509747250) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 113811198713999) (lf 7379400274593406222360) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499191) (lf 9298239996915272777818) (lf 1499191) (lf 1499191)) (node (lf 16980353237) (lf 8707908114877520871436) (lf 16980353237) (lf 16980353237)) (lf 3482023)) (node (node (lf 972878685320454280) (lf 9371783744745506291740) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107381) (lf 1157533965952270358) (lf 12685107381) (lf 12685107381)) (node (lf 66528037642281) (lf 6125057705276382412822) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)) (node (node (lf 10773132750418941878306) (lf 954862088323760168) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 127007083520135) (lf 1107994370789785670) (lf 127007083520135) (lf 127007083520135)) (node (lf 204517485223988) (lf 7305658340891777351716) (lf 204517485223988) (lf 204517485223988)) (lf 3506553))) (node (node (node (lf 110512261177481) (lf 1117002666804314147) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 981901279482298426) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 137448081276936) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 9224471024023693590598) (lf 2072701) (lf 2072701))) (node (node (lf 97316511015049) (lf 7896107267041817853976) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802505322647) (lf 747686057956655112) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967038111) (lf 9076473702282449567758) (lf 14967038111) (lf 14967038111)) (lf 3522833)) (node (node (lf 120409073885339) (lf 9372080982320913285148) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341879) (lf 1157554856941944858) (lf 8523341879) (lf 8523341879)) (node (lf 8855486620552901755048) (lf 108861718052886) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391821)) (node (node (lf 1026919682631049348) (lf 8855364989270316662824) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 128106595147913) (lf 1126029660020228204) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298276040562678857908) (lf 127554355527716) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 684626310546522128))) (node (node (node (lf 42334217674763) (lf 1144052852273938467) (lf 42334217674763) (lf 42334217674763)) (node (lf 7583703081) (lf 9150548940839411433544) (lf 7583703081) (lf 7583703081)) (node (lf 14564384981) (lf 9002686724887965515788) (lf 14564384981) (lf 14564384981)) (lf 9445872510601273245884)) (node (node (lf 47832447000599) (lf 8043492070646436053020) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 747686058225090572) (lf 12416639157) (lf 12416639157)) (node (lf 1810649) (lf 91268994875406) (lf 1810649) (lf 1810649)) (lf 3359007)) (node (node (lf 990895282853224602) (lf 7379517371482252951582) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788214909369626001440) (lf 1157559255659610148) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 13429788191944845393964) (lf 90170288537626) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3539297)) (node (node (lf 1035927981128999046) (lf 1117009267364134956) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15906513101) (lf 9076428662987640897544) (lf 15906513101) (lf 15906513101)) (node (lf 135805995245751) (lf 1107976775717503014) (lf 135805995245751) (lf 135805995245751)) (lf 810731499300347928)))) (node (node (node (node (lf 90169349832837) (lf 1116979577059827742) (lf 90169349832837) (lf 90169349832837)) (node (lf 101716168319113) (lf 9372080992216517935150) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448525) (lf 738665109035188232) (lf 14027448525) (lf 14027448525)) (node (lf 136905641238745) (lf 1062958370958917682) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 17043571204107) (lf 7379517363785671557136) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987412517) (lf 1117024663211278448) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810525) (lf 1044912086343630860) (lf 1810525) (lf 1810525)) (lf 3187075)) (node (node (lf 1253401) (lf 6863008536317934354460) (lf 1253401) (lf 1253401)) (node (lf 16845856923) (lf 10805690382) (lf 16845856923) (lf 16845856923)) (node (lf 15906676901) (lf 9003074035555431710734) (lf 15906676901) (lf 15906676901)) (lf 3359023)) (node (node (lf 270365) (lf 963886879093735454) (lf 270365) (lf 270365)) (node (lf 2654280) (lf 1318962) (lf 2654280) (lf 2654280)) (node (lf 1153054011597586640) (lf 9224263834251578359834) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3178869))) (node (node (node (lf 1188972293469110281) (lf 981880382318559267) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 90673421238059478307602444) (lf 1117009268035223606) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 134155184308437) (lf 108860778528776) (lf 134155184308437) (lf 134155184308437)) (node (lf 67627146502203) (lf 8707908146763358076998) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 927837190414786694) (lf 6862900447727854010392) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 30239992635415) (lf 9372063014101892137072) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 9003074034455920082956) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 32437539397643) (lf 8043699236229295472668) (lf 32437539397643) (lf 32437539397643)) (node (lf 12685058221) (lf 17248206870) (lf 12685058221) (lf 12685058221)) (node (lf 1621357445551554600) (lf 90170020102166) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506497)) (node (node (lf 99517413531813) (lf 9150404808059149271080) (lf 99517413531813) (lf 99517413531813)) (node (lf 963883583378350214) (lf 17248878696) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 134706483601589) (lf 9076545771971115532324) (lf 134706483601589) (lf 134706483601589)) (lf 3244411))) (node (node (node (lf 7379454313395251101828) (lf 1144026463994478627) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819226791) (lf 8855419042361449857082) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568621101254) (lf 6051171644292049518604) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 114852675792889672658419804) (lf 9224435013918372233320) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7674638256168252850312) (lf 9372026936926361485336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107989974287310998) (lf 1157552656710696968) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 778333) (lf 84671925010446) (lf 778333) (lf 778333)) (lf 3293461)) (node (node (lf 120409073868947) (lf 6862963501421172195358) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 1157560354500165658) (lf 12819325103) (lf 12819325103)) (node (lf 8255283307) (lf 127553416003606) (lf 8255283307) (lf 8255283307)) (lf 3227987)) (node (node (lf 1324083581899038754) (lf 8855401018067335692328) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1044949476249747592) (lf 16778535034) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66528440148023) (lf 9003074047650059616292) (lf 66528440148023) (lf 66528440148023)) (lf 774698303698001936))) (node (node (node (lf 42334217805837) (lf 7895891089861657165840) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702673) (lf 9372062992111659581512) (lf 11879702673) (lf 11879702673)) (node (lf 14564368585) (lf 7305604284502109274124) (lf 14564368585) (lf 14564368585)) (lf 14093889002893308837950)) (node (node (lf 1252047979033067543) (lf 9371657643955939688476) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622761) (lf 1044923633632083980) (lf 12416622761) (lf 12416622761)) (node (lf 1777873) (lf 1044913185855258638) (lf 1777873) (lf 1777873)) (lf 3260709)) (node (node (lf 34636696870935) (lf 7527109338470707314718) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564833) (lf 1157533967026012198) (lf 1564833) (lf 1564833)) (node (lf 132507057627309) (lf 747682203894595610) (lf 132507057627309) (lf 132507057627309)) (lf 3260771)) (node (node (lf 57727112241189) (lf 9372026947921477763116) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906480269) (lf 639585917232857096) (lf 15906480269) (lf 15906480269)) (node (lf 9372063017957968363734) (lf 108862791794726) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1134990677302861848)))) (node (node (node (node (lf 13355786375) (lf 810742494416699427) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123428) (lf 954873084245508148) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027432137) (lf 9076536749378697986056) (lf 14027432137) (lf 14027432137)) (node (lf 9445854497302006923448) (lf 1126008766681628722) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 43433863553039) (lf 954873081829589008) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025317) (lf 1144052858045317244) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369933) (lf 1107962482066341900) (lf 8389369933) (lf 8389369933)) (lf 3260675)) (node (node (lf 101715094462601) (lf 7379535384781250838556) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124077) (lf 1125988427059118094) (lf 4094124077) (lf 4094124077)) (node (lf 15638257863) (lf 135249460641806) (lf 15638257863) (lf 15638257863)) (lf 3309875)) (node (node (lf 1319069) (lf 9150566932148176764958) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 135250735710258) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445818463007429755056) (lf 9224416956638909235226) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3211639))) (node (node (node (lf 92918464454791) (lf 1144009971319816227) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992677) (lf 9298122883533751631926) (lf 12684992677) (lf 12684992677)) (node (lf 1761367) (lf 9003056017858387312648) (lf 1761367) (lf 1761367)) (node (lf 139105067032763) (lf 129755660517446) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 9346855575561) (lf 954855490180153368) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 88520082333708) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523604055) (lf 135249326424076) (lf 8523604055) (lf 8523604055)) (lf 3244301)) (node (node (lf 50029859659787) (lf 1080980469271363612) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091053) (lf 738678859909857306) (lf 16980091053) (lf 16980091053)) (node (lf 128108608430249) (lf 91269531746326) (lf 128108608430249) (lf 128108608430249)) (lf 3195205)) (node (node (lf 125906229469349) (lf 7600959370658021179432) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 1126027460996972648) (lf 1646665) (lf 1646665)) (node (lf 139104664461525) (lf 11006263332) (lf 139104664461525) (lf 139104664461525)) (lf 3441021))) (node (node (node (lf 1006739467) (lf 117661971955747) (lf 1006739467) (lf 1006739467)) (node (lf 855780697969049742) (lf 9298239979323086733370) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 9076798002144061472918) (lf 8559928838321111941132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792886373586534460) (lf 9076897090125446414440) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3557007385) (lf 6641539521041959993372) (lf 3557007385) (lf 3557007385)) (node (lf 3825655861) (lf 1098966828892192776) (lf 3825655861) (lf 3825655861)) (node (lf 1056857) (lf 8560027918612425900046) (lf 1056857) (lf 1056857)) (lf 3293463)) (node (node (lf 981886983818403986) (lf 8043564129339985739806) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819226783) (lf 1157516374705487908) (lf 12819226783) (lf 12819226783)) (node (lf 62129722712109) (lf 9076861016248450646038) (lf 62129722712109) (lf 62129722712109)) (lf 3490139)) (node (node (lf 96218610196615) (lf 9371927866530652176424) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698537165) (lf 1126035157578367094) (lf 14698537165) (lf 14698537165)) (node (lf 140204444672243) (lf 135250937036836) (lf 140204444672243) (lf 140204444672243)) (lf 900799095143424016))) (node (node (node (lf 112709673787525) (lf 8043483056850111528976) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686381) (lf 1144030867275890764) (lf 16174686381) (lf 16174686381)) (node (lf 14564270233) (lf 7305649320498383061004) (lf 14564270233) (lf 14564270233)) (lf 1153061709118423230)) (node (node (lf 118208171548823) (lf 8043537106642709839900) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622825) (lf 1157559254048997388) (lf 16711622825) (lf 16711622825)) (node (lf 1712289) (lf 1107963581577969678) (lf 1712289) (lf 1712289)) (lf 3211559)) (node (node (lf 86441664234464075638292494) (lf 8855274911780210950174) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548449) (lf 1157554857747251238) (lf 1548449) (lf 1548449)) (node (lf 139104127393965) (lf 9076545766473557393434) (lf 139104127393965) (lf 139104127393965)) (lf 3211625)) (node (node (lf 89464347826477860678582280) (lf 7600959373956556062766) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027448463) (lf 78074452492296) (lf 14027448463) (lf 14027448463)) (node (lf 9372063017957162926262) (lf 8707908129171172032550) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 900805692213190684))))) (node (node (node (node (node (lf 1106053) (lf 783713199668355102) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 7896134300734210031662) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465169) (lf 9002686722688942260232) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950812216) (lf 134151559610406) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 774704907479523460) (lf 7895918111459421437968) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11289668611578937106466) (lf 9150548944137946316878) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 12765696389844770185242) (lf 7305658327697637818380) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 1056889)) (node (node (lf 118209782145159) (lf 9371720694350722990108) (lf 118209782145159) (lf 118209782145159)) (node (lf 67624193450011) (lf 738678859104550926) (lf 67624193450011) (lf 67624193450011)) (node (lf 1990885) (lf 9002902898769591320590) (lf 1990885) (lf 1990885)) (lf 3457321)) (node (node (lf 105014031999119) (lf 7896107270340352737310) (lf 105014031999119) (lf 105014031999119)) (node (lf 1450145) (lf 1157560355305472038) (lf 1450145) (lf 1450145)) (node (lf 1135037413527748780) (lf 10335174682) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3375473))) (node (node (node (lf 13355901063) (lf 1080958476085461027) (lf 13355901063) (lf 13355901063)) (node (lf 1425580) (lf 1135023666410520628) (lf 1425580) (lf 1425580)) (node (lf 16174948497) (lf 1062924286098292744) (lf 16174948497) (lf 16174948497)) (node (lf 69827377979451) (lf 15838576690) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 96216999387271) (lf 9150512881256066826256) (lf 96216999387271) (lf 96216999387271)) (node (lf 134152768102564) (lf 9298276023513268551766) (lf 134152768102564) (lf 134152768102564)) (node (lf 16980353243) (lf 9002902897670079692812) (lf 16980353243) (lf 16980353243)) (lf 3350935)) (node (node (lf 972865490711134344) (lf 8855274910680699322396) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094009373) (lf 88520752775190) (lf 4094009373) (lf 4094009373)) (node (lf 1108013067185733798) (lf 6125012669280108625942) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3359035)) (node (node (lf 417827) (lf 8855220874082240544808) (lf 417827) (lf 417827)) (node (lf 127007486189767) (lf 13288874054) (lf 127007486189767) (lf 127007486189767)) (node (lf 2007157) (lf 135250265948186) (lf 2007157) (lf 2007157)) (lf 3424633))) (node (node (node (lf 110512261111941) (lf 1080963973643681827) (lf 110512261111941) (lf 110512261111941)) (node (lf 15906218125) (lf 9371864826031473524794) (lf 15906218125) (lf 15906218125)) (node (lf 7986667543) (lf 9224434961141814099976) (lf 7986667543) (lf 7986667543)) (node (lf 1144052860663316666) (lf 135253218738246) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 82209907429036952849072136) (lf 7896026202248525037592) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669463) (lf 725162012505718792) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114587355) (lf 675618012786769934) (lf 17114587355) (lf 17114587355)) (lf 3440913)) (node (node (lf 10404369013426501148682) (lf 9298140883638609985564) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341883) (lf 891801247240732698) (lf 8523341883) (lf 8523341883)) (node (lf 136904835670185) (lf 1098960780235522070) (lf 136904835670185) (lf 136904835670185)) (lf 3211591)) (node (node (lf 1026919682631073957) (lf 9371846801737359360040) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7047028745) (lf 1157559260491448428) (lf 7047028745) (lf 7047028745)) (node (lf 9298276040563618382004) (lf 9002902910864219226148) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3383707))) (node (node (node (lf 42332338626571) (lf 1117024657037197347) (lf 42332338626571) (lf 42332338626571)) (node (lf 3288702993) (lf 8855365006862502707272) (lf 3288702993) (lf 3288702993)) (node (lf 8120901705) (lf 9224011624975863758860) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345131196) (lf 135256305746036) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237015) (lf 7600770212876601507868) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 725164211797442572) (lf 3825541145) (lf 3825541145)) (node (lf 1827025) (lf 9224110705267177717774) (lf 1827025) (lf 1827025)) (lf 3244315)) (node (node (lf 6241361947) (lf 7896017198347805163550) (lf 6241361947) (lf 6241361947)) (node (lf 516153) (lf 1157554857613033508) (lf 516153) (lf 516153)) (node (lf 68727060930605) (lf 6125057707475405668378) (lf 68727060930605) (lf 68727060930605)) (lf 3473761)) (node (node (lf 819750800968704134) (lf 954875282731925548) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1679437) (lf 8559919828922833928200) (lf 1679437) (lf 1679437)) (node (lf 136905775440055) (lf 1062940778772709414) (lf 136905775440055) (lf 136905775440055)) (lf 1116971880478433296)))) (node (node (node (node (lf 9463472261) (lf 927828389891694622) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 9150548926545760272430) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965257) (lf 84671522357256) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554777) (lf 9224471006431507546150) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 918828892453707908) (lf 7379481334988652527632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 1117010369560117334) (lf 1482805) (lf 1482805)) (node (lf 14967070875) (lf 9002758782482003574796) (lf 14967070875) (lf 14967070875)) (lf 2105593)) (node (node (lf 7896026202252887867526) (lf 7379508363183486566428) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16845873339) (lf 1044923633766301710) (lf 16845873339) (lf 16845873339)) (node (lf 16443580645) (lf 127552879132686) (lf 16443580645) (lf 16443580645)) (lf 3457325)) (node (node (lf 8191210140627843072142) (lf 7896134291938117009438) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 21743894600) (lf 141302814277682) (lf 21743894600) (lf 21743894600)) (node (lf 111225898279994892218925104) (lf 8707755000186771390490) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 819750793317302307) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 8855337975369133785142) (lf 59926403915789) (lf 59926403915789)) (node (lf 22683533398) (lf 1125974681821003784) (lf 22683533398) (lf 22683533398)) (node (lf 69827243630683) (lf 16778215474) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 113811198828687) (lf 8043483061248158040088) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424767508531) (lf 9298276025712291807322) (lf 65424767508531) (lf 65424767508531)) (node (lf 16980353229) (lf 127552744914956) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 1269787) (lf 7527172387765978988572) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 1062938032812687382) (lf 12685107373) (lf 12685107373)) (node (lf 62129453998121) (lf 738672805616582678) (lf 62129453998121) (lf 62129453998121)) (lf 3408193)) (node (node (lf 1315075283132653602) (lf 7379517376979811090472) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 127008023109831) (lf 1157560357452955718) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905641320629) (lf 8560036937906308562980) (lf 136905641320629) (lf 136905641320629)) (lf 3539321))) (node (node (node (lf 110512261243017) (lf 927853678659469347) (lf 110512261243017) (lf 110512261243017)) (node (lf 1360121175547961382) (lf 8043744288718243676218) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 135804250415255) (lf 9076897037348888281096) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732084845) (lf 9224480031222948347974) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 114908697059465) (lf 954875281389748248) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968320663) (lf 88519813251080) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587343) (lf 6125012664882062114830) (lf 17114587343) (lf 17114587343)) (lf 3178773)) (node (node (lf 102815008776339) (lf 6862945487022662680606) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228243487) (lf 10805788698) (lf 4228243487) (lf 4228243487)) (node (lf 9150634525732254580904) (lf 9002902903167637831702) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490125)) (node (node (lf 1368103) (lf 9150512894450206359592) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 16375881844) (lf 128107668906121) (lf 128107668906121)) (node (lf 2023543) (lf 9003056033251550101540) (lf 2023543) (lf 2023543)) (lf 702640709056036880))) (node (node (node (lf 24740957921293) (lf 5756068777307456864272) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703057) (lf 9298122893429356281928) (lf 7583703057) (lf 7583703057)) (node (lf 14564384969) (lf 9076473701182937939980) (lf 14564384969) (lf 14564384969)) (lf 14093889002893577470014)) (node (node (lf 47832447049751) (lf 8855148809891132719132) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 1157516373094875148) (lf 12416639145) (lf 12416639145)) (node (lf 1810641) (lf 9002758783581515202574) (lf 1810641) (lf 1810641)) (lf 3490079)) (node (node (lf 8117414157133615939724) (lf 7896026205547059920926) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564861) (lf 91270270042150) (lf 1564861) (lf 1564861)) (node (lf 139104396091621) (lf 9002749782979330211866) (lf 139104396091621) (lf 139104396091621)) (lf 3162467)) (node (node (lf 1035927981531652230) (lf 1135023665873649708) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027432077) (lf 9224002615577585745928) (lf 14027432077) (lf 14027432077)) (node (lf 140204310323415) (lf 1125991174495420454) (lf 140204310323415) (lf 140204310323415)) (lf 900803493189935128)))) (node (node (node (node (lf 9597689991) (lf 1134993975837745182) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 954863188640710708) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448521) (lf 7305649318299359805448) (lf 14027448521) (lf 14027448521)) (node (lf 136905641107641) (lf 13288128562) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 25839664226315) (lf 8043618164838932889616) (lf 25839664226315) (lf 25839664226315)) (node (lf 7852171315) (lf 1135039061720793200) (lf 7852171315) (lf 7852171315)) (node (lf 6241869901) (lf 1062926485121548300) (lf 6241869901) (lf 6241869901)) (lf 3195139)) (node (node (lf 1677910025) (lf 7379517370382741323804) (lf 1677910025) (lf 1677910025)) (node (lf 1126004373065261210) (lf 17248141326) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16443547813) (lf 9076861011850404134926) (lf 16443547813) (lf 16443547813)) (lf 3162419)) (node (node (lf 270361) (lf 981901277603250206) (lf 270361) (lf 270361)) (node (lf 2654284) (lf 2105394) (lf 2654284) (lf 2654284)) (node (lf 1153054011597586608) (lf 8707908122574102265882) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3277173))) (node (node (node (lf 1188989885655154697) (lf 1080959575597105187) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 11879686309) (lf 1144030865799495734) (lf 11879686309) (lf 11879686309)) (node (lf 16376332501) (lf 9002902895471056437256) (lf 16376332501) (lf 16376332501)) (node (lf 13946306040904549089338) (lf 127556637229126) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 927837191354318991) (lf 7379409281792660979736) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65424633258023) (lf 9372081028500401651824) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376087639) (lf 9076861010750892507148) (lf 6376087639) (lf 6376087639)) (lf 3211529)) (node (node (lf 50029725442059) (lf 9371864809538799108124) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685058205) (lf 1107974029086474262) (lf 12685058205) (lf 12685058205)) (node (lf 1621361843598065704) (lf 9002749780780306956310) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3522881)) (node (node (lf 95119098552453) (lf 8043618178033072422952) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035941177416278150) (lf 1157559260223012968) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 139104933028053) (lf 891802890870865956) (lf 139104933028053) (lf 139104933028053)) (lf 3375485))) (node (node (node (lf 7379454317793297612932) (lf 963883575726948387) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745419407) (lf 9150566947541339553850) (lf 11745419407) (lf 11745419407)) (node (lf 999917878962077846) (lf 6124958620587021942796) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 114852675792889672658419772) (lf 134155988795496) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7674638256168252833928) (lf 9372080980121890029592) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107986675685179542) (lf 1157554855733985288) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778329) (lf 6125057700878335901710) (lf 778329) (lf 778329)) (lf 3326229)) (node (node (lf 837756402579759250) (lf 8043555122140730982430) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325087) (lf 1125988427864424474) (lf 12819325087) (lf 12819325087)) (node (lf 1941613) (lf 9076843001849941131286) (lf 1941613) (lf 1941613)) (lf 3277139)) (node (node (lf 1324087979945549858) (lf 9150548923247225389096) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1044953874296258696) (lf 17249026170) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 69826975031351) (lf 9076861023945032040484) (lf 69826975031351) (lf 69826975031351)) (lf 783705503086960656))) (node (node (node (lf 9887797121270329483274) (lf 5829873768000938803216) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686383) (lf 9372081006510169096264) (lf 16174686383) (lf 16174686383)) (node (lf 16711885013) (lf 8707556834106585333772) (lf 16711885013) (lf 16711885013)) (lf 140204578889919)) (node (node (lf 1252047979033116695) (lf 6862945485923151052828) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622745) (lf 1157554856002420748) (lf 12416622745) (lf 12416622745)) (node (lf 2105561) (lf 1062927584633176078) (lf 2105561) (lf 2105561)) (lf 3309861)) (node (node (lf 34636696870927) (lf 954865386187603998) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 1044926383820439590) (lf 2105535) (lf 2105535)) (node (lf 139104127590605) (lf 7305658335394219212826) (lf 139104127590605) (lf 139104127590605)) (lf 3309923)) (node (node (lf 57727112241161) (lf 9372080991117006307372) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472298815628) (lf 7305550239107557474312) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 9372063017957968363702) (lf 9002902911963730853926) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 711654505380560924)))) (node (node (node (node (lf 10134610055) (lf 819749693805658147) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034123400) (lf 954875283268796468) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16174948557) (lf 8560036922513145774088) (lf 16174948557) (lf 16174948557)) (node (lf 9445854496202495295672) (lf 1062977062656868402) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 25840603750411) (lf 8043681215233716191248) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859460773) (lf 9298140915524447191126) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241755165) (lf 1125976880844259340) (lf 6241755165) (lf 6241755165)) (lf 3285391)) (node (node (lf 119307280507017) (lf 7527109337371195686940) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124061) (lf 725164212468531222) (lf 4094124061) (lf 4094124061)) (node (lf 15638257831) (lf 137448483930126) (lf 15638257831) (lf 15638257831)) (lf 3326259)) (node (node (lf 1319065) (lf 9298140884738121613342) (lf 1319065) (lf 1319065)) (node (lf 179225630408775) (lf 141303753916466) (lf 179225630408775) (lf 179225630408775)) (node (lf 16577896691) (lf 129752707727386) (lf 16577896691) (lf 16577896691)) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 819754091852234787) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611185293) (lf 9150666024534118629430) (lf 11611185293) (lf 11611185293)) (node (lf 6376054855) (lf 9076842994153359736840) (lf 6376054855) (lf 6376054855)) (node (lf 140204578660539) (lf 9003074066341757288518) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 26939175837705) (lf 6715425574329711493144) (lf 26939175837705) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 141303082745889) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6376054815) (lf 137448349712396) (lf 6376054815) (lf 6376054815)) (lf 3293453)) (node (node (lf 50031738740763) (lf 1117009266290393116) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 747686059164614682) (lf 1564735) (lf 1564735)) (node (lf 128108474212521) (lf 9224119716864478986262) (lf 128108474212521) (lf 128108474212521)) (lf 3260741)) (node (node (lf 125905424130181) (lf 954873083440201768) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436416071) (lf 1157562558757945448) (lf 5436416071) (lf 5436416071)) (node (lf 139104664461493) (lf 1125990074983792676) (lf 139104664461493) (lf 139104664461493)) (lf 3473789))) (node (node (node (lf 1812045835) (lf 131955623329827) (lf 1812045835) (lf 1812045835)) (node (lf 3288719401) (lf 9298276008120105762874) (lf 3288719401) (lf 3288719401)) (node (lf 1108007568553853078) (lf 8707502790911056789516) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067245805) (lf 9224471042715391262824) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 151736094523416) (lf 6715326497336932417564) (lf 151736094523416) (lf 151736094523416)) (node (lf 3825655833) (lf 1107974028146950152) (lf 3825655833) (lf 3825655833)) (node (lf 729121) (lf 8707601871202370748430) (lf 729121) (lf 729121)) (lf 3326231)) (node (node (lf 981886983952621714) (lf 6715425577628246376478) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325167) (lf 90170758414372) (lf 17114325167) (lf 17114325167)) (node (lf 68726792478797) (lf 134150485868566) (lf 68726792478797) (lf 68726792478797)) (lf 3318163)) (node (node (lf 127005338443943) (lf 9372026945722454507560) (lf 127005338443943) (lf 127005338443943)) (node (lf 14631420108) (lf 5239505895649074839560) (lf 14631420108) (lf 14631420108)) (node (lf 136905775538359) (lf 137449960325156) (lf 136905775538359) (lf 136905775538359)) (lf 927820693310300176))) (node (node (node (lf 95118293082253) (lf 9371648630159615164432) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879653521) (lf 9372026965513663807564) (lf 11879653521) (lf 11879653521)) (node (lf 16711884953) (lf 8560027917512914272268) (lf 16711884953) (lf 16711884953)) (lf 1153061708849987774)) (node (node (lf 118209782161559) (lf 9371702679952213475356) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 1107974028415385612) (lf 16711622809) (lf 16711622809)) (node (lf 9445732885817342951584) (lf 1125977980355887118) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3260711)) (node (node (lf 86441664369572614550798358) (lf 9150422816960100646942) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 11141390374) (lf 2105533) (lf 2105533)) (node (lf 1135039063399366860) (lf 9224119719063502241818) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3309929)) (node (node (lf 89464347826477860678565896) (lf 7896107279136445759534) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14966972615) (lf 9076437670186895654920) (lf 14966972615) (lf 14966972615)) (node (lf 9372058511608756486326) (lf 9003056034351061729318) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 981870486713819164))))) (node (node (node (node (node (lf 1204357) (lf 810734797835231262) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 8855364992568851546158) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436448841) (lf 9076473698983914684424) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445145505848) (lf 135251071254566) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 918820095555379332) (lf 8043492064049366286352) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1378131176279400482) (lf 9298122896727891165262) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16846135515) (lf 8560036924712169029644) (lf 16846135515) (lf 16846135515)) (lf 1056881)) (node (node (lf 6715326495144419672198) (lf 6862972507520915324956) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 67623924949019) (lf 747686058359308302) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990887) (lf 9076689875064563744782) (lf 1990887) (lf 1990887)) (lf 3522857)) (node (node (lf 122606218043535) (lf 8043681222930297585694) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105521) (lf 1157562554328760358) (lf 2105521) (lf 2105521)) (node (lf 62129722695729) (lf 1098962979258777626) (lf 62129722695729) (lf 62129722695729)) (lf 3408241))) (node (node (node (lf 13356032135) (lf 1135001672419213347) (lf 13356032135) (lf 13356032135)) (node (lf 1523884) (lf 1144030865665278004) (lf 1523884) (lf 1523884)) (node (lf 22683533398) (lf 9127215112) (lf 22683533398) (lf 22683533398)) (node (lf 68727732002907) (lf 1099008059235991602) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 113809185431687) (lf 5829873772398985314328) (lf 113809185431687) (lf 113809185431687)) (node (lf 134153036538020) (lf 9372062999808240975958) (lf 134153036538020) (lf 134153036538020)) (node (lf 14832853149) (lf 9076689873965052117004) (lf 14832853149) (lf 14832853149)) (lf 3416479)) (node (node (lf 972878685320454294) (lf 9150422815860589019164) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107757) (lf 141297310908438) (lf 8389107757) (lf 8389107757)) (node (lf 1908841) (lf 9002704744784033169430) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 1351717) (lf 9150368779262130241576) (lf 1351717) (lf 1351717)) (node (lf 113812943986823) (lf 17248600134) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727597867061) (lf 9076897047244492931098) (lf 68727597867061) (lf 68727597867061)) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 1116992771199516707) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739076749) (lf 8043708259921224646714) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 134149546344456) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135045111048782010) (lf 137452242026566) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 82209907429036952849055752) (lf 8043618169236979400728) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 105015642742935) (lf 725164211529007112) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070879) (lf 7305586271203111387150) (lf 14967070879) (lf 14967070879)) (lf 3457297)) (node (node (lf 102814874558611) (lf 9371927859933582409756) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309039) (lf 1157552657918656538) (lf 4228309039) (lf 4228309039)) (node (lf 9150666052579048063176) (lf 1107967979624480790) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293511)) (node (node (lf 1026915284316102788) (lf 9371864816135868874792) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128107668906183) (lf 1108015261510713452) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150688575524852891828) (lf 9076689887159191650340) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3506559))) (node (node (node (lf 24740957888523) (lf 1135039055815114787) (lf 24740957888523) (lf 24740957888523)) (node (lf 7583703085) (lf 9150512912042392404040) (lf 7583703085) (lf 7583703085)) (node (lf 5973286937) (lf 6051207673089068548108) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 137455329034356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30238650343447) (lf 954849992890368028) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639529) (lf 738678858970333196) (lf 8120639529) (lf 8120639529)) (node (lf 2105567) (lf 8560036925811680657422) (lf 2105567) (lf 2105567)) (lf 3277083)) (node (node (lf 85837127663781805736280076) (lf 8043591150937750011934) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516145) (lf 11007172644) (lf 516145) (lf 516145)) (node (lf 62129722466349) (lf 738675004639838234) (lf 62129722466349) (lf 62129722466349)) (lf 3490145)) (node (node (lf 1035927981531660455) (lf 9371864818334892130348) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7315496973) (lf 76974940848136) (lf 7315496973) (lf 7315496973)) (node (lf 136905775308983) (lf 11140481062) (lf 136905775308983) (lf 136905775308983)) (lf 1134986279256350736)))) (node (node (node (node (lf 11074084997) (lf 963857187447529502) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 9150666020136072118318) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436416017) (lf 9002704737087451774984) (lf 5436416017) (lf 5436416017)) (node (lf 136905775554745) (lf 9224480013630762303526) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7527046286980976582788) (lf 7895990169053459496976) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4094074931) (lf 1135024768069632086) (lf 4094074931) (lf 4094074931)) (node (lf 16846119067) (lf 9076545758776975998988) (lf 16846119067) (lf 16846119067)) (lf 2105585)) (node (node (lf 7896026205551489900678) (lf 954862087518453788) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819325083) (lf 1062938032275816462) (lf 12819325083) (lf 12819325083)) (node (lf 15638241445) (lf 9076842997451894620174) (lf 15638241445) (lf 15638241445)) (lf 3506477)) (node (node (lf 1318945) (lf 8855364983772758523934) (lf 1318945) (lf 1318945)) (node (lf 21743894600) (lf 129753177489458) (lf 21743894600) (lf 21743894600)) (node (lf 132507057856721) (lf 108861986488346) (lf 132507057856721) (lf 132507057856721)) (lf 3506545))) (node (node (node (lf 40134926016521) (lf 927837185984806947) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068316686594672459788) (lf 9150485880549023481910) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 134155184308437) (lf 8560181037701221892104) (lf 134155184308437) (lf 134155184308437)) (node (lf 69827243630651) (lf 1108019656671526962) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 783713206245908614) (lf 6198817661073102192664) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 34638307680295) (lf 9372063002007264231514) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832738461) (lf 9076842996352382992396) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 32437673631771) (lf 8043681221830785957916) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 1157554856673509398) (lf 12685107357) (lf 12685107357)) (node (lf 66527500509225) (lf 7305649325995941199894) (lf 66527500509225) (lf 66527500509225)) (lf 3440961)) (node (node (lf 1315079681179164706) (lf 7896026211044618059816) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 127007486173319) (lf 1126008769299300422) (lf 127007486173319) (lf 127007486173319)) (node (lf 139104664576213) (lf 91270471270436) (lf 139104664576213) (lf 139104664576213)) (lf 3187075))) (node (node (node (lf 6198790635083801870468) (lf 1080976068271767587) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702695) (lf 9298122885732774887482) (lf 11879702695) (lf 11879702695)) (node (lf 135804653068487) (lf 9224479997138087886856) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329366109) (lf 129757942218856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6493974569610265067656) (lf 9371864807339775852568) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 855785096552431766) (lf 891801246032773128) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14966972575) (lf 693632411296284686) (lf 14966972575) (lf 14966972575)) (lf 3227925)) (node (node (lf 120407194820755) (lf 7379454321087469649950) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341855) (lf 17248239642) (lf 8523341855) (lf 8523341855)) (node (lf 9150666052579047833768) (lf 9076689879462610255894) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162451)) (node (node (lf 30239724216359) (lf 1117009267095699496) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874766045382) (lf 17248977012) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 69827109511255) (lf 9076843009546522525732) (lf 69827109511255) (lf 69827109511255)) (lf 711647908310794256))) (node (node (node (lf 42333143965709) (lf 7379382255796850196496) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 9371909869724328706120) (lf 11879702701) (lf 11879702701)) (node (lf 16711885015) (lf 6125012663782550487052) (lf 16711885015) (lf 16711885015)) (lf 115457138711704186634616894)) (node (node (lf 1252030385236410391) (lf 9150296715071022415900) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639129) (lf 88520081686540) (lf 12416639129) (lf 12416639129)) (node (lf 2105565) (lf 9076545759876487626766) (lf 2105565) (lf 2105565)) (lf 3178789)) (node (node (lf 990895282853224588) (lf 8043600158137004769310) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564857) (lf 141298384650278) (lf 1564857) (lf 1564857)) (node (lf 139104396091597) (lf 9076536759274302636058) (lf 139104396091597) (lf 139104396091597)) (lf 3195235)) (node (node (lf 1384489) (lf 1144030865128407084) (lf 1384489) (lf 1384489)) (node (lf 15906611405) (lf 5534662808028219293704) (lf 15906611405) (lf 15906611405)) (node (lf 140204310323383) (lf 8560181054193896308774) (lf 140204310323383) (lf 140204310323383)) (lf 1080947480969109528)))) (node (node (node (node (lf 10134560903) (lf 783718697226534947) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 7896026217641687826484) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948559) (lf 90169080578056) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302812360888) (lf 1098987168514752562) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 25840603766799) (lf 7527172381168909221904) (lf 25840603766799) (lf 25840603766799)) (node (lf 7852171301) (lf 1144046260975550576) (lf 7852171301) (lf 7852171301)) (node (lf 8389369947) (lf 9395650572) (lf 8389369947) (lf 8389369947)) (lf 3219847)) (node (node (lf 3825410071) (lf 7896026204447548293148) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 1098966829294845966) (lf 1548349) (lf 1548349)) (node (lf 1099008067021611172) (lf 9224434964440348983310) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3195187)) (node (node (lf 270353) (lf 8043744273325080887326) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 134151224066098) (lf 1630279) (lf 1630279)) (node (lf 1153054011597390000) (lf 127553684439066) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3309941))) (node (node (node (lf 1188989886728896521) (lf 1116988373152940067) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686285) (lf 8855401025763917086774) (lf 11879686285) (lf 11879686285)) (node (lf 16376365269) (lf 9076689871766028861448) (lf 16376365269) (lf 16376365269)) (node (lf 140204713140467) (lf 9003056051943247773766) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 927837191354310790) (lf 8043492068447412797464) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 65424633258007) (lf 9372081032898448162936) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523604059) (lf 9224434963340837355532) (lf 8523604059) (lf 8523604059)) (lf 3293449)) (node (node (lf 50031738724379) (lf 963886878959517724) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 1157560354231730198) (lf 16980091061) (lf 16980091061)) (node (lf 136905372803303) (lf 9076536757075279380502) (lf 136905372803303) (lf 136905372803303)) (lf 3547567)) (node (node (lf 125905692598437) (lf 9297996775047603634216) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575462789254) (lf 1108013062487457896) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104933028021) (lf 1044925280483164196) (lf 139104933028021) (lf 139104933028021)) (lf 3391869))) (node (node (node (lf 7379454317793767399558) (lf 1080977167783411747) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819226767) (lf 9298140900131284402234) (lf 12819226767) (lf 12819226767)) (node (lf 1108007568621101206) (lf 639588116256112652) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 114852675792889672658288700) (lf 135255500439656) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10403111059) (lf 6198817663272125448220) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 10805641224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761945) (lf 738668407570071566) (lf 761945) (lf 761945)) (lf 3211543)) (node (node (lf 981871590655615122) (lf 7379481342685233922078) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325179) (lf 1157562553523453978) (lf 17114325179) (lf 17114325179)) (node (lf 68727060930667) (lf 9224416954439885979670) (lf 68727060930667) (lf 68727060930667)) (lf 3293523)) (node (node (lf 1324087980348203042) (lf 9298122875837170237480) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8560262142083443769480) (lf 1157560360539963508) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1684412239320891446) (lf 9224434976534976888868) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 810727101253836816))) (node (node (node (lf 9887797121271134789642) (lf 6862891436130552741904) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11879686313) (lf 1117009269511618636) (lf 11879686313) (lf 11879686313)) (node (lf 14564368537) (lf 84671790792716) (lf 14564368537) (lf 14564368537)) (lf 1153061709118619838)) (node (node (lf 87421443301523) (lf 7379454319987958022172) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622837) (lf 10805673996) (lf 16711622837) (lf 16711622837)) (node (lf 1777825) (lf 9529868302) (lf 1777825) (lf 1777825)) (lf 3326245)) (node (node (lf 52228882915343) (lf 7896044219945569435678) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 1157552658723962918) (lf 1548473) (lf 1548473)) (node (lf 139104127590573) (lf 8560036932408750424090) (lf 139104127590573) (lf 139104127590573)) (lf 3342691)) (node (node (lf 57727112224777) (lf 7379508373079091216430) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 8559928836122088685576) (lf 1695823) (lf 1695823)) (node (lf 9372063017957968232630) (lf 9076689888258703278118) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 774704900767768604)))) (node (node (node (node (lf 11208351879) (lf 918828887084204067) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 9371864822732938641460) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027432081) (lf 91268592222216) (lf 14027432081) (lf 14027432081)) (node (lf 2056315) (lf 15570108466) (lf 2056315) (lf 2056315))) (node (node (lf 43433863667727) (lf 9371864802941729341456) (lf 43433863667727) (lf 43433863667727)) (node (lf 103366442524836) (lf 9371927891819419615318) (lf 103366442524836) (lf 103366442524836)) (node (lf 8389369885) (lf 8560181039900245147660) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 119309428007063) (lf 954865386053386268) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389107771) (lf 738678859641421846) (lf 8389107771) (lf 8389107771)) (node (lf 16577781959) (lf 9076897040647423164430) (lf 16577781959) (lf 16577781959)) (lf 3391797)) (node (node (lf 1319057) (lf 9371927861033094037534) (lf 1319057) (lf 1319057)) (node (lf 179226167279687) (lf 137449758998578) (lf 179226167279687) (lf 179226167279687)) (node (lf 16846332147) (lf 9003074042152501477402) (lf 16846332147) (lf 16846332147)) (lf 3309943))) (node (node (node (lf 92918464454789) (lf 1080962874132037667) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906218149) (lf 9298276005921082507318) (lf 15906218149) (lf 15906218149)) (node (lf 6376054807) (lf 129751499767816) (lf 6376054807) (lf 6376054807)) (node (lf 138005018534075) (lf 9076861042636729712710) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 44533509398537) (lf 954862087250018328) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407855654) (lf 134151224172660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523603999) (lf 9076897039547911536652) (lf 8523603999) (lf 8523603999)) (lf 3326221)) (node (node (lf 50031738707979) (lf 1144030864054665244) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341815) (lf 1157516374034399258) (lf 4228341815) (lf 4228341815)) (node (lf 136905372803273) (lf 1044917583901769750) (lf 136905372803273) (lf 136905372803273)) (lf 3293509)) (node (node (lf 99517413499013) (lf 7896107275837910876200) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028807) (lf 15839010924) (lf 7047028807) (lf 7047028807)) (node (lf 139104664330421) (lf 8560181053094384680996) (lf 139104664330421) (lf 139104664330421)) (lf 3506557))) (node (node (node (lf 1812062219) (lf 139652204838947) (lf 1812062219) (lf 1812062219)) (node (lf 3288719377) (lf 9372062984415078187066) (lf 3288719377) (lf 3288719377)) (node (lf 5973401673) (lf 78074720927756) (lf 5973401673) (lf 5973401673)) (node (lf 139105067245789) (lf 134156257230956) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 18522275864) (lf 6862900449926877265948) (lf 18522275864) (lf 18522275864)) (node (lf 8120639543) (lf 1125988426656464904) (lf 8120639543) (lf 8120639543)) (node (lf 106390194915959185433296928) (lf 90169483231246) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424537)) (node (node (lf 1286173) (lf 6862999530218191224862) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 141298250432548) (lf 17114325151) (lf 17114325151)) (node (lf 68726792478765) (lf 135249997512726) (lf 68726792478765) (lf 68726792478765)) (lf 3375457)) (node (node (lf 127005875314855) (lf 9372080988917983051816) (lf 127005875314855) (lf 127005875314855)) (node (lf 1687756) (lf 6051162634893771505672) (lf 1687756) (lf 1687756)) (node (lf 140204444672231) (lf 9224471005331995918372) (lf 140204444672231) (lf 140204444672231)) (lf 116557896507408))) (node (node (node (lf 112711552868493) (lf 6198817656675055681552) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686377) (lf 9372062994310682837068) (lf 16174686377) (lf 16174686377)) (node (lf 1794139) (lf 90169349013516) (lf 1794139) (lf 1794139)) (lf 2105473)) (node (node (lf 100615985488019) (lf 6862963500321660567580) (lf 100615985488019) (lf 100615985488019)) (node (lf 9150418326558640242840) (lf 1125988426924900364) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 876579) (lf 8560181040999756775438) (lf 876579) (lf 876579)) (lf 3309863)) (node (node (lf 86441664369572614550798350) (lf 9297996769550045495326) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 17248337958) (lf 1515697) (lf 1515697)) (node (lf 1135039063399366828) (lf 891797393312727066) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3342697)) (node (node (lf 97318121824421) (lf 8855337970971087274030) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893165199) (lf 9224011622776840503304) (lf 13893165199) (lf 13893165199)) (node (lf 2039929) (lf 129753513033766) (lf 2039929) (lf 2039929)) (lf 1080949679992365084))))))
set_option maxRecDepth 524288 in
private def p28641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a043478a7d176215944f382870a2a07045da85a7143d0a1e7b186890d1e29f43458a811762155c429868d14fe16cc5da85a70c9a2ef474985a1171a2ee476a87190eaa0a1c7b3c5d308513a4e34586890c860c042808e93171916ce7b186890d1e29f43458a811762155c429868d171a16cc2e1828d1ecd3da63b685009ecf1a2c34485010ee61a7438c8755051210ac180862b0c862ef22d9c68b0d1a16cc7a7cf4f0b8929ee49a80db119e013409545b38d1216cc53d4f639ec63d9634484f509de10bc53d4f6180563d827b1c68f0d1614442be478b8d561e2a7b0c12b119d3d7e0068248811f057c115856500da023c57a45cb8d1e1a342a4804d0a8d15462a885030a9d17162e585050b893d7601d800a9eb70e1c1c1821b043a3d660078e7a9eaf069c15447078d5e1c1a7aac217038d3d4e11e80889ea3035c0054f4f89ea13bc2184f4d9d0e1d0a51ac68909ea13bc2188a349e9709b4208858c9e930c8c32d4f478652127c304865b0f463d163dc87b69e8713e41c4838700fe03521c6c38d0e821bdc0d84f418dea1cfe3ae873e9733169c5b5cb9905222daa79fc1b305513cf60418f309e771a343458387070614242e185230366086a79cc04500153cde1c887398a021ce479ac7af0ed93cce289857e9e6313bc1c4837d02dd3cbe1be83750d420c52796c42d0d37000c3aa87830d353ba627c84f5001a0f62359c7af0d65240e75b81d68e031c04774839e8f870a5c0d844bd8a8218720bec4bd0d0a173c1a7836b0e561ac437587c302fa120c337446188c20c7c18d890288c323fc1938928868f118434282df068e174c1b586070f4a1cba795c37509ce062a794c14700153c9e0cd816a9e4b137c3378f150ebd3c8e19a819b029205aa790c59f0a113c7e27384e90715166e347859a8e5b1cb41b549579e3e026c04c89569e3f260c04b89fa9e2f3c5c1b54f1d8b3a17d22fbc5f70a0e17ea78dc6af0ed51e9635487a48ecf1ee438546ad8d5a1d9c26f474d8ed21d3278cc2db0baa0dac3398f178e563c563e287c28daf1ec436b4f138f721c7a788c1451e1f1d4c786c79d0dc93c2e27583d895d3151430e4ae795d22b9c1c54f098b421422783c1b306660a82782c50b0a113c0e19982770715048e0ce81229e0312b43354129833a04a2077c2ab01dd1c963e287248ce71a04339478d86d61e2c3c687309dff1ee43c34efd847a021277dc5150a111e063d7878094273adc0e946978d2e1dbc28046d98f061b62508c4ef09ce053c2484a038d1e1a2c3448a131422158c5014ef989f213bc00b800b1def00341fa4ab1839a1a2c34483870706069c0f9821b138a18844e14a6189f20e241c3807f01a118ce345868914c218a431786331561298634586891dee29643138a609def18b43108a569dc33b841ce4ef58eba1d1a352c701085a1a943ac4ef3802a02c2778ce990df13bbe34c86e495431a3c3468aa09ddb1a943804eeb8e020e84774c6a50e913b9e34b8ee58e8a0e82360c7b10d813aae0d18eab03ad3a960d182b51d4a3a7a771c1a30d1e1a342a38549077607bc1ce81d31dc31d1c3ae86fe9dbf1c6434e8edd8d36000a51ec68f0d1a14b42978a3c954314b42978aa09db71104757c3a1085a1d143d887508d431a2c3448eaf0c8a1904180859f0b421a8276cc05d1daf0e54349c7390d261a4634880029d3f068c74f46a1839a0dd41c182d103462e545e882b505161c6c350875714671a3434484f509de10bc2148a330b9e28d276ac69d1d39273e0e681a30d1a1a2c27a84ef070e0e0c28885130a1610bc5e78b6904362ecc0f989d1139e10ac2d38759035e1bde35286f69d9b3a1c3a74eaf9d5e2e52762c05d1cf93ae6347868b1d7139fe0018e7f03611b363d786cc9d5f11fc0d1868b0d123abc28185070c860c047668ec4828701740b081429d8b1a343458bcf0b860a347624ecd88fe3b32769c2b51d9f11047594ecd86023b347674ed1802e002a767c42b0e9e1a4c3c982950b513b360d18ec71d9710ac3a786930f260a542d54ec98a522eca763c5a71d8b0a24761ceb108553b063ae87569d7b3af42804ebf8a0210ac75ec7731d771e0c3aa4eb9847e15fa757ceaf0b4218fc75a81a308fe3ae434e86fd0452092c0eb4eb98eaa10aa75bc5010df61ec43b74eb5856a2f42757c47f0d1a1a2c344864306023abc15582b50bea2f42759c42d05163ac63ab875d0e353abe75781a30d1a1a24145871b0d421d5c2168eb1087617ca758c1a305161c6c35087570e321a7434d842d08762d3c5e88441174e00941dc83ff162a017c0014eaf839a068c346868907060dd416785f51d5e0a2c38d86a10eae10b4599844517a13abe15a8ea09d5b068c15a8e918a023a441454eab8df61a5c38b828a9d5313d427784389d4f0584071428583460a14752c1d71d4739c438b4ea185662cda74fc2b505153a763b985009d371c5474cc7af0ddd3a5e14982889d2b0a542808e9385123a463b98e8f8f061c6234cc79d0d313a3634b86fb03a53a2e010800a9d131a640014e878f5e1ce273bc1d71cee1bea742c5010eea1a7e350869f00053a0e00e800a9d03000c73fc6ef0f5e1a4273ec16100ed39ee00a800a9cf30e843a28e778d2e1a5634a80029ceb1dbc739c7b10e8939c63d886fa9cdf068c0eb4e6d834a0a12735c1a5050d) (q (ReplayFast.packedGroup 6 0x162e343858a8847108c06848fd8d160bdc2db861882df066c0b748d58652196243ec50b09a20d7c33e867b0f6f1684232470d803a02ba0a0c0031dde0502385c01d1ea11c162d086428e031c040ea46e984aa08a2364c5131d710b9e17381fc8d5f0a8c0e541fb85ce07ea353c7690d91030e136841101851a7627c84f5079d19fe345868909ea13bc2188a9a8a77167428684658a32142203ec53b0a1101ce03e867f07120df4277816f0d1e1a2c024858308ca2bd434484f509de10c449f807313dd16ce3df84098ed21ba2143c51b07b106fe347868d037d01f614384f909de0e6c11f84090e0a28d438585b302d6002c34e83f500f906fe28d854882d706fc0b5469d81ae1aba204c287073608fc53985230ee61024024869d0016035c35386b18b3a142234ec4f507120e0c00781b502561a72353c8d30d161a2427a84e707120e0c1ba84570e1a049c1698563146a1ac455488d501d62cda204c23f138d0a1e1be837512560c54350859f050e1024501467f89f213bc4f942878b3e1a8430f85a5050e251c204c52316fd0a1e4698049081213bc1be838902da1a3c346868b0d1219fc2c18465143e2bd44a4894b120a279c24d865304ce21f43db86a70f0e1634295852911fa0a1c4984a0389f213bc4a389f394060fd24a3ca730a1124ae277837d071205b4345868914e2298c53a88f316ae29644a589470c5624aa479c9f3128e24ac09e88f294eb0e2452f8f2a94b329c453186890712297c7958b4f13e727cc4c0813114b129ce1c3837d0a2a14441244a718d161a242cf864294c713bc273849094bf0ffc1f14a458d161a243224a1f9696058457a4a038d1e1a2c4fac5110afd1e363c6858c9373234c346868914be14ac4dc49f3826e04bc4cf470b8b3a1c2a4f3c06f00e224124efcb7717720ad45c649dd87060dd4167852105a5271e27c84ef07e9271623f842a93171a343448f1c8dbf1e9c36f49358e5e0daa469c68f0d1213d42778431152d233e36f87a70d891c863e28720913f13d41c48383001a04aa429c7ab0dc31da437047a9803e002a3d1c5a71e911b1e26f86df0f4e1d8a355c6ab0d8d1bae3e286ea8f131ec43cd471f860e3a4238cc1a1034a2d7a386cb2f17220e0c1ba82d317920adc51a46af89ea139c22b86af09a51c2e34686890a3e17d2384c5150b851c16346868907060dd416782d10b3a147c22885f28d970e1c1be808704911abe347868d0d121b2a232c68f0d161a2423286af156916ce5c88bc907060dd42d946a98a2a072234ec4f909ea0f64346868b0d121aa43828563156e29d446a89df0a521a72382c4f909ea0f64346868917622b541e28a730a562712365c6b10ac62acc2e98aa28d631a343458689156e174c55446af8ace27d2232c68f0d121192354c68f0d1a15443448ab311a62774538852f0d3b00c456944d3973a3a845c244658ac615a44f9440d8d1e1a3427c84f5070e0e0c10c83d10a3a151a024cf6500920e6e1be8383053e05aa193c38306fa0dd416981d901ae0c54114426b872a3d040d742338d1e1a3428e820d0a9101f63448f630d1e29f43458a8106fa0e1c024824913ce15945b2838300fa2e420bdc6af0d9501f614f8291143d01267b186890d1a29fc3458a810d1e29f4024801100fa271c295817b13ce071c2b2850f176105ee11e804881730e6c73a850080fb012403081a70d121a3453f868b15021a3c53e867f00fa298c232840d0a5202e44f381b3036e287c2d3832305c618243d186a70e3e0a640b58bb50e32151a0b5c68d0d163d3a05cc2670aca0c9c119858d1dfe1c2a03ec68900fa012c05c889e80fb1a243468a7f0d162a041c1837d00fa16942d382a3143d01f602480110d1213d41c483830172227c03e8935011a06cc34e8a1e80fb13e41c3838901a602440248061034e3d8c344868b15021a3c53e867f09ea13bc1c1837d00fa279c1338565064e2af456a82330e121c3435886ab0dd61ef4095816b0cb6233c08a812d09a62cbc0bd8183131502e605c804900223d4a024c68d0d1229fc3478a7d09ea13bc1c4838306fa0124294852b14c6271c13581b3143e05bc53d469d8256036c467426b8d121a3453f868f14fa01242948a630a56271c143889f1ec61a2c54084ef07120df44f3856515ea01b4135428789f20e241c3804b01a909ae0b78934809301247b2408f86261a82024c2870d12069c3468a7f0d1e13bc1c4837d0b4a05bc49a808f138e15441738689071213d41c18049113e09ac0148f6084d71a3c3448a7d082209ac33f81fd0e061aa43c4858a80931a3c3448a7d04d61a3453f867f09f20e241c380d5005201240fe88cf0e0a11a435587a90c11023e344869d143e0a1c7b1868b15021a3c53e84f907120e1c0d981b9042e279c06a808f113d1dce287868f0d1a147410285488d3b0a1c2878f630d1a1a2453f868b15021a3c1c18375051a169c34e8bc50b862e44283859d0a922f2410285b38b662dea34ec68d0d121a2c540828d050e143c429868f14fa13e41c4838707060dd42ab8f650b86141c2ce8549042e081406a82d1113e28d40cb826d0a021a2c34686890d1e29f4540856513ce0c8c53f87730d3a1d545eb8283148a0884501834708512f5e7b38b9c8e330e0c1ba851d0a322e045eb85b385a20ad451a42879ec61a343448a7f0d16) (ReplayFast.packedGroup 6 0x2156347868d13922a0c542852b17650eb628d83a5075a2772372c4f509ce21fc290845300fe0244283868b0d120e2442a864306263cac4e384e709f201fc048840307be147427a888f03ba2ecc1e786e491432f445ca82b71665223e03f8091044a223c53089a3131a025c450485590fe14844e3887f10aa08a40ee84f509ce1484229851d13f9215643f852110aa271e4e38bd090ab13d4273887f0a42114c28e885503ba27f634e89dd8dca2eca42ac37d06ea0c5418084f509ce21fc290845309f201fc04884030a3a089442a83df07c629840a889cd911e268e04d809f11092156346868b0d122a2442a8a85150e2f445ca8bd50ba228024d0c5cf17a121fe03f809106ea0e1c12d822914c6273403f809106ea0e1c12d8229140e0df418a80d7139a146450386890d1a21fc21d85f7055601fc0488375070e096c114830116fe068c5ca8bb305161c5c3d886fb03aa07d40f98ad912b22da243fc07f01220dd41c3825b0452298c03f809106ea0e1c4e6825b0452281c28c837d062a035c34e89a310fe2ecc34689a090ff01fc0488375070e096c11482250a322dfc43f8bb30be21b9243fc4e709f201fc04884030a322ecc4d881cf1376026c04f83df07c629840a8887e93771a3c34689ba939b29b450f49af9e5e2dfa4d3c68f0d1a26ba4d2c48f0c8123464688b8493470e1c1c1821b043a25660078ed0911f0244347868d071213e41c38a05141628344ac80991766223c4d1852901a6012c4fe49a1934a27fc4d38529134123462208b728dcb1a3437288d0938f11045d346e58d1a273455089c680ff01fc58a41df972a06945e88ba71d9e2e5203fc07f04aa089434485070d16077c320847f0c860c4c18085210a461b924ebc1a505151b965e88ba7172a0694220842d0eae1d4c3ae879d0e361b9414489cb047a0a445b4499383061c7e084889f015d077e03f8b1504aa089438f801f0016148c28e869d04520c04290852309ea139c229851d17aa2f445d38b95176606942208a0313260aac0ef8eb30c46275a4c9c52117a2148c27a84e708a6007c28e85070a061a34345838306fa07940da829f0b86264a38fc00900fe1484291851d0a0e140c346868b09ea139c1c1837d06ea09541128229062a054c06b814d08a6277405781e507c23d0c101829f0e3d26fe03c824891a32734535852b137d1bbe0d885011e6a1bba135c1a104d51c7e2e1899311a101fe283868b0d1229a438f807f162a0084005851b1eb6147c1ff83df17a228461f2851f06ea0e0c168851b0a061a3c34584f909de2dfc5ca8bb3056a26c41dd8ee907ea15fc364822b073629c24edc68d0d12234c557852b13b501fe38f8009162a297c50883ff01620f7c1f2851f0012141c281868d0d1613e427a84ef09ce12440a980d7044e115c115807f07660eec21883f50b8229ce3648a718e322e545e78b69071b0a541c64a6f8d1e1a2c4698aab0c4a294a38fc71f14db1a24283868b14d3190c531c3130d422dfa52cc2210afd29467758e6e949f3b84737494b8d161a244a5894914a2188c5274a3d88862cca51dc7af0dde06b24efce710e75272e5a7814315f1252e34586891296293238fcb15143e281c00e868d0d121c7c06b818300162f544e585f702120aac507889f02aa1c34180824b13be2dfa518c1a51d21277e7558b949397007406b800b0306140c347868b087617c44e58107141e05540ab822108fe15fc5bf81a3145d227e44f838909f20e1c4ef4a2f978210b42a98ebc941f227c798471f8a321a3434484ef09ce0df41ba8315092208a4125871f055617dc21d8bd516fe18cc5178a0f168528be5178bb2941f120c5074a2f83461a3c3468b4f060e120c2168a5314aa1d442958e8c92070fdc1f1471f86fa0dd418a82290496139c277849117aa18cc4818b6f0e3e2cfa503c68d0d1213d42738a06934b1a3c34689a4945b2dfc5ca82b31665240e0d1890294470c1c5a3471f834a1c7a50fc4f509ce2e9c509c453142527ee00e89fa94270dd41c182d10d162f545bf8bd1172a068c15a8441146a28ec3128a018c463aca4e9ca0113a62eb2500c4411401283e0d189ee9413092c7554a0793ba11542fb4a038d1a1a244698aa70a5229ba4c9c4f509de10cc3468bb3174e2f3c22086011519234627a84ef08660e241c1812709ce114c5d68b370886264c51880e711a1274e2228b2a939b1a3c4e944d3939a2c8c26982b716dd28062218b3693a7274c5508a6893471a3c34689a293ff14ac2968a00934b283c4d2852f13fd272e0c1801d13961c324fdc0d7030604424f9c3db0af9268e50689a30a56282a4f8c6290c5e19fa4f7cebd0859277e01e80d493631a3c34689b1147a28b42958a2e939b134c15a82bb164d26ce5bb89df1d562e324d8c68f0d1a26c44d985291359272e005838909ea0e0c083803d025526be51b89af0a5628e24ddc9cb139a14a44dd49e78d1e1a345048a070a5227ea4ebc68b13ae2a8453649d5803a060c05b49c78a5227524a5ca9d0c4a2a7a3bbc7770a0118d62ea8634929318c4315867e928f278c31289f0927f2dfc1018ad88d87068c509469992ae2262051c1710146000c34c86c280b31804511405780b2001402b45af8b5e16ec284493184f20342495c4c50cf90f56212828101a50f4e1e984f307a9241620d84a309f9))) (q (q (ReplayFast.packedGroup 6 0x694759438d91a2139c27c869d0806077c03f868d0d1213d45d98bd5172a18b421d8455059a17d44c58505179e0e3423f83e2871b0694347868b1d5e28bc2bf822b071918b65ca81a517aa1a3434485f705560b343168a3d129227c44f7469d83be01fc46882550c6608a415582cd060218b65ea8b95147a06947598e910c5a189c33f41df8d3a077c1f1847f0e8e2f542478b95138e2d3c58a81a5085a1e6e02f869a8e8f077c1f184f509ce114c34e81b100fe1e6c4688747113e18fc28448d183622dfa3cdc6e5170d077e03f84e709f2100c1fb88d10c660aac12a8229060213d422986e50d161a245d98bd1172a271c0ef81a508fe0a2c32087170b3e1ec45e7879b07511b9612a822906fa0dd4372831491a306c4468489f80fe0e1c1c1837504aa007c31980b7016608940f482d301fe06dc005803f043d1d1e03f838306ea095400f8633016e1d1c07f82d28edf09141134755843e00fc057474780fe0e2427c838704aa007c059822303d2002c03c871f807e0352372c07f07060dd412a801f0c6607a4169832703061c7c00546a184aa275234ec4f509ce114c30f81b116fe2e544e381a50d3a252c114822708fe0954517842d162a09143aa8af90f06016c76e469d972a069427c84e707060df41ba8301062a1a7415582d31d66008c06b847f00160f8c201825513251a761808b95034a01fc27c84e70c66100c1f1847f02a6054475988a10046044234bc081001518ce12a801f03d906c63a381b113462f521d5c31304510e963508bd4836306c45d341d784b608920d8c1b10a0a068c03f868d0d12075c2f9843b17660e944a489cf145d0e9634681b10a0a01fc34481d70bea0aac0d18b950d3a0e9474841d7931a08a40eb83aa874b260c3648b69077e2ac21ccc4f509ce284a0d8c74700fe14242d08bd5174e1d1c03f85090b4207342fd84ef09ce0e1c1ba83990452096c0d883e30922035c0c18696836308a412581a307ee06c43d8876f0a021a3c345863313e6260a1ccc1cd0e8e01fc2fd8f2f01ae14242ce81a30d1613e427a838707060dd45ca8bb3179e0e941fb83e307be11fc0a8869704b60894115838d17823be4517864d043a0f5c56c839903ea270a1c6c3f707be0f943648b69077e0e3234bc01d001602c444f89a6874b1d1c03f8509176607345ca85fb1e5e035c180868d0d1213e427a838706ea1a5c1f183df08fe05441d2825b162a08945308eaf087617dc1558eab079e1b921d2cf5b0d3a0e9234bc0d703461a3c34584f909ce100c00e81830016269c507889f02ae02bc1ed824b0442160c0d889830d2d269e08385eb0211268e35083130e0b1a2c3448704932316745e7498f9d6a2e520ebc1cd06ea0e0c16884f509ce114c1c3824b04b627ec0eb474789ea139c22981cd070e0e0c1ba898d05a20eac114824b04b627ec5d381d78346073426981d70dfe1d743a3837507060b4427a84e708a61a344e98a390d1e28dc764839e8757073427a84e708a61a845d3822904960eac5ea84e709de1a84248868f0d1a18cc4a5844116a62e74183848314aa294c29586c2931b07347978313143d260e2a98bc090ff005c79c474580fe1a3434485090bea17cc287850b055610ec43f8eb30df711fc1f045fb80fe1a3434484f509ce0e0c1ba82cf08aa17ea0d8c68d0d121d1437d83a1036239ba468cb7311a222961d0888f8e8a1ec43a88428820b14ec5c0807f16de1a3434484f509de0e0c1be83750a1217d42f9850f0a160b3c082810316b60a845bd888f085e002c43f8293001a28741f38aec91470c1c2418a551d8e295a44cc07f1dc6141444c45cb8b9604aa44cc07f0d1a1a242fa85f3055610ec52843ab977a0eac5c6488f80fe1a3c34684f909ea0e1c1c1821907a2153a43fc3870706215477c82188ddf0684377485580fe1a3c34684f909ea153c2a4850b1df20f42372c68f0d1a1b945d98855012e226429488a290ab263c29489828dcb264404b88a48147017c05143ad871213e41c380d3001a03421d5ca2313650ea630085d6874b1a3c4dd83a50a5e14ac53243a58d1e1a34545852d14cd06c621d82ab0bed023e0d081b080ff023c1c186e50a36148c1c383a500fe02441ba825b044a086c11e84ef0d9213e41fa83de811f1b941d483ab074a01fc048852306ea0e1c12d8229011e147c5e88b7f088a2ccc79780d7001628441ef43a580fe0244372852306ea0e1c12d8229044a146c1c484f907060e941d783a90436087411e81b50016034402883ad135d0ea642a86e4839f0e2427383750316035c0c640f9891e1a82047c07f01221b942918375070e096c28f851b071213e427a84e707060894114808f039e086c10e823d036a006c068800b075203e41fb89cc87530e242738375029a062a0e7c1cf0dca0ea442ac51f0a46146c1c1837517a22dfc5d982d1172a0ad44d841cf8dca148c1ba851f0a360e0c5e88b7f17660b445ca82b5134d023e03f80910dca148c1ba838704b608a4112851f0a36141c281838909f213d42738383039e086c10e8f3b0d92003c11e801b0016034404780f98752115c07c8050875b0e2427a838301ae049a047c68d0d162f445bf8bb3179e2f043008aa50c9a023c5ea41cf8dca146c1d68855075201fc048852306ea0e1c12d851f0a360e0c5bf8bb31376279c0e782d11361) (ReplayFast.packedGroup 6 0xbe40954a7b840a284c0f581c905d60d64169498d888a263253ac6571e8a1cb2538c2ab03d528462878217079628440e383b504f6274a394c7290e4d29b61558e6e94d70de41bf82a294d30adc4eb4a67866609bc1c54a658c0214d2531c2b503a1298615a8e6a947b07bc0e94a3b88ee049a51cc27b0b2d28de14681c893cf07540f789e70391284e28e8a12945f041c238845294470efc69f49c9888a272250fc441073d284e10281e88ce33c5c3384a118a1e085c1e5854a941f10a4506c3bb08760eda505c73f0729281e19b866a940b0bc430c42d987223d040d642d585b20dbc16a4a03877e0e42500c43b073d27fe0fa81d48f031e047b449fd9d32271a4f7c51d13dd27c6349839093df082c16081ea93cf0a3473549dd883a165a4e9c4170b2d273e30c8550939b167c286850893670adc4d949c9857603d235fc6bf0e81271e0f881ac93870aec73749bb8dae03d2376c6ed06d51e7e3c9879e93670a4c735479b8f3619c24d8c1ef03d526be10181c293471e4c2804993911e0e7a4c6c11501e61b6476e498b8e3639aa4a5c2ed05a51aa614d82010d5124c614a8e6a9257107c06948d58c6e1422468ce87071d228e3ab8714913f0a340e1489988821114697487f83ee06b243ec1ef0359215676086f48f8b0cec33547c385221eba3dcc29508523ac473547b38b3e197c323407581763a2435d80748f630a4c3d7ce6b0f4f3a6c04747a3852239fa3cec28d0456072a3cdc6ad0f8d1e5630085a88f273b04214478388523b341ca477b8b3e3bea3bcc5890eeb1e2c3a2477186963c620bec19102f91db60d28e948ed71a0c7a3476983463b4a3b2c68910f91d8e34188d48ebb1a143d144bd8d1a12f23adc2f31e051cde3468ae88c131a1430446078d0a181a0b3c19302cd19be340866e8ce31a04338466d8d0219b2060c1970181181634286048cab1a0c32a41ad834206b20d7c1a1035d06ae0d081aa818f065c063458d8d0e163208cc1950231195e34186568cb71a0c32d46538d06194a32cc6830cb1162634385888e231cdc38847298ed21d6a376c7690dd9000e39480028e3b1ca438e46dd8e521b7236ac7290da91afe39486be8d731ca435c46db8eba1b6a369c75d0da51af63ae86bc8d6f1d7435b474b8f721d2a3b0c7830f291b9e3c186e68da31e0c36846bb8f3a1aea3afc7b10ef51ad63d886b48eaf1ebc3c947478f5e1de2280c7750a01137e3b584de8e8b1d9426f47358ec6137a399c76109bd1cc63af84de86d71ccc1b546a38e620daa001c6a3000505fe0c8817e818b065c062472f834a3a5a144c1a5051107560d181d483a3068c0e841d38346074a0c0c19103011cae344892a8e3f067c4984423833e108a061c19701851c663438f4a8e2706843e1470580223bf2381c68b1e011c061798f0681ab067c06a40cf833e033a069c19f01a503460cf80d082d3066c0b4416d833605b20c6c199031906260cc81888b331a3c2cc45978d1e165a2cac68f0b29164e3478592825706740954125833a0492093c19d024d19ae345866a8c3b1a3430e467d8d1219f230dc68d0c35186634686188c2f1a3430b418b8332062a33dc6890cf519e634486788cef1a2433b46698d1619a2333c68b0ccd1996345866487ab067c1ea469d894e3c8a31ac36b0e5e17ee3d387028b970dac26f8f1b0e69153e2808a3b0ed9151e395836a89a70dac39b8734881b060c05843a580420ee21ccc0c901110a2e2808e910eea1dc43ae879d0eae1ecc31a842c84671a2c5ea8b6917822f3c3268297144906c64c78b7e820b1f143894041836201fc346868909ea139c02082330b42268c2f985f508aa0b340824233974e01040d882330ee61c6427c84e7172a271c1458403162a0f8c23f848f085a1e6c5a7428b80fe18cc37482ab06023acc145847f0e2e0f8c3d883f71dc90e2673986f084672e9c020837507060b4427a84e708a6187c0d8807f0d1e1a343458689070e2dfc0d183a50626190c114850504b6151c2a489fb077607bc4e984d30e0101065d381b100fe1a3c346868909f213bc273839900820e2420183e3092208cc166802301ae17d40f585050d3a151a119c1b10ee601fc347868d0d1213d427384550be614142a4823308190e260d8877300fe1a3434484f509ce095400f863303d20b3410684550be61414206404197aa0e6427c84ef09ce0e1c1ba80410806096c1ef83e3045212441808153036217ec42a853b00fe1a3c346838707062dfc5ca8bcf03461d14282854710fe086436489831d2901061cc85fb036201fc1c484f50706007438283f70e3e035c0c1800b0082092c44c81050a0a172c4d3404180fe1a3c346838909f20e1c112870d00f2035401f80410a9d1c7e1cc85fb0e0a0fdc0d8853b0d1a1a2c27784e706fa0dd424883150452092c44c8b6f17022cfc0d288a28e0b00740d8838909f213bc273838707be0f8c24880d70306002c42a80b100f61c7a372c1a505560a2a1ccc6e507322f540d8877309ce13e4201870507c611fc4c18719138e27ba382c07f0d1e1a3427c84f50a16151c11983d08dcb13d427384530dca0e6234ec4f909ea21fc1e841b183622e9a1c6c3010456089a0efc255003e02da0d8c1df036201fc346868b0d1213d4273838d0b421c1432085f50be60c0423f82ab087611541668b6f0c5b)) (q (ReplayFast.packedGroup 6 0x89c18085a302d60e6a0e7c2910ddd05ae02080270092002c5ea805909f213bc00883f507c211fc145404b93d6002c02c838706fa168c595816b0491012627a84ef09ce0df41ba8b230092115c06b83150922073a024cb2317aa01644c1837d06ea0124180831501ae2e544508a3080930104013807f076e0eec1dc80490cfe2c8c003825517aa01644c1868b09de139c1c18375044e073c23f849107b6035c0a482d303d607bc02586cb0ee62ecc21587511d761d7c74e85351342218a0e7c227009209540e78bd50d160f8479e8159169e120c039c6c11339012659187810082009c5ea807f09ea13bc273807308fe124406b845707720f6c02486250515012e27c8387009501ce591800704aa0104013807f09f213d4273838707060df41ba8af90602088418a87b101ae115c16983b703d6290c4f585a317aa01cc311828b80b2260c5e88b95034a0a2a57cc9eb07c22c8c2d18255039e01040138bd5044e3cf40ac8b2b00e618943118af9124605845a74b2b847a0e6a591c78113d616745918b2797aa19345e74b2393d616745918bce932326444f54b2393d616741c1837d05462a6e5ca84f509de10cc3458a9a962b04c44944aed80b61a7a574c5ab08562b66760879690ab023c42a842a95a70e4c7a081ae956f07bc0e44a778d1a1a2c53c8a7717322872521c04b0109278625f834f1e4925564f0839492a70aac21d87b8926724cc4c4812f1485236646c8955026e254a3d1c1a50f452a6e14a8a24953303240284a938626089a537c44513452916743839490bf217c51049eb81f229ba024cab7009127860d0873893a307d40e949cb856639aa4e2ce81138d269622882d08d83295c097894481431b04050485f8aca27821ccc00d07311cd63d287348a9f009c0f543ad9d3a06fe7478e6a81f3217c5b481a10a9e03e45ea80591782154c347868d037e15441dd8aa6837f217c5b481a100b203e45ea8bc10aa63da474e8e991d762ecc42f8b690a9e03e45ea83ad045606b454d8221138a06fa42fc54f01f22f5402c8bc109ea13bc28a850f085e217a2a7c3ad036e2da40d0805903de03e45ea8bc10aa608ac2a740f980820eb4115850500fe1a2c34486410c8603e41108b7f172a29fc01382ab03d206dc3e18b6890bf1a3c346868b179e2ecc3268a95153214ac4e843ad80b213bc2738bc10082089c4d289cb10be0f941f383df07c22be41ff8491075a052c04549cb80820894522822700161ec44e5885f934a2f5402c89830a0a01fc346868909ea13bc21889eb0f060e5421d873f0be62f442e7885f0a01272e02c8bc107ca0f9c0468af8934b089c18082250a0a1a2c34484ef06fa190407c89a508fe2dfc12a8a931e4e10ac3a9874f1e1a3a1c4e5839507ca0232549c4ef06fa0eb4793842b0ea61d3c7868e8713960e541f2808a93d701645e0868d09ea13bc21889eb0d1e1a343458a990aca2a4a55ec24b04492ade46985630cfd2ad61ff81de934b1414345868913492ace74c808e956300640054aaf862a089a4c0c62313012ab6027853d00a102e62e780b89557009c1db4a73847a00440e34a6f80fe142252ec019001e080c02a4a37801e28da3c0c059178115ae3c0856a94b707cc0e94a378406071a506c297035d276e1f2878293b33b0c14449b983e606b44dbcef103a525262888508927f07bc51b41bf837e26e44a489da8f63002400384ef06fa3ca479341bf8d1e1a3434581bf1292188c52d8a5d0a5626da0dfc68b14de06fc29589d90c4a26d20dfc68d0d162ab43128a5480b301040df8a4500fe01642fac3b507720f7c1f1857d877610ec1f2847f07221cf475d842680b31ec42be8513037e291402c822b0af20f8423f807f0d921bd43898b6880b313bc27a87b10b4a10bc2be85130a0a142c347868b0b060f941ed8a0d00fe1a3434480590bea0aac5ea893f172901661c185a506fa0a843468b6917662f4402c8b9494b31cfc1c9457d8d161a3c2be83e5072a1cf475d87b10d161a3c2be857f04560f940df8a450b4a01fc214843b076e0eec53947b18f622f3a522c38706ea0084013825a941b06fc347868b0d121904522850514b11b26760873f084e09365068392837f0104126807f0a1208942bc83e108fe08ac28586c916d22ecc0df81ad0dea1cfc7608393084e0eec1e2843b15b2006c1db4aa9848a0892553c73907252a962898508837f01040f78a9b037d2a8e00d800a8097012c0694a659e8a1cca519c1a50a0128b61598a308bd70edc2f585a280b30a4c02c498f80b601d23d8c6c90735093602085050d161a3c2be857f049a1ec40e68b9507ca0e0c1ba898f17a20b441ca893f0e7a2f5475d859f14651ec65ca83e500fe2dfc01381e90f622f444c7c5a1131d1ec65ca83e50f622f3c2cf898f97aa24fe1ca87410e7a1c7475d89d7129210aa3d8c22b07ca07bc5bf83950f621cec5b4875f0ee624fc5d983c514c906fe0df8bb2849b010403f82ab14fe2dfc155868d0d12263c51684510bed0416082824c954306b454fc6f11ce2075254ec20315192a6e03f81f303ee07bc5bf8a8d15b12a5e1f983de951b00640f44a8b88861e0a544c3bf0e8523467a6839c8e870e744688742950f0efc79b41bf8a1606fa542c2f10c352a0e11483df015a29f2540c2750b2d29fe01381ec94fb0d6c0c5404d809a) (ReplayFast.packedGroup 6 0x320c6f481610c9a200215fc30d06620cac19789eb047606940d18267008e09546f3429980da320a133c31706da06840d281a31042209440d88270fee207453c868705b6064c414834b057e1c8c3908f130a8e0a642c3864d1cb1011e1bb831706f20db40d281a3134208bc42288570ffe20fc4338a7903260b6c341886906960afc390854701b6098c13287ef10321f8c42e8477008e04aa117c31706da068434382670aca08bc400884310b221243b3819305b629e4396834b10d5268603089a10aca2144400885900da104c06887e69343018442b884f1342104c06887e295ab1a2c03f841d10992ad635c874090cb0f041c844cd899a19f22e8c84510d217444324a9b85f2041a54cc0190412079253fc52314fd11ee08a8038809b11ec0264a958a3a2732196c229065a089213dc24f04f6089253cc4cd0cf529d618581550c6b0ce411344b194ea12c40ac41f98342068c01582e50c6a07e253bc46d054929d618986450c92089c0ac859f067619ac3b7816e94cf090c521c30d044d052e122876f01160cbc0a58f26946b148c0138a34947f08941a882ed13d928d60f482ed04520d444fec229044a27b613b832d036927ae0d281a11b7526fe102851d0a9926863ff806d104926460d28cf69307079448bc3510451241611a82248fbf0c3c0da46ef834a068c0cd8199033e2db4377870511422bbc56687df01762c24481c01f0e6d1f7e27b819f09e210c43ef48a1833e067400c800f1141234e0b080bb0f9922be08a80bb0f952286101804e90db067c0cc873690bf05c405d87ce8f031ce41ca475b81761f6a39bc255015d0df628f837c8d970f941ca40018332066c39b8b0900b6017c5778b41048a0004110815502b2001c23f86cb0e733b342154001971e016c02f8b4100020eac5cf85530eb6001c39c86ca8eb7154c0cd805f168206640ab847f00023afa39bc19f0332066c3ad80af016a1c3439b800900420fdc592870517122bbc02e8b4102ae11fc3d8475b833e06640cd82210f0202c41ef800907ca05543ad8b410e0a017457747818442067c0cc819b07ee1e043ad870515de01745a0815502b20ffc06b847f17122c943d8c4431d5d1e0612a8b6d0442092c27b84e90702067c0cc819b06e606741f283ff17121e04577805d00d201945a0886d10ea055406b8b25059e115422180e7122d1e06115819f033608f40438b5d001a1e0239bc22b033e066405a83f70e6d1d6e1158b5d033e06643ad83f703be02d40588b6d049600543c0cacd03e2074c3b9c9fd0df11d6e1158b5d033e067439b824b04aa2db43ad86f11ce639c40e98a5b03de07c45c58acd00ae0eec1e5839d17111d6e115819f03321d6c5c4875f80420ffc058475b96da067c0ce81ad03de07c4566805707761d0a39bcb5d0702067c0cc8385015e1c340108015003e2c945c48acd04322db40f887370de2271a39bc199033a39cc73883a103aa03ac07688ae8ddf06940d08b5c8d97067c0cd8aef072a0f94043468f8afe160419b868d895a199a345c41704ea1662344c523076919fe28185850bd715fc2f2c41d0b31177600380051ce61ad4738839f0072075421d81130556043229ec355098e05440c444fd84f226fa1ccc0c9001a0e6404383391e4d13e606a84f584e60892277c2f1140a18742ee85e51e09139e2f38a0489bb11bc30d447d89ae136c26e8625068a29d2217c2fb0e6d0e6e3b3823085c70b8c2d3860487170cec2bd8668870f11f417e812a870711b423d810c824f11f4093407d8a7a01f21bec02508a20ee2087c50f0389042e0858009021d0dd61128353044d0c9e046808704f2034a153c20b058607aa020c04114cd0a960208904851701043ad4233808213f20dac041071506c61538377054903e6006801d023a2a6203fc5990b2609d402cc2390449010603f80f90082142402c85a117a10166020807f01f214242cf8bcf172a1a2c020868903620c04322847f08563aec0d2805917823a7414a842b0eb21c743a787571cd62ba42d485570ba2234a0d8c04100b22f040d2807f01f214242cf868f0d1613d4277838306fa0a541448e8f1d3a10cc1518a210aae28920b5c47f120505361f2807587ee0f7a020cb23070601041ba82d1172a06945ea805913061a343458bd103622dfc51a8ead0a0218947608a3f0b9e10a2025c71d126101261808228808327ac0248225045608a4020802700fe07b4025800b06ea0df418a814d156a054c1f083e502d601641c38249153a01d40f48327070616741518b271536264203ac05916222e4457a8ad500b6069403a416b8082009c03f804903da27ac0f4804b00160c9c1be84f5070613bc2ce84330546089402c823d0465012e024837d0082009c03f822503d2016427a84ef070e0e0c0da824916560a2a024c041004e27ac024800b00b213d4277838306fa012c2ce816b00220a2e21782a3046505ae1c189eb009616741be80410f02009c024800b02d60a2c1508bd500b21a3c27c84f509de10bc1fa8a77073619345b5885e87371a3c34589ed0ace2a52145c9eb0b3a009c5ea805900fe1a3c34584f909ea13bc3b9800f1d520f641fa83b708760a2c32689ed152a159c53c428b95f60f9c3c1416b804e27ac02c807f09f213d41c3837d04921dcc00781b507b217ac0f5404b8082009c4f580490096)))) (q (q (q (ReplayFast.packedGroup 6 0x1fa419481f882fb20d404b8810820b1bbc4f5823b046a06d41a8831106aa0c3c1ab8617047e08f42108317040606cc1c581e1020a264439b80d50832077a082c595062e29fc37781b5067a0244067809b0ee2138427284b309c61324261866902da0f5c1308105012e20e441d882d105620dc41a883110660b6c191826d01da05f2082c8051022202c407845f02091dc618b8a7f0122026c20184ed082612441f0438b93d60c5c10186ef047608d40da835114fe0d5411e8633019e0e2c27984e30806264404dc771101a026c3e747718ee21f5404f87dc8ee3025c04d882e87170c5c37789eb047608d40da835103da008c11e82030c66033c0d9831106aa0c3c30b823f034a04a41c586650ee21f343f087d70b4e1f9c40a88490fb21fca3ebc1a5100e1fac3eb87d910791f860d287e51026211c3f887d9812e039c66247cd834a30a464c8cf91a8a217c6c34771834a20e4416880510561fa441b80e70b4e35121c5c38b0fde10c2082c25f032e1a1c208810510d6210c400886310920c843b84105820a127c24b87fc820b1a1c0d181050e610b6e16d82df108109863f187d50fb21f343ed87e70fca1f841308193065214a41a347ef895212841f0438b8b8a19a41c584a507c1185e18b8a7f13d608fc11d8421105206dc0d986170c6614243f7861b0b3a18723f7c7ef13d5185e28385210c36185c275847515f719a42e44829862e29fc4f5842103ca079c00f85210c361fbe27584f309c6268420183de88430c5c4f586ef0a1e081428e84210a921fbc57c87f7044a08d441447f7849e08843fb4af9844e08a411d8235137f094c0da442193d60c5c377827b0a1e1fdc11d88290452094c0da87ef047e2a0421089be8fdf1474102850f05ee0bc43f781c8905308ec28e82050a1e088450981e7000a0d440e482eb03691fde102850f044a089c3fb810f04a60bac414481f847a207a57ac4170d16089411a823f0b352b5611f85130b01284628d850f001e085c00d81c7047e284253bc50f0f6d2916434867a8d631454358481f844a089c1ba881e871712b41c549af84e602ac06849a1847a08fc1fa491789c20fd2262c4c50c7a19e2434c35d06ae08a2433c359122d21861ae84cc90bb191442cc6490b3e19aa1c5c38b0cee19a242bc3df10a30f8c1da83b9109f130453b484d847e144c2c24845899629f204dc09b0132201241fc37504b5207e008823d14e6011c40f81ca90530cac0da48278c9a16aa410c0050fa7089c11281c703961f4c1958820903f0cac40f48258626056a411c227044a20861a9881f84e206d240ec4af02dd1fee39d83928fa7072c17981c68dc7003c10981c68bab003c10981c8866b0f141c84047847a004453982f3039500ee0d281a3066a27ac11d803b008e0fdc11383df07c60c04185832b07ca11fc6b981cb0022320c0a18a450dc50cd601d89eb103a0cd40ed832c866b27ac11d803b066a1372236c7d30fce15943f1433593d600ec40e85d50c6608ec3fb804713d608ec0dd833500220fdc1bc81a5044e0cbc185833108da1a2464b87fb103e1f6c4108c21078a3842410cc270786387a3fdc1a519e6333c5f98cf1078605843fd481f8176309a236c3f7034a0a641e9857f077211b41ec841b06970d2c71245d583ba175240ec23b057e0712344c0270d11206e05d8036853310842cc41bb801e080c3ff403b93d600ec281829903d606ec28983790476174431981a5044e0cbc185822f019e206c6c18cf5184a234c64a481b93d600ec11d82990a0618cc1bc81eb0376089c197822f061a0cc4185850f0a26165402383f706960f8c25183f509ca124240cc64d104e200403687e6853327ac11d850f0a26145402383f706ee0de40d281a31bca37a41138299065e0c2c1958331061a08746b98ded03861934008880102c2320a14cc9eb034606946f2823b06f20db41968227065e0cc41868ded0c9a209c400829919060f9c03688510fce107c1f184a307e90a664f587050192096a01dc9eb0a1e144c28a837706f206940d1800504760cb4113832f06560cc418681c303b637946f6821d1bd2193401d882710021c1414c87e68fff071c19981c88fef081428e81c70fdf00140f54723804e0ee2023c9eb034a068c11d80470a261c8c1958331038a16142bf83e5065a2b541028de68e4708ec11346778662089a26ec1cb057f0cac113404793d608ec1bc81a5008e274c2cb859510421074212850f109a13743ee8071192a15a415f833710b1011e023832c8bab08ec11245d1946e080c2c3c50303d50d2e1a5884f103e159442844dd8476137219ac379019e034c008841f03960cd404644dd8e0a004419a81ca808f27ac11d81a5044e011c7124267801e26ba117c705002202340e1841f0406034a023c30d06620cac19789eb04760ddc1b682670cee0d2c1178845104a21a418b8255008e17542e8886109ba0814087422f93d608ec198834b061a0db433b832b065e069411785651042207c4148e2d0c460f6c411422f86960de4400882710b208bc4d0806d01561f9a1a5c34b0ace158c413434b8696209218bc1a50346379a15fc9eb034a068c287810f0396081400883e71905099e186833106560c2c19789eb0476173418b8267057e159c1a5c56910cd0c5e4f581a50346143c08781cb040a00446b98ded0a76) (ReplayFast.packedGroup 6 0x1cec73887d704d200ac172838103320dec35a809505721f66049829f12c10ae655c818f01821a9c1b582b91cdd02560cf8199049602540578ac28fa3001400381b9002200343eb802b08b60e040cd837b0fa22b3239bc73715851ad637786b48faf116c37783810332066c1c2819d0fda1fa447088f70432087c28e87d703b2041c48a80e70d22024c3198b008faf066c0cc88e108b60e040cf837b015e242404b8b090fa30a7c148890c88b70e040cf819903360e140ce8ac9022a00ac58f810708b6238447b821903b202bc3e8890888b706740cc8ac9022a2c7c083802b0702067c1c280db08b626a44b0821903b202bc4fb87d1812e2c1222dc38106f60a7a0dcc381033e06640cd837b070a0dcc3f3845b1106238430b894f01b61fb44b081b915cd116e00386ef0332066c22d830102aa2b9409c86b58fd21a4222dc7e7033e066c3e8887908b62bbc35a87d594b21c6a3e8c7e70fc2185c3ea8aeb0fa21f5c15587d88fab1f9c30b8381033e0dec1c28373033a1f6c56088a100ae2b9c3f687d503b21f5a3edc7e70dde1f6c22d87f10fd61c6a3f9cedf13ad1fc635a8aee8fd33a1c1c946b581b639b230bc19f033a07bc01580571581116e3e88007000a13dc274819f03320674155810715c61ad40f7805703d62b04290852315fa116c57884470c2e00ac46546b5800a001c0ce81990556041c57187e90fa21fc41018ac1022a00e435a87fa8fe306741c0837b070a0dcc57387ed0fc91fae34f80930fd62b823f6c0db15a51fae002886c8fd306640ce894f01ce22e23f0c005033e06643f047d18fa21f9e0ce87e591921f7627b84f108611f463ee819f033a015c56084f709e21f9401587d08fcb13dc0cf84f10862226a3f1c19f033a26b4461802b11251f765758007000a06640ce87dd0556041c57182b315dd1f760f78005033e06640ce87dd10de22d43ec87e18496025c0578ae08fbb07bc27b838106f613c41c2837301b62b4c57381b90862286a3edc19f0336067443c88ab005623dc3ea824b0fae0aac0ec8aeb0fb3074452c86fe8faf06740cd88ab033223840038005020e24540738ae28fab066c0cc88e1033e21e400280af1212025c57047d1886226f23e7c19f0336019403488788f9b0f141df8ace8f970fcc2c1863b07c11dc620c89ae8243082409080568a6b0bcc17581ea88430f143008393084214d226ec011048e072a109c503042606d411d84dc8eb70f2c00d83b48b5b152417b85ad0545185e44280e710e5174613684110b15117617484690232233c062445988ba138c22c4595812e0d340c0459385da09c40ec821c8b0f0ba430244e189a20632259c017022111ce241842a88db11cc23583b688bf10a4211cecd0725108639f877c87ab0ffc1ef429984ea1a2c14c8688871714742a5434b8a423c22163c023058e07b21a3c44308510cf636a8740862f106416dc4c30805078620e8a80832f105c2c940cf80220fcc1238088813707ac1ac82eb008100ee4f5831703c2093c12a803b0dde026c57c8227047a099c0cb8027019d065e4f5831703c2093c12a803b0dde026c57c8227047a099c0cb82ef03d6148c067c42107a6033c0d28e1f192e33dc70a8c2707861d6a0cbc3170dde27ac04d8af903c2093c12a8227047a00ec13380cf08420b6c0f58523032d0b6e18b81e1049e09544f5809b044e08f401d86ef15f2099c06782da84cf0064007826705ea0bbc2c381c8864708f41134267809e108c52e41f987b20eda01dc31703c2094c12789eb0dde08040ec803b0369078604d8228820b1294334409b88420c5c4f586ef0136093c1298255044204140da803b06560cbc1858331061a076413381c5045e145428980cf0b2a07840fc426188363c2c1fa41f9834a30a46128c2d10322f820f0c1a503c211b464b80bb19ed07860d28cf5192a234c6c14105862e27ac0d28201020a05b41ea80cf01a6004453984ed083e1aa40e18513140e0d2a0b6c01904ce0bac2e8410593d60c5c0be8201020a0064007804e820b27ac18b817d040210840d28105002229cc0e1850305d607ac011802702d904a61e08742820b27ac18b817d084204a40118104825327ac18b817d0402069419181c505d60bdc14d81eb0a4614841e981e11846324c0948cf283c306940fc8261184230ac61483bf03c109860d2812904c107e60d28be11922326c0fc8c9886470c5c4f582010a0607ac16dc2c1020905f610082f505de070c0e280050b0d026e18b89eb0136089411e817d000a007c011802700320dfc067831713d6080416d81e70a06072417a810485b70dfc06789eb062e080421082ef032f0f4c0cb426199e233ec67c81f987860786300884a832f06946138c97025233da0bec9eb062e026c10084210dde06940f281e9146a0bac17782c10a0617540b6c3d3184e385470f8d43078604543f6412981761f2c3ed80310fa104160d28c2719ee325c4578d4281370894210831713d61bbc11d8235047a08fc0da833d06a20c441aa830f14fe185c08281e5003e008c00c80cf0b2a264404d81970806138427184c90cd205b409483d702f9065e04d831703ce14840f280190046007c53f84ed09ca13cc20a866902da04a422d817d84c2065c0be868704da07843f080971012200c40a87f5101e14ac194834683c3065c41c88170ff2)) (q (ReplayFast.packedGroup 6 0xdcc2ed86790c32167c32345db8c9606640cd88eb0ce602e40ce85db0bc6178448c810b01ce191c59c40b989d20dcc30f867b017121260cf8199110209b44bd48478332066c4be8131124d20d60cc819b1069210e0cc819b033a22a409888b290830584061483d928604bc4cd4735825e127c4ce46738332066c0ce88b7025e22b22e7c68505d211a439a8606817313c41bd861f0cd2067c0cc819b09f623cc41c8837112a02e4132826d128e28e452940b98336248c278837b0c3e19a452b849f065206644bc84bf069e0674463819f112a1a040c784fb070a20f41b584d30f921eb433985cd1082294c2cd85270172295429f8a41081e119c2e540b98336248c278837b0c3e19a452b849f0c4206644bc84bf033a231c0cf88950d021bbc0c785cf08d229343568609081e10143268a410172291c1d18ba29083063c2698791033a231c0cf889509ee0e0420885d10b96149c234861b14a920f60cc8979097e0674463819f112a1a0427b818f05ca0ba417089b514aa286441d8a53082220f440c8a4a907b149c2a2858b14821e3c23386ac907713ec1c285410b3520e60cc819b0c62189403948378332066c3118835962a25fa419c8150e920e72418c20d0a3a0bbe0f580550a9a0bbc093482f8e761cf47398ebb073a05ac215482d86ba096c290867c905709bc1244415801217d20fcc41503f111de23b812a905309540f448218106207240cc2f70b72187206ac27901a9205e02f8002902b068c0014415876e10541dc481383421c4c14b85011023157c2d548018b3a25223f6c5a10c911fa61f0841307c51f962cf865d0c8d1f8676e86d11d1e038c09b82888e731ce41c947cf84ae09440da44e5800e051c046428789c613941dc828707651ec61488737811e0e34144472b8602089a385c5131041185e114864904ae19f20e7c6d10de506f60068e7a8357167c32e86470c860d74395415386da0c44434885c809313c427b8431009101ae7738750809301243f683db08fe06ac0a981bd039e11fc3f683db009206ac0de83f7000e0014030838103320dec0ce8eaf0876110c0848b2500d62c7a0dec3f70702067c0cd837b070a0dcc757843b088606f40438ae715de01ae14f806a837b0e5c27b819909f60674002800702122b8c00683d1158a0f0440041ab80921fb41ed83f708fe06ac0a981bd039e3abc274819f033213c40ce843b088611045718afd0e161c34085849104960aac1668aeb14ee293c1df8af2839f1fb402483f7033e06640ce847f00ba073c385870d0496240c59e8eaf085610ec3a8810b1ce229b20e7c0490fda01741fb847f039e1ec458e41cf80921fb41ed83f709d20dcc23f848f0cf63abc27b839709d211541c0819f033213ec1b9819d08861fd448182cf0bee073c00a8051009e15141e741cf872e13dc27d83d1158a0f043e741bd83560e5c27b84fb000a001c00783d1100206f402e8397033e06640cd819d07821cdc0aa8903159a0c045658eaf0fca10ec0848ac4837b0f0456041ab833e066c008808682a713ec27487ed00920e5c201404989ee13a40cc819b09f6067423f81cf0092204c3f4880d004e148c3f081ab114210ac3ac871d02a60554005830113b2275c14a82ab03d6041c10281bd07b214241db8af708ae016c2ce8b1682a7073c0248813101a06ac3f683db0fba22840ce815301ae089c11f8af700b62b0c5808b0f022a0f9c46641ab8092073c40986170fc21fa4291802708fe0a4421589d90e9e1d641808e990e3a089c735822b055626c40d5461787020dec1c2837315ce016c582406b88561d3c7438e99033e0674148839510220e4c45f8891035e01ac1dd86169027067c0cc89028093073c3f683db033e066c043800510da067c0cd87ed07b6021c008808b045611fc0248b0510222c22024c1cf0fda0f6c0cd819f0116000427d84e90fda100c02f83db0336067c0438011000e022c115819908fe01241108155167620461488854809329fc02482ab1d86275a401c889005a22ea0e7cba50fda0f6c0cf819b070a0dcc1ea825b1626016c02f8af701162aa4382822b00022efc5b38803039d203e1c0819906e606740128107134a0422406c80d00b6017c572480d95c20174581480b9cde275c404c24b0091201e39c8390900b0c0414448038aa62d342478bd28573067c0ce800d05720142400c7cf01291ff622287828ff7111431647f9820e042c01284528d4b1a940e947f58882110c59a47f187ca11fc3c0456b852a15aa3f6c47f07be0f943c047eb8332067401180d7059a041a3f4caf100b62c2a3f3c44305661ee23f2c443056618b23f0caef00b62c223edc19f03323bca3e7c19f03361f3c44b806312591f6627b819f09f606741e780568faf067c0cc875e8573006c27b819f09f606741e782b900ad1f461e087a783e20b6239bcb4507822b1a35ac2910ad71e9c144445b958a07c458f43258c9a15aa15cc381070a087c00c821a812b067c04a87dd113505fe25f834f02fd06e61948656812b06743f28005000e06e4008800d033206743eb802b0fa2036c1c9873b1ce20ae4562810705561ad404a83251cde2b2a15cc1b9000a001c008800d0fa2036c3eb802b05722b2c35a8325833e066439b838103320dec3ec42b98fa2001400381b90022003422d80db07261d0437b808f064a) (ReplayFast.packedGroup 6 0x63c1bd84f10d5a1eac30285a50cd6191a0eec19b0262210c0cc819d0bc6169c489810b01ce2cc20ecc19b06f613c424b8929123e16bc3354179833e066c061813110ee210c0cc8367069e05d40b9834d069223cc48389131096178c49288470822117401581d911e9030e06184fb070a0c840ce80c3118e077452a846905d2136c0cd8923033e22540cc8979031e0dec278826d08221f1c360866b02f2058c0b24179833a231c0cf8895033225e40cd834f02ea05cc1a6834911e611744fc8a2905c600a40158593136905960bc841104da05942e5417984da05e23e3c26d05d20ca43e3817982f205dc1b586a710811f1e194849f082209b423482e90b96137c0ba817b1081077626d80c3033a231c0cd8923033e22540cc8979017213dc1c0818f06f613c40ee82e505ba0b844da8a29143220ec2f18a5311e61044362866b0c3210bc36085cd1482127c23389e08d8b16e452544db818613ec1c286870643165c52941dd81861e9419081dd033a231c0cd8923033e22540cc8979017213dc1c0818f06f613c41c2836b0e5a24d4353866d1e8a17ec52086c5136a00ac52584db0cd6187436085270a7e127c3b181fd14a6069c2088565018e278c03082488d8b030c3d2832103ba02e436247a5833225e40cd834f069223cc2f18a288643066c0618923033225e41bd84f106420ca450c88590d811b160ce88c70336248c0cf8895033225e427b818f06d61cb47a2866d148210bc26d8a4a8cdb1a9c25f44db8b4a16d4360849f0cad07760cf889504d209b44da883b14a5030e05c819f0332063c0cd8673018604bc18e888703ba135426d84d708c6119c2348995132e261c4cd82e70b4e23cc2df85e109a609a413689510cda26622f0c4f703320b94170895112ce16e421745bf89ee0e040cc87c90f8219bc2e686190b4a16d42df45a789d20dcc2f0867c85cf06640cd833f068a25bc2f188f283bb0664061812f033e221c18e86730702063c0cd837b03ba2544015826905ca169c479884b13321a1c2088701067e25bc2f1899b0a56058406380db0d8a259c3d285fb0c120b9c2d28f568e030b94134802b06d61a9c18145a78ce60b940cf8199025e221c134802b063a063c27d83850d020d141b581610d4e031c208870083bb0664061812f033e221c33980b9031e066c1bd84f103ba169c1b282dd05d20b844b7899b12ce20ec4cc84110bc623cc2e885cd0bce265c25d866f0f8e1ab439a88598b6e19aa2e8c199025e067c443831d09ee0e0447e861b140a1cd44ce85270b4a195c3de878b0ba1178e27483730bc619f22d3c0c3025e06640cd85a706820cfc1a2895b12de23cc0ecc1d910ab13a41b9864e83b30764274838106f613c41c283730cd219ac171821b0cfa17bc3bd464f8cfa193c33d45a7818604bc0cf8199110e13ec1c285a704da1c062cb89988b4f030c09781dd033e0664443831d0ce602e427b818f09a60dac3e086a7097e261c38089670b4e266c21785a50b6e1cd42dfc6571339169e061812f03321c044b38673033e221c0c781dd063a0dac35384bf130e19b44cc84d30f820dec27885a70cd616fc4ca47018186036c33945a781860c7409780b90332066c39a899d0ec6195c2d385650b4a259c38088d88cdb13ec1c285430b3512fe016840f0607058406341dd83321a1c34289991076266a061c19b06f613c406189450cd607742da893883bb13c41bd819b01862514334866b0b3e066447583430ce613ec1c28943097e166c4a0866d10aa0c6c18c8303120224442de850903ba23ec2958b8a83bb0e041c281b30436077411448558336067c43d826d08d20ba434285a509d2063c1b984d30f5a2152336c19b01862514278837b0c03216433445db8b3e192225fc4f106f619a4335859f0c920b8e27483730a7619f2061c199033623ac1a1819f10f619cc27d831f0bb6250c06185270cda11a4174868303360e040c7837b09a61eb430485a50b4e0a8c48840c38c960ba423482e30c8a1a0c0cd819f10f613a40c784fb070a0dcc2cd894104da134c1b587ad0d4e030c25f860681871f0432586450172030c32a8601178e193e2d086468187066c1c284fb0b3625043e087ad033e21ec20884690d06066447580b90dde063c2ab864f0cae137c2d381770eee030c36a8ea68c9f11a427483730c9e21562c384bf8b9a19f2171c6830336067c43d819911d602e4274818f09f60e141b98bcb05c619e447984bf10aa149c2cd894104da19c242ac199033623ac25f8683033e21ec0c7884b128209b420884d30b961eb43278608909713ec1c2859685c71a0c0cd819f10f6063c27d85cd05c6149c30387ad09a619b6132826d120228e44a042e38b9a02e45e586830336067c43d818f09f60e142cd8bbb128209b4295856509a623ec48087ad0c0a0b8c2d287011221176e18f86830c9606640cd88eb0686067c43d8673017213dc1c0818f09f60e142ed864511e6212c2cd861b0c3a25042e6826d0cda1f2426982e1122216e449c484b81722f2c0cd819f10f60664475884b1282158c2b289331202215456f802d005624bc2a288fa90ab067c27d84f1033a215442e85451dee013a42ec19f06f60e140ce805700a2085c7af4855802a005c58d81711671212e0cd819f10f6067441d853f11f6015c0158ade8bb7192c27b84e90702))) (q (q (ReplayFast.packedGroup 6 0x19cc05c85550336058c16e82e905c225bc2c389670bc623cc0b280730e6a20e43b187bf0f6a3c540ba84bb132e179c2de85d10bbd05d60cf81990186036c0978887031e1ab4208866f0bbe17342de416589ee0dec27888fd0b6e1fb43334163833e066406180db025e221c18e8673031e1a8c396836b0f1619b40b187010186036c097819912a2261c05c855509f60e142c485df0a8616620b1c19f0332030c06d812f110e0c7405c85550336102c20889330bbe15cc46c806d0735036e06180b9033e06640c7819b09f60e140ce8979118e22540b180db09de16bc2c3868508d205d43f2832111e60d3c0b2865514a505d60ce88c70b5e161c234868509de058c0cf8895033225e4061818f03360dec278866b14a61f1c136841102ca295c1a7817502e60d341a4866711e611744fc85750c6e00a4015802d136a290403e85928cd706644bc80c3017213a40cd84fb070a0dcc335834f11e6166433d867d0a321684782466b833a231c2d7858708d213bc06d8163033e225405c818f09f60e1432ac6550caf149c2cc46558d0a15543b5860914ae1eb42b884d304ca278a2d7c4ef01b6058c0cf8895033a231c06180b90aaa13dc1c0818f0f4a16bc55f861d0a4e182c52984bd0a7e26d402b802b15b516be06187a509de036c0b1819f112a06644bc80b90aaa063c0cd87e5064223cc34085af14a609b40b284d309ae1f04525865b0b6a295a277c19d118e0ba4170858714321b140ce88c705d2161c16e8575017213dc27740db86f616940ce88c70702036c1518a1882c7058c06146538cb6102c532460b84da10443c646058ade20da300c4110eea1c622ddc40b00de1ccc3a583e88b2b030c2f480b90fca16942aa81990336165447985bb0b6a247a2ddc1990336237c1a784b9033e21dc42184f70702067441a8837092e194c3da87bd1e2a1e2c33785cd0c36149c38c89250a8214fc2dd88f48bd302e43f285a50186155427b8381033e06640cd819d026e04f443a88a70b2a23cc31884b7068a17a4478831f0caa1ed43de8f150f1619bc2e6861b0a4e1c6447685410a7e16ec46b45e98332066c2da88e68bbf06640cd8941025e26622dec0c309ee0e0430d8673033e06742a0853f00ae16f456b802b006222722dec199033623ec09789508b5f16bc27b83810c36067c44a819d118e150429f89b50b77015c0158ad68b5f13ec1c2860b0b31165627483730cf2177c40045878186161c52a4073818606640cd80728b170d1433745878332066c41e4575818606640cd8a2912d204c448945658eae16aa2b1c3cf00a1136e2ba88d4899b148428444bf8c8e19142d084cc890b09b4208877888fb0fcc1f04325892e18ac242432189d20dcc33d41d98a1a182c2a441b9888222920c0c553064905e60bc862b0c4a267a0bcc98112f1030e0cc819b02b22d3205cc199033605645a681990336030c0bc813d026e067445384e906e602e40ec867d0bda17bc08588e911ba03ac59840b981720dec27881b90cd60604278837b0cd62152171c19b03320674453846308d223a42d388ee837306e40cd80c302f204f40cf8199026e21d442588ed082209b4343819d114e02e40c785a505c623c424b831f0cae1efc356846308d2239c47488ef0b72169c46d88f305c211f2171c0c302f204f409b819b033216bc47341b9818605e409e819b033204dc274837b09e20dcc25a84b711d223cc33e867b0bd217b428486470cd616ec4734179833e066427d838502f222040dc84110b2e25ea0dcc1b903b302e41bd84f10c0206020dcc0c3108606e4423846905d20b8c0cc819b02f2237c09a849901721bbc274818f06f613ec278838506e6076435687ab0f7e165c33e897b0b9a18142d2866b106a1d8c2ab8e84860705ec18141d9818606640bc8843096a25dc0cc819b11be13a41bd84f106e619f433d85ed0bd2191c284866b0b7a07720dcc2e3033205e4061819b064207640dc84b5096e25dc2d388f285c706640bc819b06f613ec27883850d0e1a04341897b11e625fc2cd82e30cd507660cc81790336237c061884309ee119c4ba8971097e076440c81dc83b30764424819912f60c840cf88810a4e15144a6802b018e1a9c3c7858a897f06640cf88810336237c27d84f100c201bc1fa897283b313ec1c281d8864306640cf888109f60e14208840f12f625c40ecc53f0b3506e60618199033605e446f8499033e2204421818f09f60e1435684df0f7e05ec0dc897b0b3620ec29f894d12e209a425f41b9818606640cd817911be12640cf8881108602e41bd84f104da06e42d2866b106a1d8c2b1856512e623640ec81dd81b6257a0ecc199033e22041c0837b03b20184063802b055206cc4a641d989f613c41fa41b98332066c46f837b09e206e44bf866b0b6a25d20bcc17909e20dec3008179017206063228bd282f3066c061813109f60e140bc8597124905e60618131033605e4483819f10ee12e442184e906f613c41b9867d0cf607742e685a1108e11a41908497125219ac2d281d90b0e17b42f787a11242244c37580ed0b2905e60bc80c3097204c442184e903360dec278838506e619f433d85cd0b42077442384690642125c494866b0b4a07642c385ed105a17bc3d089210122244c37580ed03010c86061884308d20ba40cf819b026221dc20886870972) (ReplayFast.packedGroup 6 0x66c09e88a705d2067c43a86850172063c039849511c615bc2bd88ed11b209b418d867080e702e4061806d005a04dc09e806f068a12dc318808b033206740cd88a708d21a140c7879a80df066c0cf819910ea102c20888e30ade23b2016c08b0d0a01b406180b90aaa067c0cc818f0336210c234806f0b4a1f9403981310932220419088f3096e02fc016840f02ee0314356836904ca1efc32d88d90ae220d205fc06d0332066c06180b900de1f940398131064223cc25b819f11021264045884308d21a142aa818f0b7601b40618073026206640cd80b900de1f9419088f3096e12642d2808b10860ba423486850aaa13ec1c28973017e03142b788350cae1daa062c199033e22040c7897b109210440b240bf833225c40cf888108d21a1427b84fb005200ac4a6816307b101ce061806d10861bbc0cf8199033621dc46f813b00e600b405f849513e102fe03680c30332066c46f86ef033e21dc421807302761a7c016802b017201bc3f2832111e60d3c25c85a501160ba423486850aaa063c05f80c50f561eb435684d30816104448e89250ae615bc23040c58efa0ba42348685031e18242428532817f066c0cf8877018601b44218073005a246c01588f50332237c05c806f0fca0c84479834f0972022c23486850aaa063c136826504be02fc49288ff120e1cc435685430ae21c843df88350eba0312039c1990336030c05c806f0fca0c84479806d11be12e40cf88770b4a022c42182e908d21a142aa818f018e036c492807306d2099447f85730ae22474329883480e7066c0c78843033e21dc0cc88df0972036c492834f00e6102c0d486051239036e136841100e5031e0cd80c3017201b424b8495106a2474060c57b044d01be03680c30902067c0cd806d01860304098887700de249425c808b108611a434280b90aaa063c24240c580da030c09d808b10860ba43778381070a00a410e85930d3e07342ba871b01ce0a2415e406f833601b406180c1026212e4045884308d21a1405c84e90332063c1b981dd018a23d406d84df0d5a05ec3df81fd11fe031c48e856f02e601bc41a41fd83ba066c2aa838106f615c441a875d1e7e242a063c19f033621dc27b84fb04ca01c40638029005a246c2a183d882e707742aa819b0ae615bc23086591069036e03680c3018204c40cd80c511ea067c43b840f1236150c06d40c58172030c036813103ba067c0cd88770972022c42182e908d21a142748199031e0dcc062840b123a15bc41a817300df187c311806e82e704c40cd819f10ee063c42184b903ba0314205891d0ade20d42b98461005609a42aa81a90cb205cc3dd86df023107760cd8497092a20d42b7891c818b00ac134807380e6137c0bd80c48353067c0cd88770aaa063c26c840b123a15cc2b78461106a134c3e0865882f314ac38c40c1818601b40cc819b0182237a0b1c199033e22040c785270a86058a0bbc02d081e059618184de82c718044bd40db89f60e142cc408b80da030c0458131033204dc4be819d1166036c4ba85b903b9036e061806d011604dc060c131033213dc278843912e9022e03680c301b6165404580c1033613dc2788439123d03061c084f700da165430e852701821734061819f0332066c0ce813d10ea229c0b188d700560594476853f00ae2b5a0b2c199033a066c061806d027a229c0cf8875005609a4172813f01721554377818f0d0e104438c87850f1e1e4478a86a70e0e031c0fe8edd1d121b4435d816505c623cc318858a82cb1ab424a8ea7035201da045c0c300da036c1c084f70b2a187429380b90aaa022c21781650dde067c0cc818f0336210c43b88df124a246c09d84b90d0e104438c84670f1e1ab424a8ed682cb0e0427b806d0b2a187429380c301721554377819f0332063c0cd819d027e04f443a88a711da238434384110e32119c3c580030e82058c3a284950729058e03680c30332066c25b84b511e6169c47440db8332066c423813d11dd030603684f70702165430c408b80da13dc1c0819b0116249c2ca84bc811701b406184f7070206640cd813d11de17a425e407382e205dc363811880db066c03687dd127101be33d88f280db030c05c85550dde067c0cc80db0ce604bc443816500de058c1b2830506820b9c2c3846900da01cc39a87630f761ef43e086df0d56022c181811902c2101405180c08117030c06d812f0332067c443867302ca01bc0b180b90aaa0c14036873500e61d8c3df866d130e1ef43c5834112b60cfc4b78029005625442c985270a861c642ef406d8186036c339812f02ca01bc0b1819903360d14479834112b60cfc4b7819f110e0c7405c85550116177c03688d90aee13a41b981758cf619f42f78f0880db104403682310e1e1d9c3538787018e1634014802b0a4e164c4a8408b89d213ec1c283730ada166433d87b70cf901be0cf81990186036c09788870172066c34386830bbe26742b785711312022c0378aba82cb067c0cc80c301b604bc44380b909d2066c1b9826504da23642ef85710c9e067c0cc80c301b604bc443826d0bbe02e40cd826511b215cc4c4806f0ae201cc32281790ede2bfa0b1c1990186036c097831d0ce6063c0cd837b09e2058c26a84d708c611a42338997132a161c4c385a70bc223cc26985bf0c3e20e42da866682c7066406180db025e)) (q (ReplayFast.packedGroup 6 0x49445f458786b606321d1c3a30b0e162a2c6c27301a5137626e829119f1162e1d189d30aa106fe0d781bf0de516261ae867a8b0f09d42a8445d82be0232182c419080507ee22e830503f514a60918115117d0c161828d1888c31bdc38e853e860b009c66f850309ba0c1428b84610e821cf437b8761035e023c2d581ef0456192c0f483f30532160a182c50b09ba009c28183050e821cf439f86f70e3a1d840d7881303de14a467a430589ba0c12230c4dd004e140c1ca839307ca0eec0bc83b5087611843a7842888c3140c74c8757035e023c2d581ef0456192c0f4868b0b050c1628580270a060e541c983e507760f841ef847f07f21b2437a8797035e16a40f785ff03d22a042a841fb9a3210d422e8cdf08c2145c1f9847d08fe07ec67f829708561d3c131ce991d0e1d5c0d783930a5e16a20fdc5170aaa06840e684dd143a161c4ec830508562ba4314831f0e9e126c32c8e991d0e1d5c3dd81af011e0e4c2d485fb04c60f041df81fa8b0f33cc2b4c42b077e108a230cd030a16117466f81a10a0613742b4802319ee0c1423081eb055615de73585758e3615be39f8ec10adb0e54181c303085511860f7820d04d62b4c23083c117f115a617e8cc88a87228c2d5453f835e07bc294ca711cd513e63a787591d3213be38e87b089cf06843bb86f703e2271c25b86c289c3052c1f044df87820e4a255c4ab076d13761498cf689b700941e3844b076d118e37a81ae88bb33ac66f84630a1611f4686847f08561d445548e7108b9118e68c81a3060a145c68884630aa634741b58d190a0a0f841f28703072a191c3a083010e3a1cbc67b44638a16344423f842b0e9e3a1c231839489b30fcc54b847d0986100c27684190295135e137825a87b3140439f8ebf08fe0f6226ac1130071134e1df84c591a20e4a25ec00d1da112ee1d0842782d6109a25cc1f1138e074c25bc22b157912d61df8164895710ec4d144a980360f2c1db44978526272a24ac451086f00941db4435886e13ac21a4463852e3a643ab8462890b0c4c32444818526119e2338461072a1d0439e86f70ec22044047446783423a743bb89550ec21bdc231c5ab0ad2023a230c5610aba023c2d587610de511761258a5a885f1ec467944119dda103e518840b901239ba202c28913b21c6c23f873f07b31b2c1f043ad87820e6e417839286d709045214369860e120c316436787e61dbc12284e486cb0fc41194363892200b21a7c29306910d3656c85a886930c1c24189d8868b213c1f1434189c61242190c3df06371fc41f143198eb211ca182cebf12aa0c0e23f83e507c10bf622182e788521d443a78e731d0e0e540a683a08427003c10942e5834a0eb2117c23d045d0b8e0d28f2c85c30d4416942dd8a0e16b2063c4a9018d0af60ca85ce854f069440b42678406099a14ec1a10d3d09b6129898281ab035427c4269946a29fa132c24f120901b6234806c83b314640ec425f803e20a2118c23f0e1507fe28c82a683fb127c3b1408b8046022a038c51300e1077619c88208367148c39141a98a361d6a0c7c51309b905ee1af84e082f3148c555417788de139a093c2fd024d05d61ab84c482e7008c4f74165943e11044474163878a0e4a06dc1eb03da08040ff89be818f10c427983f4818b0cec25586688187148c28440c18a2a0a740e240bf852206ba05cc37106fe0b3a045c521059a07b2039c3310c72199a038c011048e071a037c37f06f20a7a036c2e90c0d00b6274819903360dcc061807311e6193c0cc819b018601cc479806d005a04f409b80b900e201bc25a88e901160c8431b85090aee089a045c4e906e617b433e40718c3e0c82037c1990336030c03988f3011601b40168137033a04f44538469033e21d434280b90aaa13a40c78373017e0d8c19f88dd018a01bc47886590f7e1ab420288e5097e19ea037c0b901161a14061806d005a04dc09e8199033a066c4538469017e0d8c03988f3067e2374062806f0e220d9c0cf88750aaa13a41b980c111c601c446c857702e901c60388230818b06640cd8497092a23c447184e906e619ec33e85ef09b502fe0cc819b018601cc479808b00da00b409b819d027a229c1748469033e21d434280b90aaa13dc274818f09f60dcc05f80c511b20c6c0378497092a23c4471856f11da182c293852911c219ec33e84db0a3e0f3a037c7c10aaa06640c7819b09be196403788f0818b066c0cf819910ea063c06284df08161044471857311d903160cc819b018d02fe04580c300da00b409b8199033a066c09e88a705d2067c43a86850172063c06288d9017e031e24b849511e215ec47140bf8186066c0cc806d005a04f40c7808b0d0a04dc0cf8875033a229c17480c511b201cc4798469017215542748381070a0dcc05f88f100de1d143c585710aee23b4136860102f2172c29388d7063219ec33e88db0c6e06cc28485210435031618d826509a502fe04580c300da00b409b8199033a066c09e88a705d211a40cf88750d0a02e42aa818f063e196426987bf04da099435688ed11b2102c2b988e280e7022c061806d005a04dc0cc819d033604f445382e908d2067c43a8685017215540c78631096e0d1403988f1092e0c7c32c87bf0f821ab4269840b0822099447188ed0ae62362039c02d068a01b425b86310116030c09b8199033a) (ReplayFast.packedGroup 6 0xa5c2338d8301ae350239bcd4501ae361a043c08718f2325438c8c988c6b1d0c39b82fd010e1ab43b5843500761dac3a285131a7e06c47108db701ae0a5c6c081690c691dae288803b0e891d8e1f38ed88e8b387469f83e701ae3b5c02e8d808e270174001422d845a1c4a3a1c7450e860ce428782fd1a66035c3b187348ecf0a5431ac161121d05a60b4832f0c691d163a183390a1e1d1232ac5150a2614142478a9306260f8411d86548ec701746b54427884e1d76159875b8dfe1c6c405474b80be19e23a2c08718fd1d0e356873705fa1cd402e872f8e5e365a39bc6ad010e32b239ac1a502933b5c00181488e67016c001416b834a110c0b546238c4610aa398c05d0d3d1cbe06b8d528e5b1c6c1444703877e3bd439f87028e47092c1fb80a2845f0acc208408d8a160fcc54b847d048a1dbc55484e509861a2c04687cb092105b63828273047a001c12d85ed045e05b415f82a28b770a542dd4411834610443bb472185261c2a38cc29708cd1c4624783e28be71414281860d0be51c3e14882b303e22a7c0d7407587ca01d41ce470b8dea1c6c39b4707877e1d243a08703873a0534501408d800e0fc41f084a701191c0600484808ddf154c74246eb83e606ba36fc03b0a011b260f986f50dfe1b160d684b714b51b0e40b86708d831c6c37a87b08d271b0c38e81ef113e0a22335c1f30d8918de0f682ed03d1109e2218ef51d82109c31c43bd93761c5a043c32107ee134c17e8321010e143c28983bd1aa6035c01d83d91a1a393c00385531cb208f4112836b0cd5126623f89d8877b021c28783bd01ae00ec70f83031b2d0ef617e80870a1e354a181c05f054e073e76b81498eb20c0a043c397010e02440a481cf0c6e149c1f28397010e00ec360878306420e5476b8441088610f41fb87410e7a017c36a8ebb0ec218b421584c5077a1a4c06b8d6d052a038c24c80e08d270e5439e8ebb08561d843a086d50f0610f422184411a6a1a4c14a80e3093316a424c82bc8d8f120c2a98ebe8d8b0acc0ea46c180760fcc1f286c1072a1d0439e873f0dee1c74001876100be1b1406b86c710261ec46c146c78f62361a362c6c510261ec46a046c58f623512360c3e5151505ae73c816b05c51ab61df839a8d570b0c0f646a781ca036234ec2a70ce11a1600186718e921d6425d462d8d4e359a15ccd6901ae34c20e7c50d039e1a741f28670839f0f9433883bf1c3e0f9433883bb0c5a0024003829104d60e540f7874100aa1b5408980e081ef361406b8d42810f021c0e7868501ee0c8428683e507ee0ae43a1862d87820efc61c42b98a1a0fdc1f282b90e85120643684808573032420083f707ca002400383bb0572014c1b281ef01f209ac0358a228903140c12a863304be28fc37440f78d0a021c07b832107e60f941fb81290c5a12046208293072a1d04351c6f70e3a1cda240c481188d1a1604386a30d091a9e06b8d2c8d470c84286869d07ee0f943a1469d877e372a342c08707ca03dc60b83c10ce320bc1c8460b9a66035c6b545339ba2154c6ee40878c16073c28680870a6515a612a82248a670f8423f853307c211fc2b48c38810f0324043460b81ee0f8423f83df07ee182c338868507c211fc27c842a8d0b1ce41e083bf184a142c6114671807618b43388533188d19c614986848c5b1964613460b982e14ce1e08738839f073c681433989f210ac23f83e107ca0ce41ca44ef8ea218b4217c6d7079b04e407a41cf839e07ea19cc741060b1bdc27741cf82920f943f883e307ee337c1ca87410dee1c74544850d085d053e74e8f691d323a3c3d8414987be0f842618305010d02262ac8532810f001c0a48089010e0ce430540f78012001c07b80d703f603240a483e50c6e19c4089819d029e0f8c2008365079a014c0f7869d1b86073c70b826b852209aa34ec69d039e1e0c1358443052235120e7c297039d1a763498a8b1a691a4e3c1839508861d0469686d5052a03820a7c00907b6053c0584149800e0f840a480868d0f1934512468588563afc574874f0abe2aca07bc0d901ee07ea33cc0030fc219ce3ac842a81ef002406486570c6e19c40ce80f7023a02c420083648ce300240038aac8caf032400383e10cae0e62337c48b0805073e07081cf1419159e43f8567072119b61e0839c8cd702ac042465b867a0e5232cc3c10989195e25380868cab1c0c32346538aa638ea327c115078a058c55a80388c73110c1d0463787e6145a318c3e51415188e09a80e280d7110c03583468c3b1a4c0b1435b81620d6c0c4439f877e0e4c7a6839e8acf159c299439f88860e7a305cf270106129c1f0460988d610c2042c085011212bc7934607846e089a302c1b51e3e115627b84548747009c0d4820d151a07ac0bb83a28c030d9411983f907bd17ee1f183df0982128c24845ef87fa0d922f6c085125602322f4c19b033e02122f1c7570bc300ec7b442bf86660afa211c3470782108a1c4c3890739177e758842883f706c40fd45d18d3a02322e7c3c113e10fb61a881b486cb0fb41b245cb86a20d4c53f45bf865e3c9a2dec63b0662199a210c1f7084116ee3ea82888b73008c1608a9b03d516d673580eb01c116be0da82c30b4d16b600c81ea8b4f08240f54595942e257407488bc8b273b7c144458b8b16259407388c08b1703b407588b0824b))))) (q (q (q (ReplayFast.packedGroup 6 0x103e3cd85150a1e38da174c2e90672023604380dd025a023428985151c7a10d414a845d194205a40b0805d121e164c0e0872a811b021c06e812d1b82144404681b1086a192463d81690ecd102614a8dc485d30ce4174433f8e2a1d5c3ca42e9810e03742aa852705d2145c19f82950cb61174651433f81ba204a174c0dd010e14546e1414785221b0427c86d30cf210aa048c0870122352c06ec2e901ba051c02f84fe863f0df402680ad01150ba606e809101ed037620787c90122140c3dd8791082a1b5438e87970fc2169414a89310b5610d407180e101ba0a242d482e9067e11a4180849f063e1a0c1148227104202f4184861f0c4a289c08cc35d14f102f639387250dc210242a3811902ce02f40308771112120860e081b08ed71dac69a47e18f9202443f080d71ad614546d147e1904234ca22ec007047a0c8c18082890e361b4c39f80e308ba0e522d3c2c10b4d164e0d282950b2501361668451009a12523e4c8290fc21f22026c1eb009a042a3f0c5150fc21eec1538d188f931f843e4805f0672337a414c2950f921e443dd871b0daa04ca3e4c1a50f91208628a8d5c8f3f2aa43cf876e8fe70acc3f94819878a27c2409c0871c851fb614a82e48f8f0afc29a829e88bb0f9422e47018e0214442858e368e0338cc2868e3c8be7123c23e440f8f221b02131c03b0005051e01d87c88123098c289840f0fc202443e38cf50be61eec36a8701028d1f1e20787bb0076000c02d8147812203940a380d88f67123c1f041478fc214542898147196117ce207803b0fc2145428980911a26389c3f687351b3e016c0a38cb2881f021c28a8513012238f404880871c2600ec07280d9052a16d41ec83e50ca60f842478e4082db093c0b64263881e17cc131424d93461cfc12646c583e61b12390c4b70359098e13187e119ae024466e85110f761b54670808d18a61c0614a85b501c601a439a42638e02142c28887bb0daa15bc37a81a10fc20ce467c87c719e61374047826301c6019c34847018fc2024419c8cf48cf70c343d945f3881e17cc33d808d00761eec001805b18fd19ee0488dd0890b218424245f3881e17cc046850b0a221c040d083210ade1eec1fc86f50f2e000c03f805b067219ec0d88c99052e28342d4852b14411c060d087bb0672000c02d8c928be7024419c8e24890b123c242440f8e42024404385f30a16103c67887011b69204619c8dc28e031c047088de10ade1b22390c0910076021c2f985110a16023432487211b6a3844648829700b6098c3484721810e0ce439a805b18f519266e283391c2d17ce6e083391c2516be2b7872082db094c2d7409182da024440884ff8fc233da0bdc22b00ba01da048c7f10aa613fc0b680e50122202c40887bb000605ec06c86551c5905ee3dd86f70f220c843cb85550a0a03646dd8001192e38b4409848f06260eac71486490f66054c0bd85f310c120460438e1480ef0f9c0b08077072900060038aef000217a2405c3e700b63b5a3f8c03b07b11fb640b87ba8fc3140c3eec0090f411f5602f8817039d1f2e2f7848b090e18023e4c0030f750e8e1d184a88f8f07ec62b47c180be33c20a2c14501da275a373c6e7028905b60b686fb852a16d41f286fb052a16d40d2842b15d23aec2ae8e9c8b6b1e0c1ca87410daa1c742da47bd844a1e7e1808a088753111415b879f07511eee28187ad8012135a2f7c3e30bde0f823a1c44907920eda294c1711e2210aa0a3c23d06460dd40a38224895714a460a440f86721eb20b6c4ab0f761e4437f80e501b2145432a816d1c0a399c2a9840e82db0c841ff80d90a2a143c3a18bcd197209a411e832306ea051e0a3816c8f77021c28a8e428f6b1f5c1a247a187fe1f5c42b470587be13c427d819b033e1c141fa472390ae1c8c13444d78eb21d0426b47918a06002439f8ec109af283c1c944ab867215543c887ad0f420c841ff80e501b2145c2558533091e2a4c1d583130f66054c26b479186721e8419083390f5a0ff438080e501b2155428b84ab0a66123c54983130f66054c3c883e08e870c841fe83f90e0203642aa8503001201841f38783072a10ec3a0873d076e1c7475d842b08fe0f8413083f509e212bc1348253049e06340ac83010616275c0da82ab0b4d12ae0d28503001212ac3a145f387fa0fe42f947ad810e370a255c3bb09551eae5b3834519bd1a261f1868907bd1e3666f8b670f191e9609d842c8f4314346ec479b9b7e14346e2440f8566103a297c52f03590e361c689d68f2307740c681588d130f6c344884f03651e3e1e38449076d1e361ea83ff10a119ee28180090fde11b4218434587aa0ffc3448345036517ce3c6848f091219ec11984490be51e361fe83e106ca11242f98a7915260c4c3c5c1dd02b11e1e01d8ebe8f0b0acc3bcc69f0eb51dd618882288ed7035c6b6474b834a1d2a33cc0e3026a19e23a2c66b1d46275a353c12d0d4d1d0e0d28aa681bb064c0ca80dc80db01b442981188267038c09982888cb70f9c32d8ea689cb08f42728322829f06940a7435b86b602ca39bc03b1dad1afe40a870680ef1afc03b46358522068431a47038e061b22342c4cf031118d634f870a8c5b1e5c37a881288cf017434240878e8618d4287850b0a1a021c17e803b08ce01743488ed70d9a0f9c7538e27052e36e2233c62d0e6e) (q (ReplayFast.packedGroup 6 0x2d9c1da8743182e045401a80e1052a1e3c6e64035834a002408a861d078a193c070803503de1e9404980ef03d5113e1ac80870d5d0d6600484d705ba03940d28033010e001c2998d1106b209bc001805b089e191c3cd8c3f078a393a394c7290e591abe00386ae824b0394014811502491e96148829519c11e765ba87788d5f1de411f837b07021aba3c8cc3b15b6026a16ec00905b91df600184d68ecf147c3b34729834a1a7a323cdd31786207c659444f9796375c40f8cb6877306943f94145834a3a2476e82e31e1a3a3c0a243b58a3e002439283b507720f8c1ef844f054904de28f8647026d0b7614882dd09ad156e1488348826f147c2ad84950776021c28485a10b3a1f743be8729001200cc3ce8791052a135c1c986d50e3a1cf407182891d7604dc2154791810e1e423cec72908ba345a3bec0d70066021c6ce877d0f362d443bc8d6c8f37002414a84d707261c7439e82891d761d84215862b0b551df606b877c8f232f643bc8dde8efb021c6b88b550ef3001c11f87d28ab714c428f8087001214242ce855b01b21ce420a83f907fa354c59887050f1e08ca2adc5270e72021c00384150ab634ca39cc0331ab11ca624187388e4b0fe41fe870504650d8e1b984f106f60c541b1470b846609a41f7824f04a60f840da84a504861612026c51f0012035c026470587de12241f046e7852a0d222e9c73f02c5156e57a823f0d1e072a298c08707b3147c784424d88ea10c20d0ceed0dee1b12019c24d0a36147c29186e7006606846f38e2b1c3e07cc2b783d90dea1bfc3be81ad0456156c2b082250a621e0c12585d303a11bee40b8cf68dcf0ce4019456d8eb21d042b641bf856a07cc0df464780120c1426b4091856e0242258c313091e12c425f462d9dda1b7467b8de70c8e38aa126c6e70066021c284856f049a154c3168e2d0b3e38a2126c03303420932373c7ad060a00ca372cd3b01ae35e2360c6e50c65197e3d289c88a03017c0b885011db9185e39483088aab0aac085453f80be05c43738edc85bb1c7437b80090a7d00ce32f8dbb05ba197c019851f0a46141c2aa8ddb1b5e0ad436085330b26337c1ff83d507c60f9424586170729164e0d285928c2f1d0439e871d054e3aec74f8cdf08560c0423f86168d8306941ec46799706207c647465f85ba04b406c803300ee148c2aa8087067a040436046498ea21d64738871d03aa24fc530459380be1de216ec0330a3e148c16e8dbb1bb6182c2c98dae8a8f10a4760875a85bb00cc291808705ba151c07b84450f060f9c32481a30679192616e8547006603dc22284290ea239c436b87590f060f9c1f28523010e0f5419e86490c8f27244e1809d0005151e16e80330a46021c2a384450f0610a41f38ec10eba0cf22a3c1a5010e1c2c1f383950e7a3aec215847f07c60ffc405870085bb00cc28f85230a0e155404380071c0e369406b8d5f1c560b942a98e690626123c19186fb0c8e1fa41f083f50cbe3992019c03b0f5a0b740198009102e1e32280c6d901e913e66b780d71a6d0b7601985550c1635ac6dd8501034a151a019c4f905ba00ca23dcb07103e315219ecb7d103e322a193c70510ad0b7601d841507fe19e2019c033007610541ff808719d62df440f880b191503c63c8833d02c500ce0038009010e09bc01d8555082a0fe41ff87ad0a1209944e982dd01e20c9c0198ad117ee207c4058be4864f1eb436a80870f222b5c5fd881f10162f9a078c41507fe03c216ec09b040a0dec16e81c881e3021c39240338dba1b5435c80870012001c08a800301c2037c146815f039207bc23d80330776018c1db843b0f0603c41f28093064e316a3c8c087000e1e4203bc087000e017403b4793888a177c534426f914209ba3c8c1150c9e24fc07043598012001c1ac4767834a0932370c2e919bd17a669c80d71ae113e627c85e90dc11c9e6a480d71b151b860d1808700121e8437087258e02202c385c70b01ae2d3440f8c768e172cc440f8c688e03332406b8cd28dc300243d086c1834619e203bc65b0f3a01da33cc0870ec61f54324cb13103e317a2f4c5e909f1189602e805f18bd17a60d185e9049a154c2da8e2c8bd3039404385090ef603642d0848f07c20f943c184451c56012c73245b5810e002400382b309ae3bb438e89e680970024159804b09ad164e3ae84450f2513e627c860b09f235ac0d185550a02151e299824c8a0336ec043848f0a120f842cf83e51bb213fe14a85b4849b0024126850089f3068c6dd841507fe0c0c66f445d854e135a081c10303d503162e380c50b85088e0da87cf061e088a177c20d05dd0d66102809b03d607240e387ff06e613ec1c082a314720764169426f83762a741018a3703d6072413783590a6a06d220dc295104d0df655b81d48137284c10281c90136071a172c1a51d6e0b921abc64106ae19f21a2c4ad07e90c7e40f823d0bd10ba6004886d06890b9615982e5127e075209ac2b50eb5040600483ff0fae0f541f1881f09460fd420d841f076604043af404d809a022c18f837d099e29f206ec3071459024669482b31af502361598e76810f024406b80dd010e363c043808d01ba3852046c0dd010e0ba422e8701011a0a5438584f90da610ac0718135026e164a22ec339010e037420782950cb613fc287845d193d13fe04380dd1b85) (ReplayFast.packedGroup 6 0x4b4000832107c2130c1238491092613ac25284a708a6093422081748c43395428e81eb041a311a1ccc3990ab6193c2a980870c410e662058483060e1da4340812d0076156c327855308560d243a78759051a3a1c389881707260e541df83c107ca021c12686470732310c65a86570ecd0e6602586611902338c1cc8c1a8c8f14ec6e5804b1c9d093612686c50c8e3752362c04b022e3202126c59d049919e633c8db28d0304b4043855b0c9e154c3738dd90096397a327c4830f0d18863278dae86cb0024064865706ca10040c380b0822f091408b46138a3a026a2e8cbab0b27207c65341378a3a04da2bbcd4f0a7e341a266c59d099912c63748255065a089418a822b10fa09b2242c63304be219c4a5444f9b8e226415b8368882b0adc3fd440b8816120c215874f1d0e0e541f287531e1a04b401d8001010e0f841ef84c3092213c4227881f0d8e384c20a8ca0889f00ec00086c71c26156c6e0404b8ef208fc0254415860e050a205c48308561d3c743812d00760004043839506420f941f084c3092213c425287790b0a091416e8c910ab631ea1f4cdf116e21de46d543b5974238cc3bc8dbe86832eac1a08e3e848f128412343418ef2371a123c341086105d642d8a8f126e3a740b0855d07d21d343df81fd0c4218a454881751491075e0d187d4800300d400085230a36075c6f38dbb0ade091a1abc4a509210d0e0a482dd00be318a14cc48507550a3e1ab865d13e5075e04381d700660c6c043803b171e33d440f8c9500b60522123c6f50dfe1b1470f40ff89621a7a000c0ff006a021c12385090532039406c83430b4600243d0803b0f5a18b420a83f907fa1eb401d8087051e000c02d80010c2601fc34d8c9686870eac1898a93082a218424783e10af6191214cc035053200243d0803b0df61eb216ec05d029103fe0438f09006a091c40080ff025a1abc06c84950f5a0eec36a83930e7a3aec215847308fe38c46de847d052e3a9c64e40ff810e091c400803500121abc3d686f71dda03fc14c80e501b22e4c6f38dbb076a1b143c78e1e853300d407b40ff806a091c40080870d5e1eb437b8f090012013406c8243172638a46dd8705076a0a5c333878f01fd090e121830b044d091e01a80331c49063e23e83f3048e17440c7427d883209f4069428f87fe33da12ec22b03571ef411341918cba09320bfc47f0285045e1f9858481ff06bc04781ef04560a640f4403585ba0c9c01a4093852215da01ac33905ba024c01a81170a0e376c15a873302fe04b406c85a5052a24c421a81b10e3628543698ec101fe038c215813112c505fe16e82b50b26113c049803500660c6c1908cdd19c233941fe81aa822f0b7404980351bb60ad400484d71dda1c74079c40b1d3d027615981a5088a10a43a887590dae39c43c4871d0006272407989c303aa17645308a6903220d0c08b809d04ba1a040bf828f0dd9197e32f8e9f0602089c114822b049606b47788a628cbf1c5c38a8e711d321c8453144638ade118a258c4450db63b0432f446d80be0c1c1dc43b78e36298216ec33905ba024c6d741ab810e19740d58301049a0a3424c835686cf11142ef89b2835706ac114424d8b92170c3f7824c85d31a8c26b42dd8e5a00d4049852301ca0b7406c82e906ce111421487590e3a29a4180822904a6089c15b8e6b051a1d3c74387510dae021c28481a50012001c20a8783072621841f283bb076e132422b8471031a11b423783e10962168c2e2833b020a1dbc3b880510dc2000c079805b022a2f7a1b3c1a5006600246ea8ce30efa016c1b38c80827b111415b81a51dba0b8c36c8e8f01ea04f4534469b848a0fcc2c046138a46002434d861303d61c2c11982f10a6a1fbc33085c48c271a241fe83f90a46184a39cc2b7088a0da214cc2990afd1cce049860a8c271a6c30983c70a991cb6049872d0a460b74004845d0f551cb629182dd0c151a6e1348253049e148c004820b0e1606d4309846d057e198e33185c4820334ac06b8d648127040404983278ade1d72049c101010e0c9c29181d7006a06940198e03088a0c6c21480930d35040604383270a46075c01980871ab2035c0808d9d060634420ebc7790fae075a327cb7d0ef237fa181c1a506051926787814286af19741ab87e486370ffc18d83d48b6b19742e44327806a069401980870012001c3d0864901ca193c3d680d9064e000c2da809396f233a440f8092864f00243d08035010e1424327832707fa001c1378265026e1cb4134825310c2063425885a30d522be418581b48c9f00d40438009000e1de40eb84e90c9d192604380090f421ce406b80ef0f5a069401980870012192422e8d108c931924668881f0e6631d239cc035010e00243d08007082a0ff439c877903ae193e27b826f026e193a3b3cda1054e34520ebc779047e0dcc1c281d681df035c077472d89d213dc327c45703f1192659680d7169116d62da8e608c8f2f1c40f8cb48b6b111421482b30c9116c63ce8dfa889f0c1c2398eb11d3d0d662d8857e826f00240038a7a81df1de411f86af0ef6012e1b9837b155d00d6043851f026e002401a84d70a121bdc38e859d01de1ec46d7804b1bb103be01980870b6a1abc6ff409380b6322201ac0870a3e3c2409b80e501b2002416e876709ae14243ee86b90daa1b742ce8359089e))) (q (q (ReplayFast.packedGroup 6 0x21c07780870002069c1da826500960d2c1a08007064215bc3cb8af5026e026c14a8794826f1aa40c88ba315f20c3409b4191847e19742bf40ef8012001c309851d01de2e8a09fc59f0321014e025856f0e360d5c0d38001010e001c0298527063e073c10985cd07d20ad4498813f0135073e003808706ae0c7c00081cf042701dc65141cf825a012c003808706ae0c7c029856f0e36069c06c81a500020d041818f091946017430e81cf0d5e38ea0e7c1cf0602089c114823f04762e8c6808c310f9e0a6c2ea41cf93ae0a24155828d0396072411f8235174634046188213062219d40c2825706c1014e2b7871b06ae069c000808700a60d9403b81cf1d3e0c041918ca286cb069c09a83e880a7012c1ab81a70002021c1b2807700a617421b2c3b50f6e0d021abc35706420fdc0dc804b028e0d240438daf0696376a1abc0011b86051e0d281468693012c1a38143010e0c8419c83f7098a0efc6ed87b71b950d1e000881080ab110402a42ef88821a72172c86d04aa1ba412f82250622082c4f642e185822a620ddc1bb1142080c51b823506910a0e17e8282857b10a476086de8507000470a804b01ca000419080d90ade123c1f083e509fe1e0c22282831c92167c14c4283810e0d2c3ae8df284df3bb42b6413f8b3e1494284413b88860adc09e826f027e04ec1de8a6884df110c277842c845f10bc3a841ff80761c4a0e7cdab16e2207c6424137862206d2093cdf70a3a38e207ccdc51752207c652409383461e12029c04b0002021c3db8e34809703e40258093024e00040ff80870012001c14185e900a608bc30986ad04dd049e5aa80d71671015609b84290ea21d64738871d039e2982029c00101f2012c04981ff06420fdc269800101f2012c04981ff010e0a0c2f487270012001c1fb84c507760f0402980d71b36304410b805503921ffc089811b051a0a8c070853b0da60edc6d440538012001c6ab8c09042e015402981c9038e1ffc09382f5147609e42a685510546141c4e985710b810a0e07c804b01260ce4393414980760522137cd5701ae366a12cc03b02e908be69e80d71af907fe6c980d71aa1024e17e8092832b0eec2ff854c8127012c0008e46809703e4049804b01ed064e0c98194839f0a34141837c832b065406f41378882177c74f404b8672024c07c80870fe2154c09b80d70c16012c6ce413781f2021c6ac860b16621de2091cd4b01ae363a08ac2c904b207b2049c09305fa000470a40f19b66380c5c18778813b16c46d6409b9b8a1abc71e40938076024c22183471d761d443c487590e3a073c078874f1d0e0e4c1dd8783073e108c07280d9010e0024003809b060a0274091811503fe04dc3548bb7187a2be413281bb0fbd07fe6e788311835045608a851d1cb5073e15b8a690bb218bc74e4123810e36cc5c186790ef20f9c701409d8846110c3c183470eb21d3c743839307760c141cf80e501b200ec0438009000e03c404e8521099a045608a826f0f2104566e682ef18310276043809d0a762dd46d6879d103e37ec1f38c86813b02746d840f1868e1d3c3ac871d0eae0a542d582890c5618a475f409d87ca021c35784e51c020f9c646409b884e024e07280d9007600040438009000e026c0498339013a370c09b811501e2048c35481ff056e111453781cf085107fe0048bab186e2be41018a3705c208840f24123800e0024043800101ca370c09b811502460ea472141238002021c5d58e490682207c27f83e7194d0456072845903fe14242d186a904de048c6178e391742045415b844515f20b8446241ff8a3a38d204ec00106ae1ff46fb4093813603e40008087000e02740498dc70682154c172409b8002021c1178339013613346f9409b845e026c07280d90002021c004800703fe13fc1f283570a420af4078826f09ca1abc5f183e718610af60008dc283ff021c00480071bea371429080f104de30d204dc001010e026c29d84cd1bdd026e2e680e501b200040438009000e10d404d829509fe0af41f282ab06ae14840f581ff040a0ed427283e7193d0d5e1f280871b560fa427283e71909026e71b8519013507fe0728dbf036207fc10684aa813738dc6fa8dc51752026a117c001010e024c1178653174a1de46e142bd852a1ee427f8931087e1c6c38a86d30e7e1d5c07180e1072616a424e84070579024e1598092869309b40da41cf8ea21d643c4871d0bb218bc5344175902a073a0a1c441056a151a07cc0f90fe205d40a1812d0076021c190824706921f5465e8ce51636207a1a4c00910da32f440f81170a6505d60a1803b02ea15b437b871d102e1ec467e4175825a05d4126c56f0de905d600484b081f303e43f88143025a021c0038247064232f408b831f0a65045e08b847c81f305d40a1812d00761a9c19c8b9f1bda35240eb832105ba33f41fb8c9d098a0eec1e08c2d01f20d920bac1430002021c09681751b92012c7208baf00ee207c6544175828605d2123c03b05b905d600083391c35050e32785530286102c241812d007610ac3a787591d0e205c1c9839507820f94389817519ea309432b8c9482eb021c19083e1192e045e2618357022d050e04383990c9e0024205848308561d3c7438393077e0c1c3ac871d13ae0aac1a48295078218842668395080e0f943a98f0d02860a3475d85530ab6) (ReplayFast.packedGroup 6 0x168407881019be60154000809300be017468180dd856604044eb8301044e08a4115824b154226e40f880dc82030acc38b81931ce219ac06ecc9f037a30ba05ec0bd0b3a0374078c51f0a1103766f982b30126017472383071462194c3cf8ca2817b08bc28f8055025a16bc04e810101e202f4049805f18c2348406e85531a25037608b8a96817b069406e80bd0eed03c60d280f10e620c1c3648e5c845f01542d78df51c9638dc15983070e89084e008831e840b0f2c2a641d781ca06942418307082a15da080ce0d020233b20dcc3f707b905fe00f848082730c1433840f9829a0e4207ac443034a0acc33886dd0e3a000c1e689d681df01740b5405585fa015205cc0b90a1a05fa02ac0ef01f2015428e8445056e009c09e879309ae04e436e80f4831f31840088ce109ba0ba20bfc51d0746142c05cc51d035212a41e5820d09921534237845680ab0154077851d01f21ed405c850d1e42009c0d28001001605140808bdb0e4505166918483060e051402e8c630022156c67140b981f203bc02a83030a3a02740d28d1f163202e4134834319c61fdc19141278a3a08342d640f9824e03e20bac01f0a3a0b92093c445056e04f43c9822f085103be0778055024e146c2868f2102ea111415b8369024638220bac50d0a363c840d281751c1e120c183853f013a33ba0bac2b30a1a146c790809d02ea10ec254818f037205fa0e7c3b901e2017c58c8ce3103e318a0dcc1a50326275c1808307044e348c115805f1389064e0f887170e2a39c474c81d1096e271a0c7cc4f08da2ff20bac1a506d21404691412782ea03e2091c2b7034a03fc37f871b024e39ba07cc0551c8903be07780f900aa06940c78445056e0d9c3c984290f06140418087510dae048c28d809d044e335411f850f08f60f9c674418f8b5e05fe28d81a5060602746718b190a1e207c1a14175888a1e4c21487510dae37cc091c175139103be077805501f216bc072845905aa04b40918445056e1e4c3c1830107ca0f842458a8312da05d609c813c824701540d28bab1b8e143c16e859281f3015407c851b034a02740918445056e140467680ff0dfe1c6c09bc9c3024f202453441239c16075c68f40f980aa149c7248df50246103c09e805d01f1048e15b8445034a000409e80ff0a02017437f8d05194a07540de81f1186903be0778055024e168c28d8509013a0c0c287812319c9049e2d78e6700aa120c18384151cc903be02a852701de04dc0ba81270e7237e20bac2b31c8a11143dc413780aa03bc2d781370a1e168c284413781ca113c6e440ef9c921ce4725405580aa03ba08ac217001e072205cc0270526118426b409b84be095408a89fc80ab04dc3db850f0a32027402a80b9004e1e3c04d40b98a16168428c80e50172015428c809d0a1e026e0d28303160a1f2c04d40558a3202742868175004e1e3c0d283030b5e2c5c3e5805482eb142c2d0851901ca05d405cc4f308920f1c30885f90172219c167859705da15420bac519013a142c28681a5060616bc58b8d130f961d8c63041378a3227343db850f1c8616bc6e14123860e11cc08087590e3a275c1598cd5069e33b2078c05d077101ce11f82270b0215fc1f7807281df146409680f11c8e03bc1818d1c81df0ffc2fd80ee81e305d4286850f0a32048c09b80270f6a0c1c24180f102fe1e320bac51902ea391c0d2809d0faa34720bac12302ea009c183851908e604043ac871d13ae0aac0f582050a1202743c6859d02ff0d3c68c41758a3204de183847302021d64681871d0d81048e28c830708e61d6438e89d7056637cc080809d19d50406183848301ef017c29440f180be0512077c3ff074902f60d286a3102e0a4c690409d80421e8204dc2dd18a5015616e8c6080a719742c240018002014c14180f68097110417340018096021c14180530002015419083f703720d2c04e405580a60a0c372804b00021ab40038087013601540298283013a1edc397409d9b4a035c6af400180a60a0c00081228137021c025809b0696014c141861f00120d1c19c84f9088212d421482b90e9e1d6428e86cd0eae1c7479087c703261dac21a82950f7216ac2d483210f06038c070828905560ab415886830936180c18e81ed017a0c2204dc34900a60a0c19c810080eb3bd403a40538136012c19083f700a6021c35688a50882387c3db8e2a813700040298e1480ef001c0c74053800e0024043804b025a03641ab80ef013a0d2c04d832107ee01dc029831f01e212d465640f189a632ba077c0ef01360c841fb835700ee014c0438007063e134c65640ef8096021c3db809b010e014c1ab8077000e03bc02a833c81df001c0438357063e026c03b8cba8137026c07780070012021c025812d01b20d5c04d809d00a60c7c0788441096a0bbc3c184291956342c1f287530dd20f84786830102fd03c6003808706ae012c18f809b0696069416e8cb481df012c19080070012021c09680d906ae027457a80ee813b184c102851d02e60dec0e4877b0545026e029832107ee026c269809c81df0644357409b80960c841fb808700a61edc0dc809a813b001c0438357063e069c0d2809d02ea017457987791955026e003808706ae0c7c0d381a501e205d402e8cb515fa1de2029c35700a601dc0438001000e0c7c651405380a60d5c09680d90002)) (q (ReplayFast.packedGroup 6 0x2c1448180b1003a02d45ac808d163d03de00183db009213ec27889a104560f94040800b01ee009c012812315962b141938acc824700ec0058025004e0494740887f138e2dd428d812316d904965ac8b1f064e2d7207bc245009208ac0cf819901ee240c0928ac90f462b32092c03b024a09aa07bc0f7007601241158ad7024b049401d89c4824b173c5b040f795ae00ec02480f7091e27c401d804907822e8c3778bae81ef2d3401d84fb0016012423f838504d6008c2cb812504520c042e78b0b01ee2ca2092c03b09f613dc1e8804903b6078c4f8837d0782152c286812484d72dc40ecc3c10745000e27d84f1134208ac001808115ae0f940cc819b02ae002c0ec83e3051e002c013802504d62c8459e805516d909ae005802507ca09ac15b8b3b0e1e2d02135cb1f08b609ac592428f89d213ec201412589ee13c421c838106f60a845b88b611752008c14b8125165107661f183f7033e06643eb8903003a2b5c0ec812916e107660ec8b1f0fa22ca20ecc1d902522d820ecc7a703e20f0455082b31711000e01d83e307ee06640cd815709f613c44d0822b07ca13dc1c0819f06f60e1412485790ae60ec400187d7120600741e88219051e2b045638ac5159e0edc02e8e790a960e640ec844715b90a3e1c28381043213ec27b83d1005a13a41bd837305b2152c1cc81d90a0e0a3c18a42d9870a0e0410c84fb09ee0f440cc819b06fa0ea41d282d9129e23dc4e0813116750ea65b187a716e90e960fb81f516b1000e1d883e307ee0f9400183af07520e941db83a7161a2a2458543b795a22a2456743a78076263a1d2caf315122bc2001c03b005a06640cd815707c60edc406830109ee13a41c084fb070a0ee479086190806009c1d380250432000c2a683a50d3e263c38d8ac5159a29a456e43b986f60dcc18a400395c6000c57543b786f60dcc1da8f0906290ed627484fb075e100a1d8c01300150ea627484fb0a36100a1ccc4f7070213ec1cc4031806221c21d2cb071586075c586409f833e066404f43a3807627c21ccc51b0a320f444e7438d80761a7a1bec7cd15a20f045d0409f92ae0df4446809f11050df60cf81990d310456287811486cf07ac13881ec86cb143c7aa4361866e199a1abc18903160d3e00e810c8693005c08341c78a26071a1a3c2cf01360b4a140c42505010d0e11a820f038d0d0635d86ce867b0bac1f6431d859a008c0f543098b1616520d7c1f1136e06ba17ec41715010bbe24884a307bd0ba6057868501650b9600f81e485030a0406842dd85ea043215cc4a108d6130411941a385d60bc42e140038006173418d8327039a068c316856c80070c9c001851f1c55000e04e8327034615b40018cf700b6325a15bc32703461bec2b642b1899e100a14cc2990e210ab628f86b0827f144409f42938a3e2002141c7e9095e0fd2133cd1100b632c2117c51f1b9d05b6290816c837700640dd41d7834618720e8c5230745073e1bf8266834b005c2d3418f8a261de20b5c51f0e85051628d878e827b146c26d413b8a3612a209cc51f092904ce1f984e082470f8c1ef847f07ca048a049c093091a17ba091c1a505c627c421d83bb076103be0f8819313ae0c041148227049608ac3b981d0812717bc244860080ab024c1cf812301de007c00c809300aa04cc02f842317ed04ce0b5809281df04cc000800b0022024c09d8123088601540d281390faa024c02a80ef18b504e60d2809b08ce32ba099c123012604ec2218055034a04cc361833919b504ce04d81391b9d048e049839f012603d402a81230266110c0d2813d183a00543618ce6827b108c0494133812603d402a8001001600440778c868247024c1cf80930886015407a81391b59045e2cf8511018503762888f20811b092c0d2808c817b27fc4ef81628127024c05e811701ba0a9c013852309ad0376013852300020274005812301ba04cc09e877b0f5504f615b844506d2000400581a519ca00442b6871318c904ce671877b0289048e2918027024604cc15b844509ae1e4c214845f0dee0c043a882270f1208ac29785d68267148c04e80551a19048e291809d1a35045e1818339022e140c05e80930246341c5858cd9103e04f402e8c58824700043d486e906021e4c0d28dc700220b746534117817a024c19c811701ca12140eb8cd90ef6342208bc0bd0126015407284851a0e33fc1d48d04817b024c05e8117004e148422e4117804e0ce43da852101ba133428a87aa81bb0004005873500ba063c26b86d50e3a0a5409940bd8126026c39a805f1a05026e290801f04aa21b4355809a8127024c05e831b045d02f66f98093817a0154000812301ba048c15981cf0a06027408b8093052606aa0e7c1230002045c14181cf0602089c049829380be0174671823d18c50a0e159802107aa002c04981ab00ba020465d411782460acc02a8001022e024c0d5805f0456040468741178566045c02e8092822f00841ea800b035602041158caf020307cc55040dd8566024c0d5805f00ba341c65380dd047a371a05ec0bd0202147c14140bd820202f4159851f013a024c0d5805f00ba337c11e8c5e820337cc15980bd012606ac02e8dc3047a328a05ec0bd0202045c2818283813a08be39a805f19d5045e159850300aa0274049805f1a1a19ac0f986fd15423a3c1c640bd817a) (ReplayFast.packedGroup 6 0x5b6001816c836b000c3e540db8006036a0cfc00315f1067600182308337000c3e7419980061fda0c9c003104505c600189ec82ab000c13440418006010209bc003054904be001828a81ff000c11940ed800606d2068c00300420ecc15c83e281870e54057ce870bc1025e068871f09e9000e00081990336000c04b81568093003c1b240038006030c057402d877e0e8a001cb4d00be2c4c024802d06f60dcc001831481870f9439b40b58aa61b7a057c09707c1014e288805281330f044194097809211fc04ac131085501f6125809880a316842fc404f847e071a001c7d70006025400a819f0332240c27b838109f60e140ce87d90436003c2b14003833e0664481800307020dec1c283730fae1814028804f012e1684167807c812f1f5c0288003012a1f6c1fb8b890fea229203ec9cd0a12143c03e404f80a2025400a87d701da067c0cc890300060e041bd83730a0e146402782d7001a003c14f8003070a0e041b9837b0c0a01f409f8b4115de0adc5c7407d80060e040cc837b033a0aa45928b9716ba0a5c1844051833e06644818095002a1f5c057824b0fb60fdc05a8519012e000c061404f833e0674028807d009d02d6076800301b202d2076c313091e00b205ac7d7033e066404a87db07ee240c00180b501872c840358b70816b1f5c04a819f0332240c00a80af04961f6c1fb80b50a161edc04bc3270006025a05ac19f0332025400a80af037a3d64001838507020dcc1bd860512060b3c12587db07ee13ec27883f504920f84113863d0c7e17f40618097965202d404b8a508187030c0d540958fae0252075c38d0d91039e15981aa812b000c598809515ae0f0407580ed01ce000c274845481db067c0cc890300060e041b982ce81d713dc27d83d0816b000c59a8b21056a2c9204bc0030fe9025656b819f0332240c001838106e62dc459482cf1712025c016830106262d1404a8bab14d203fc38d409580062ca45b882b3016a0df404a409795ae012404b804900062ca40cf819912062dc45c482b313fe2e8405a8bab01da04da05ac00316520acc53b80b503262d8205ac003165229dc29d8b61092e2ea204fc6b303b5026604b81d28007000c5c94097871a1bfa04ac4f7070213ec1c283d7043a1f8a004c38d1315000e00182bb072e13dc1c0819903360dec27882e302e200240118017012a10cc15180970602055404c83850702086414a812f13562cf456381f11675026627b84fb0a1e0f3c1be82951435025e0b8801d00460b8c00182bb09ee0e040cf819906f613c421982a3052a03ac09788910512258c59e8b030e2e026404b80b4812b05c400b801d00460b8c04a82bb072e027c075c2950441027e07583b501d6146427b84fb07ae027a0b8c2e3000613dc1c0837b09e205c406b843305460a540978b4c81d73c24075417182e20b8e0018bcc812b0aec1cb819d033213dc274845302160004171400385760e5c27b84e9033206741b180d707420d8c04a801d0fd6000c15d409f86fa027a04ac3630fd6167406b82bb072e06640ce8107021217c428480d709ee0e040cf84fb070a067428a850d079e025204fc38506e6027a1b1c2bb072e13dc2748199033a00041b183a185c61fe21b1c2bb072e13dc27484fb070a0dcc1b183cf0742008c00e801706fa100c04fc25b013e2c4a001c39709d213ec1c283730806096c1ef800304490e8627d84f705760e5c1b183cf00020e040cf8199070a067408382cd0742145404ac21b00ae0df4005819f033a015c04a806100250e860cc819d01d6000408381090be23c221b1c5190a1a3c8407542bb80020aea171c4f709d20e040cc8373033a114c168802302110aee5d28199033a00940838109055610ec21487590e3a275c180802d08fe0124171422181ae06640cd815502ae0c0424c4171833206740838953021104c61318758825f06640cd890f12c604c409789d881db0e3438d40eb89d20d8a074c5a11549039e0cc819d01ce230c45a80ed1195039e0738a2b01d225aa073c0eb01ce2612061c2b305762e6a05ac199033a39cc73883a11cde10ec2aa408d873a098c3a44003800213ec27889a104560f94274819f0332066c001808d016a00b41f181570442030c386880f0805030e180819f03320ea4002800d015e20341d2880d07020dec1c28373160a2cec58f8ae702e2058406143a989d213ec0058e7b0036100a05ac00304560f9402480b5074b067c0ce83a303b60eec74c887d00ad00ee01d8aec81ff00ec07f439980761cc216cc03b10310ade01d8762854300ec405428f80762a1a135c03b102d060601d818083d300ec4c641e380761a520edc03b0d21050601d8edc824b00ec3bb412380763a72051c03b014503de01d8e78818700ec0a040b589f613c44d08b66811b13ec27889a116ce13ec27889a106f60e140018ab1001a09242bc8019033e0664481822b07ca066c19083db005a055c1808221101a023428381e903da07bc15581ad0dea1bcc35e8e8f13ae2bbc73e8b40811b067c0cc890309d213ec0618402800700ec27d84f1134208ac1f2819f0332000c02483db01ee023405a812312062bbc4c78b0882472d9c0248b7d007608ac4e240b5845613ec27889a1000601241ed80f7159a023604687a3159102361f287a300760e040cf819906f60e141b98ae7131e)))) (q (q (q (ReplayFast.packedGroup 6 0xc7c04b83990799025e62b805518a1014e09680ef063e07c406e401b81120cac0e6812d0036025c1ea83ff07da297c23f803f01fe0d9c20f83b30ebe02cc1ad843b01f6092c02b81ef0d4900fe04e851f07da0ffc1ea801b065613cc1e483f501a20ecc5338053089611c4237835b05aa032c06c81b11d1600fc17f40978112025c0b1840707ca111c0a4839500ba1d040d08c5a82c705ac31280eb071a395c09a8e1e812f146c4e6813b035210ec1fc809702c6276c2034163879604ec238805703de0374077c05f0291037626e84628113118404480dd08b2058c71a40dd88c2117a044c46101ba03bc22a845d08ca0d340f986c90666068439f8d0117ea1dfc19a83c50112139a232c087097a0d341998cf100aa331a22ecf2108ca119a22ac461069a1154075434d99fe0c0c70840dd88c203bc06e8469069a16bc14b845c869b32941a68e3688d311f41f98a970ede2aa4122863b066d119e68283331c6d11962d787c10291118607789cd1c8616bc70a445f99460d3471a40ef81de117c02e83391921117e22f80eb1c69117e07785191c8a328c02e844f1c291176708824d0dd5116e146813f052d115602e805f18b103be0778e3508aa11640b1cc3303421d040b1445581de38d41998d0281df146470a8e45056a1154681845901de30ca22cc0010379115602f844e87fb004c74540cb8196066c3ba432b87fa0caa228c05d089f0e3409a444780be1cda222c01b07850d3602e80ea8667017c075425f84a6081a0b8c63304aa097c374817104490b7626b829108c10816106820480db11a403642a3820e21140864217821a07bc26a4195802e00042878049022a085c28c8333032a0a8c21d82eb05b906564c98195069910fe1f380c288730f040b244378a1e119212ec0af09bd040612e81008867058c4ef89d0885f08fc0d544258a2a084a019c033154510761f087e90689075677581d4866f161419b858286c70de412d43378a161a2a079c3fb01e50bde28383370c360ddc17b8afa866f141c1b183370b81103600e840c882f00841d94337866e19a220ac0110015103e4e989dd07bd102e52f807f0ebd102628d89cc880f0f7c1c083e087db0f542518a5e87d312241f143b78dfe27420fec3ef07d603fa0b3c1fd0b66059a020c25104ae01041db43dd80be3152065c0ed0336032a0e1c00f046a070a065c01501960ba21a6c34d08510f5e26480b0879f021c0078ab0879b1bd437f84b887230e440a6866c878700340054189899603ec0c4429f86a60a7a03fc41f00fd02de00e80b686770cec2bd882a82570bd409543bd878a206a13dc27b0b3503ce20080fe813f0ad40794039813e00e21dcc5531cb10ede14282268747016c0a041d18a1614340e840d38b7e13b406941df87c6077c29e86e885a70ae411342bb8b86172423a8a84812302441d1426988f20aea111c2eb05a5029600880a482330dfc13440e5878a088a068c3ff01a102460728090809b013408c41b381ae06ca110c19d04410d0e007834282e30bb40b843b5894a16f20b5c01b02d50ebe1278058874b006c007800a87430a4466f427384e620fa159c295074901b615982b500d90a5e1d08e17052e36d21d4cc6d0566326a1d2c2911bb10e8e69282b51a510e861488408873b0e3451943899a220f9c62f4385847203b2195c48b07c5014e19580530b3e144432e85c105ee0ccc11c80ed0622190c114835d008101fe25184c101fd014e288859f0a12014c2cf85110cba17042bf8537083a01fa1c0c4c3090e0fe407f42c98a860a22161c2c9058603b2147c4830c9211ca03ac3bf051e01d436f420f802201c403b8f5d019d070e10781c286fb009c01a800a84830ddc12082e28317089c32284ad0f8902a632e89f48063042c08680d7031500be0548844805700ac018889a805700bc01588c886f707c40f98c3886e729ac0e24367891604da1b2c6d50f310cae2cf85110b6901be19580270a46172c1b3853501d9000e037800282bf038c0af880502b50d8e28185070b8d05e626780ad0b0d040e0128523020605e2055c419015503a629080e8863f2fbc5f9805517e1079e29082010586079a052c23d063e0894043800b15260dac04280a504e617b406984ed1e4d0b4e169836d05450cfe2638a7c80070cac0014131826210a2197c295067e29820aecaa90d361a2c54b415782ba055c197881c815702ac2c6435f8a46153a1a8c3c3071221fa17ec2fd0aa106360ab818d02b50b8e1138225061e0c2c171433d88960f2421b40f99dea1cfc07c839c8613123c41242e3849e03b216bc5e30b510b3e02e814082db00640b64167893e0ca40b342bb89e611bc0bc840285730c541a98224850f0a1c33242a583e2197a0b8c35102e10a7e19880ec85170c440764287867619da0c6c35503190a16195835301d909a611a819303850926388848f062612fa119c185030602b4114832d062908c60c1810684470efc61041f989860a1a0d9c01d0306042208cc2cd08a20112028c4d106be026c33e40458a3e06cc0bc802703da153c0058045044607e42a28051023217da111c4e308f201442c485f68443063c0054209856a0a12103c207041203b210dc21b18260a5460c421b85220a5c614400380060cf2049c003012508660018724831f000c0c741db8006088a0e3c0030d11) (ReplayFast.packedGroup 6 0x8601083ff14be053417740cd848605540e383af04a61dc410c80ed0792048205dc0251ea1022e2158ebb0745015612583f70141010e20c80d4807b1ba41878255044a0dfc13b834705c900e60008dbb0096376c01e801501ea36bc6b5809b00aa337c699805f0046022c09b82cd00160a8c0f780430226305c1e08038807b36ec6ee80cd1ad6120c01e8cdf054e19ca01ecd6b1b7609a46d783271a663774000801d017600f409683f708760444155875b1dea0e643368138819b09a46d780cd19be061c2998705016231fc02d8258830f36ec1938001073a02bc02d83c1027304e463f40cd9b7609a46d783271a66012c6ed8001019a061c20081830a6629d438281f3046611344fd426984d2008c00c8d330846305a134c04b1bb6026c66f85211bba36ec1cb82691bb215b4131805b18fe13643e384351ba20a1c159868684d3012c6ed85210a7620046e5853300e90926430818a816311f412283f3155209cc0a5407b87c20f8c3f48917080500f6741801d07be17ec058841f021201ec01e80d4819b3a0c1ef840d019a107c03d80d484670aac16282cb070a06aa096c483025a0da475782ab07ee17ec0884187830629d415e843b13f6219c16280ed0336089413c870c8177061c11982ef07c5005e12a832d044a1ba400b886705820c54076818304f2240a00bc1710a3a095419682250dd2026c3d480bb05ca0c5413b836f06aa005c10f41a988fe3b6a0b9c1730a3a06a20d9c6e904aa0c4417080588317176c0c5411d81aa103207cc11d089a06ca066c3e313aa10341f4848d01f2033422680fe845f0db41bc825b0659028602d80a0845b29142fb40f581ea02fa05dc6a1080202ea10bc3fb01a906e61f281b8802f005c1a484b3023a00f41eb845283c70b3410b8136817700740c18a2f13f5028605d80a103c507ee0fd876e840b2a5c55483f3048a0cda0fdca9707e62aa423e8245076a0cda0fcc05d0d7d07ce07981fd07bd06ee01381ba837f04ec09385e7026906ee29182dc835f0c1c14741a981da094c16341a19bfe154c704413583a204d20c8c225044e0d4c1b182b881473614002c523000a17d40aa83f70145062612d8162815f02bc1c9417b8ba61b7a051c24b0145058e11f822480e71414039415389c609a208cc3790231053626081f8828f14440c84141879e06ea09bc521063901b616f806c826b146c102411b856a0ea2080c291035d03e60c181b314ea046c0cd409f84c6135a04bc38d0799020e776871d013d005604b80150f661c4424780f906260eac54980ad0106056207cc1cd0f660fc424785f306260eac0a9860704b503d63d9830901062a4a00ac0151ad6005419c8d84812f02fc00a80971ad5037e0f88aa0812f02fc00a8097067231c206cc6f70e0d025e04b801501b20ce43818d8081b3025c00a80d90f6e14ec285856d0dee0ce46c3822d1b050366025856d060a362204bc097002a0c6c19c8d7e812f02fc04b801518ed025e05f8097002a18d402d8cd2812f025c05fc48f0f660c4c1d58a93067609241ae8644812f005400d8cce80ff016c39b401b80b6052200ac101002a006c03f8459075a305a03fc01b02020c6c6e1403f856a104200ac0bf007e03d400d801500fe319c04b8c0080b3299c076819b00b1025e02e809680ff040400e807e802b00fc05f80f5003600541238c66802b040400a807f807e02fc00d8c7f00ba20541c681410ce21d6c368843b05560004086811302c2037a01fc07f020202fc00d81cd025a03e40a380d914be122c0a383ff07aa04dc20b803f08ad03e602a8d2e80ff040405f801b00fe053406cc01b02c602741ea80d107ca04d46408c1b01b203e209ac3d507ca034400d844f00ba31f45ef81350e7e0cd20b1cc7b08a2371a03fc101003601fc0a6cdc3028f147c04e407f82020074096814707aa0ffc52f847f091604dc20b843b089601fc216840b01661d440c28189049639c451e8056826f0f2409b4147817e006c63d8dc7056a15d44eb8e6b0602116c113817b1b8104e669984bd182d02360a6808c8203006c05f830319bd03ee0fa83bc81f308bc6df40f78dbe3b0477a8441097503761e080f881b3017416c40d18a36027205fc01b1b75025e1e081d9029a20ca00dc147003602fc068846900021c0c02981bd184630940258719012d03460a3801b017e037422187030096034406c8cf281a303dc1358cfb0f6e14ec06840f78e921d0431c83f70d960f7a06ec00100a6037425e80ef17e503760778cc481b3017c223814d01ed03462b6826b03f502fe19c80be81971edc65d40bf848e325a044c0891925025e615853b1851022664d853b1931014e1e080f90799006e044831b00a6025c00d8469011206d405f80cb01a2168478484490a2e18342fc82ab19ee040468640d197f60dec6868d1b19ee34441e681a1056a1cfc0928aa10ac20cd2065c51f1a1a346c67b83a1037d02fe02f8333071a1bd41bd80bf1c3d014e04b8089003606d409e851b139a014a04bc01b01120004222401b8112025c00d800107f9025e06580890656101c0fe801b01ba03bc13080d101b2017409c809681bb022428d89cd01de052402e8c570b5e318206cc0d900ba2f7462b82a518c503660758cf3089e343a065c0890036032c077862501a303ac1c683cd17ed032e096813d01de)) (q (ReplayFast.packedGroup 6 0x178c20d411783ea00da04cc47f0131045608a83de8133098c3a083c1013206e41c7411587d60472089cd811b0e14ec6c441038da23a9a07fc6531c8d03f601e8c3e801b00346ac40f7984210cc7084043833603b40c28042816f1a3c2cc85e509da0d8442640a9833602a2021c0b700861c32054c0a90449039601e8c44814f039403b8415152e029c06740f58d26049200bc313002d039654b80cf062e11f206cc183003a041a066c28d022902fe11a821106e502ee6a184431c2902e662383a7197102a61148235061e03b2002c1cf0009000e0018004814716940ca40938a060bda040ccdf000a36bc01c80811b85023e041856c810300540408ddd1b76000409a8d6b064e34cc047844518fe016c150844f1ba20a4c6ed408f8176001460b8013012613ac09e80b11b9614cc0bd4081802a0202044c553087d020604081fb003631fa040c5330fe101d6054805b003100362a98d60800b0014006803880ab0a543a54019808a32c2006c08100aa003419c8075000a0e5c26c8243075e00647158c970882016c09840758672028a00cc521058600640f5825f03d90036006800500aa052402f805b000204b464a8c7101721c6407b80750111003602a800d0c6a016c04780bf029d023e0478cb0817f023c05cc0bf0089003602a863500320034005c0010015003602d805f001a31da02ac339184e00141e080550d7202e400084df08461cec6a18e73004628040f140b9887238aa059ce2d0aa63892054cd1d0aa63442040c33919ed01561e087490e820e42028c4df04d61d02026c6d31d82188a002c0551b8601546dd804d000a00d42224005809a009c02a80050a4605542fa80ab015202040288533182e05ec6e540a980aa337c05481131ad502a602a80051bb9013602a8005009a31fc6ee81af1ad60334299843f1ba1013602a8cdf182e013463f406588fe063202ac0550672385202bc79506ca3a9a02ac055037633da02ac05500ca015c0dd80270a4605542fa80ab0102028e0778d8480cb015402b802700020ec202ac1bb00ca023402a808f800204b202ac051184e387c02a8e24811b006c64b4065800a06ec71640558aa6015201bc3c50d6e1cfc01b80650669015e0df813b03a2083409383cb0172040c07e8057071612f4140408182aa093c1298523004e17d4120809301da13ac1e38153041604cc17e404d8a46009c026405583ee0f1436f81250bc21cfc37b87470acd01460ae851103f501360aa80550be901162a98cbc807b154c6254017891e1ecc141815a800b00040478e15011e33dc013800b01ea001400b8121004e05140da8012802f148c01385f502aa21840468155049e148c01380170be900160268027001603d42918005008a11143e3803d0a46009c2fa83f902aa0cac028403d807a0232022c0f50656055453e8027001602340aa824f04a6009c00585230b7203b41b58012800b148c01385f50016055407a804510c20014040808d8146350a022c155049e0cac1ec851714ce01140464005800a03bc6c040058656055453e80051b0e302c2108d88800b148c01385f507ee055412782530496002c054836b01da16e400240a9984e028464b4005800a350a047c001011d026e02d805f18e502061958523067a06d420381fd0101023e19c8dc319be0136013852301ea0cac0aa800b1ad629f4129824f000a34cc02685b90cfa03b41b58a670102004a046c1fd080d02060aa824f04a6148c01385f5067a06941c080ed083a0c34322405182d605b41c0867b01fd00f608b81210a46009c2fa833d034a101c30d8381018e10742e24017827a05cc2038381061a299c0c540038f6a00f412a8051002e089411586e90602026c001808f04aa0894115809b02ea00e40408e23073e02346a381b31855023e70c80a91b8d00f6028801700960954112822b0dd20c040478003800600f2054c56b1c85023e6e18e430ad63852001c25502e2141c3748311065a026c0bf81750cba000a01ec2550dd20c4402c803d02e2141c196817f02ea19740d185c301520b92028c00101360144722801f04aa005c112832d0f5213f405983f704561ba4188809b02ea00e472b83511892081c0f282ab0f8638aa028c01f04aa005c112832d0f5213f405983fb02ea065c48180510dd20c440b8850704560364097808f08fe0f6c6e18e3501ca081c0f28297086a06c43c382ab143a1ebc51085591c25039600b847f0dd20c040ba83d3052e10d40d889d901ca286a097c01f04aa005c112832d0f5213f405983fb120601441d586e906220ba40b88507013605fc0ba808f090e18ec0798003025e03b411b8012825f0b0430a82e505e6170a06cc01f04aa005c112832d0f5213f405983fb07ee240c02881710a0e06a40474003803e081c0f280030575023e1f086410d2e0d12046c0d910fd0206148824d011d01e602e83c1011a076200bc001002d00f617d82f105c9005e3da8081002e04e43d482550452089403c8171065a00f4187822b002614740768a9905561f0c70a812f1a8504e601c8dc28103095400f87a9045205c4196851d062a0dbc1b8826d06aa1d5203cc255044a08a403c8081120605441f0412f873e387a054c2f3043e04bc154827f015104d61358318825b00641e14121826a04ec54a8177024d0116224853105860112089c2a70631) (ReplayFast.packedGroup 6 0x89412583230602143c1ba81fb002201840e68045086a006c0248295051203d439489d905921c6c31386d3009a033a024c15b1c25006e1918301047a089400d829500d21db403e82c913ca155c0f089e8803708f4112824b0036084a022c1bd04b629ac0e1401b8a1e056c07b4009839a002400d80338a2608fc112822700c6094404e8a5f01a20ed433f401b8012073400d80330a1e034450880630456397c65c83e7017100ce00d80090066394465980010ada0c6c1d286b91a2603ec62040338036002465c80331caa311c0eb831b00b6346200dc0090092143c0e680d100c608ac022801b00aa15b4041826300b634543db80750fe1015614a806900d9011664b804518ba00042b68055102a1fc463a801700e9011614a80690ada030c38e804514c2032a024c06700120124039831b052a040c2b687f10106098c02d807519a2345432a83d880e701a418d807d00e500ce007803280fb0a54115822706021db42af82c880e70a54036c0af02460a84669404980ce0024024803507490126658800900ce0a5418d8435039a01a4024806d044a089c18083530eda0b2412d85570abe09d44f4406d846a06dc0e0840f144228744d58261195a14b450d40498012019c18d81cd00c608ac024406987ca0f8423f87870aba3b2a033c009192e0c6c00dc01b054233da00dc01b19e9018e112822706a6096c1388372809304d41ec8cad065e32ea004c1cd0012143c05f8069047e063c0ce8225044e01241a9825b00c6019c6528e1701ce353421782ab056a392453b84371c9601cc0d7858f1b2202d408e4067847e089c18081311c29018e034823f044a00240e6850f017e089c1a9825b009206740c7806300ce050c213842f00fa0aac036805d014e028a05ac9fb04621c1423880f2814f1edc5498da68147109c11f8225039a143c05f822706a6096c110804901460ae46078d27057e0cc41e081c5109a07bc1f2812e814708fc1138301009206740c7850f0e0a090c0548667042a21340e283e5051a0bd414482310e36301439f886480db2fa465f8c6b0782264c21d834f02220e1c3b285f680cf08fc11281cd0a1e02fc113835304b60c040248527193230a421183c11a8a05944c98e2f087629dc718828f0226090c05482c513f5018e034823f044a00242878227060210d403680a3052a01f414489d90e3611fc36983e301c61dc403180671115028e11f8225039a143c05f822706a6096c05187b71526016410a81c5051a040c0b840a3847e08940e6850f017e089c1a9825b0496028c15c82bf038a07bc13781d2814708fc0ce818f0a1e090c0548215038a0bac17a823101760b9a036c23f044e0c040248131075a2f82034c0090a1e01a4721806d0146385414a815d02d5028e0668295024204ec37381591c8101b664882950ada04b438e87b714c2329a034c0090a1e01a403680a30286029c3db8e630002005c15b8da2814f0024034806d014e15b40ff8da2814f0024034850f017e103c03680a3084e050c000856d0fe22054006839b00ea0f047ac81731899028e713804b011238bc53b8e3080db32cc64c81430fe232fc2a98a77198101a6004850f016a05b414a8143020601a40a987e7052a049c03680a701460032034c0b500d205b20b9c4370a32143c7ac801d0306269c53a8387015208542a44069852a15b409186d5102a01a4071416d816a0024287816d02661edc1238171809636220b6c15d026702cc3f840b58012143c05a81430196006403640b58a4e012c09980b482a71edc6d2400982a600240b6823f04420894007824b02e238dc2198c3482e308fc112824b0442003c1138513028a01f402e8171076a0cc41f0868d15261ab46cc4171847e0894289884d0afe09d42f2416d8012390c004816d0d5a39420b6c153001205b435682b71b3105b60a9815d0d5a059e1dc843e817302e468c4009801208fc1108225044e003c125830102ce04c407b4167847e089c1808221001e04c40adc3210d5a0fdc32c8c228013054c0ad82950012059c0b5c16b020636320b5c65b1b1d059e0a9815b00120574090c12102bf390432987f082bb0c4c388848f0756107403d8257097d056632d8d9282430f9c09140af9d8a0d04753400982b60a540a9810300121ab46cb400980121ab47274009852a040c3f38121015e002402d815d002e1ecc54983130e22123c1d5870103ba02b40ac415d8d5a0ee20adce150d5a387a0a9cca3029f1ab4656414d85f2071201fc553007d05167108c2901ba0eda09ec44d01e504961ca8e870df2074a066ce131c36022464840b5816a325464e80dd024a03345f04131852a04c209dcd930112363205acc95016a327209accbd030232c2099cc9b14ee324a098c2c90512192c38d86311099048e14a8001072a1e043a0847f0daa1c740af407d847e038414681c503de01f411240e1847e1cac39440af82420a540918787057a1fb43b686d10ec210f415780e30b560ca40574009852a20540048729012a1d643cc82af085216ac21e8651015f185c192406d852a17843f682d7015e097436683bf00da0382067c16701c501c61078070814f0eb4606407797d600ec5fe4071802201dc05380cf00e22a5c745827c825f177439d838e825b32a40928ca0824f36a46d081258c9a154c2b285e08207040c16741218aa6))) (q (q (ReplayFast.packedGroup 6 0x13402d833919390136023803d009e0202006c149009a000c023802d000212f400683270165013601e8003008e2ffc026805b005a2fb2027c33919f9013602380e4807b00f4025c31b027100f619c803d0006011c6f380b3005a325c0258d8500ba0962025c70506360c8470a83f701e601ac02580f91a8500f6023803d0006309c60f8c3f005a013461983ff004204541938c02809b000c023803d187e00b460f8c27009a303402781431891013e023803d187e1c141218427180608cc08a813d13f501360238c17000600f461f802d17ce307c6258c27060e0174394844f01d6086c624853b1871011e034800300d201941008047009e058c074819d047e144c0078227038a066429a85230099011e02b806900ca011c1e780a480af01a40368023007e007c02b406d80d20194100836f00da05fc3da825502ba079416082eb03be0ba42ea821680db000400b805780d2015c5fd80ef18190196132806480d3019c0228c1f00ce000419083a512b20fdc6f9806b1a75019e004801480cb067c186828a80af0f3c0a08213000901366248c39096a30ca024c009009201346f584b51bc50136004804d1bfa12d4705404d801201346bb8c8702620a5432d8dfa809b0efc2dd40499bc235d46f78df71bea321414a8056808b0054020c01b1b5d00fe3d9848f0e220c4c1d58a9302f21e2a01bc3e105b60f7a01ac05b053900b6554820507e611f454b84a5029602c406480aa8037069c00183391bcd006600c8ccd00b631ba00cc05d07b900260048425003208fc1138301005a002428a8225006a07341a9805500d2019412d8271038a0a3415682890e2e39c438d824b0036082407081d300ee07d402440358012006401a853b0a2a08fc1128227009a07341a982d1005a006c0ce818f01ce00dc117825b0356064c2c882b5038a2b542bf828d07d616dc070855107a20e0c665805b023500de0e680090032015401a853b047e00b428a8225044e0134073835305a2006c0c782510336010414f80c1061621342bf854107de198c218860908ee138c1ab810b03560ad4048811b035e358a01ac0090032073411f8225044e0d4c28a803f006a07bc06081c5053601140764035805a006411f803f0012145400d803503560ad4112824b03a61bfc1c68077006e0126657805b1a1d00de01b80dd194d00d600c823f0012145400d81cd00aa00b401f80e7044a089c1a9824b033a063c0248251048603b414d81c503de0be417682310356074c15a811b0dfe355401a8c06807f00b40048019039a015411f8225044e0d4c1808515031e00fc0c8825b04e209d40e28ad5051a0fac4ec847f07c60ac40ab402d801200640e68055005a019c034c23f044a089c1a9819d0a2a146c068804d0bea0644117825b032608642c883c70a95019e0048019047e089412585150036387c2198c2680cb145411f801b044e297c1ea804902a20fac06a875e805b002400c802d00ab08fc1138225028e04fc13a829b050900b600c81cd001208fc112822706a6145400d819d031e00b402a804d05a2019c117819104b6064c3828591038a05bc56a857f07ca0fac2db855107760f4440384e307060192033c019047e0894113800900aa0134125825103360a7c060884d03de0f940924055839a002400c802d047e08941258515044e09bc0e981ef038a0a6c14280458a4a09d41ac8aa4805b00640e68009047e089411383530496145400d853b007e096c13a8ad507ca03dc64b8cf700b600b470f403f8a76167428a823f0036089402482510e0a090c0ed829b0c1e171c0e284310c120bb4271822c806b045c1c64019808a01540048019006a167c14c803f1b3a1144730403f811e01a201ac009007e0114036801900aa019c1f3808f00fe346a00cc03f00aa00d41d28045001200642048cbb17ce32b415a80bc80db027406883d507da031c1fa84f30125019e02280551cc2099c227406198920e9c68d404580c200fe022803f02ba328c1238d8e808b00fc0ae8055008a019c0a18427000201a46d08d5b00ba256404a8099188501a615b8da480cf01140338054808b00fc0ae8a77008a01a412386ad1b2901a6022803f14ee057435682b71b2d011601f8a77029d00fe02a808f00d200fc0228e3f0112393201fc069008a01546538ca1007e32a2034c055028601a40228e61087e154c734406980aa011403487f10aa6050c6614069828632d2022c0450032057c07f843e808b0064004853b00aa1ab4034804502ce36540d78e5280d301ec23f81670116342a00cc0190fe1019e0a18cba80ab015464b80090ade1b7c059859f0532091c6c24055801214542ce80f100a90186156800880ab385400480550a76012e0258e2a80ab04cc0ae80551922384c15b8d7e80ab04cc0ae8c9700aa387415b8d8080ab07e46c240458b3a0114112822704ae094418580ed0536183c3848105083901162ce8515047601140544049844a0b4c1288048809b145414d8215038901261bb821d0181011614d860f0189006e1a1800f044a089c3718285039500260e68009002208f41098375044a140c00d809d04b629ac08c401b8012084c043823d044a0dd40e6804500360024109823d044a092c19183010a1e07ec008804901ea013471e83ad188101362a980a51ccd01260a28e16803700241098087047a) (ReplayFast.packedGroup 5 0xaac00d80df000900760028029000e005c0008081048a04541ff8138802f08941138301061e005c1bf824b000e000c12d801f03060074003800301ae000400280290e0a00b408a80f300820fdc1ff811f0272042400881f10876113415581d51d4a391200fc183003a001c00180d7000200140148de71b761c14016811503e203cc1fb83ff023e0424008843b0556075470a4017844a001c0018001048600140cd8081005a005c6f383cd19ee00d464b40178002001c12182250496066c04080050202006a003c001000e005c11f82e2802f001c00ac0010012144c121823f044e064c6f38301038a0a3420240078002001c17682f9002208041bf836f0311004606b80d8801b200c4de40078002144c06b819d047e2a4c0e2829b05d60bd41188001047e144c02d806280030054000800300ca0804003803f07560c4c24787110f6604dc1244007801a0004001801500ca08041b780050052004400b8023058204dc1af81eb03ca01ec281848b090e0cfc00384f307ea00da003c453022200c4003812b03910046006800100060054032837704ca00140148011047a0c8c2f680d30109005e0008003002e1fa423f84f3002a019402383df080e0fdc013801f0496079c6d28edb1b1d009e00b8047002a13cc2038247004d011e00b84130641009e0068ca318be01440024017802a005c1ef83e3090e0fd200bc00d0002000c00a806504020ddc00283f7009a140c287851504f6009c06d8637002e05a421a82f10496007c02380a11a1a058449e88f90a5624ea013c02700010136000804d004f009c00a800d002d01360008003002a01941a583f7001a0804002801702aa148c1af824b0a6a0aac0e2822b003e011c02e80a100520e2403081e91991011e0068c5f0002148c02f809e803f001400f80a118ed007e0068cd2802f19bc03d400d8002000c00a806504020dbc002802902fe095400f821307560b9416081df042e0ba2000c005002a003401480010ada006c6d780a5002e322c0ff8d78802b052400681a1000602cc01e801500ea00441be80fe807b0eb400240158f6a03fa006c005001a003e2b783cc801b002400a8532800b011c002800d0006016c10983cf00990036023803d034200b4002c00d000a00f460f400d801e013c006400f800a00f402381a0800b011c001805b009a080c1e78141001e072400282eb04aa0b9202dc265047e144c11282270332015c14f8201038a0a6c05b40578a2608fc2f5884c809f003c110404d808e03f201ec009001b00f40408339001a154c01e800319ee3894016808c801b000c0068de7007a0ce4040400d829200f40408047001a)) (q (ReplayFast.packedGroup 4 0x1cdc00080050252026c682813119e100260a4800d000208fc113822506a601c4004800f04b600641bf8014801f002418d803d1be500360048dae8017006c004c0090016012c040400b801e0012003c0010026088400680070022004c012800a8023000400f802d000a005c09c83cd0022001406e8d8e802304e40088001003e00b400e805d1945007600280530071005e00b800480270074000800d003e00b4002802900250076000800d003e00b40038005005208fc00e80210321007e000805b0005007600280290026002400bcd791be601e46454011812e0012006c0670002006c006823f002100360038017000211a4112822706a60c04022851300aa00cc0318059003a003416282ed05d6043c024401d85ea0532006c2250002005c0038227008a144c0ce805500c6094421a818f000a043408380ad005e0f7c1f1857d0c7e18ec015850900ae3ccc29c800c802f001c0008003004601940c7823f058205f411282550545004600180671b5d001e00f8007002e08ac00e81ad0de239c40e9824b04520c0437a8001048a004435a803b192d004600f8007002e08ac00e81ad0de239c40e9824b04520c0400886b519ed007e00e800503e2001e00380030081004600e80050052005c11580010486091411c870500860454079811f0022) (ReplayFast.packedGroup 1 0x7f10016001c0008009003e000c13280e9007e11a40328513047e080411382250ad2071402a83010332088c03780570c760f8c1f083f707ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28641 : (runProg 6 (evenMask 217) (s28641,get4 s28641 0) p28641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h34 h41 h42 h50 h51 h55 h57 h69 h74 h85 h89 h98 h101 h105 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s28641 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4181,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1017,Z5548,Z1017,Z1017⟩,⟨(R u101 Z2018 101),Z6765,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3054,Z7624,Z3054,Z3054⟩⟩,⟨⟨Z292,Z4773,Z292,Z292⟩,⟨(R u96 Z1247 96),Z5816,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u41 Z2302 41),Z6957,(R u41 Z2302 41),(R u41 Z2302 41)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z551,Z5097,Z551,Z551⟩,⟨Z1466,Z6106,Z1466,Z1466⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7140,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3506⟩,⟨⟨Z749,Z5267,Z749,Z749⟩,⟨(R u96 Z1653 96),Z6440,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2783 u117 117),(R Z7438 u89 89),(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4337,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1070 85),(R Z5634 u42 42),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u112 Z2073 112),(R Z6830 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3107,(R Z7720 u89 89),Z3107,Z3107⟩⟩,⟨⟨(R Z323 u3 3),Z4877,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1355 u89 89),Z5857,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2375 112),Z7004,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3326⟩,⟨⟨Z611,Z5142,Z611,Z611⟩,⟨(R u32 Z1531 32),Z6242,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2616 113),Z7171,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5330,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6578,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2930 113),Z7481,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3858⟩⟩,⟨⟨⟨Z180,Z4457,Z180,Z180⟩,⟨(R u85 Z1129 85),Z5712,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u41 Z2203 41),Z6875,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨(R Z3152 u117 117),Z7790,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z374,Z4985,Z374,Z374⟩,⟨Z1394,Z5954,Z1394,Z1394⟩,⟨(R u112 Z2428 112),Z7035,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3384⟩,⟨⟨(R Z639 u9 9),Z5183,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1574 32),(R Z6306 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2672,(R Z7348 u89 89),Z2672,Z2672⟩,Z3641⟩,⟨⟨Z927,Z5377,Z927,Z927⟩,⟨(R u34 Z1822 34),(R (R Z6676 u55 55) u119 119),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2993,Z7534,Z2993,Z2993⟩,Z3879⟩⟩,⟨⟨⟨Z247,Z4677,Z247,Z247⟩,⟨(R u32 Z1210 32),Z5752,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2248 48),Z6898,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3201,(R (R Z7844 u55 55) u119 119),Z3201,Z3201⟩⟩,⟨⟨(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42),Z5063,(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42)⟩,⟨(R u32 Z1425 32),Z6030,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2472 112),Z7092,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3437⟩,⟨⟨(R u10 Z676 10),Z5237,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1624,Z6366,Z1624,Z1624⟩,⟨Z2744,(R (R Z7394 u55 55) u119 119),Z2744,Z2744⟩,Z3759⟩,⟨⟨Z972,(R Z5436 u42 42),Z972,Z972⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R Z6720 u89 89),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z3031,(R Z7579 u89 89),Z3031,Z3031⟩,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4205,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5563,Z1023,Z1023⟩,⟨(R u48 Z2044 48),Z6778,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3078,(R (R Z7629 u55 55) u119 119),Z3078,Z3078⟩⟩,⟨⟨(R Z296 u69 69),(R Z4792 u42 42),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5827,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u101 Z2330 101),Z6966,(R u101 Z2330 101),(R u101 Z2330 101)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z560,Z5105,Z560,Z560⟩,⟨(R Z1490 u21 21),(R Z6126 u89 89),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z7144,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3527⟩,⟨⟨Z773,Z5280,Z773,Z773⟩,⟨(R u96 Z1657 96),(R Z6498 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2864 u55 55),(R Z7442 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3828⟩⟩,⟨⟨⟨Z141,Z4365,Z141,Z141⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5658,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57),(R Z6836 u89 89),(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57),(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57)⟩,⟨Z3114,(R (R (R Z7727 u55 55) u89 89) u119 119),Z3114,Z3114⟩⟩,⟨⟨Z334,Z4910,Z334,Z334⟩,⟨(R Z1359 u74 74),Z5862,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2385 112),Z7008,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3333⟩,⟨⟨Z616,Z5146,Z616,Z616⟩,⟨(R u32 Z1535 32),Z6258,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2645,Z7305,Z2645,Z2645⟩,Z3613⟩,⟨⟨Z894,Z5342,Z894,Z894⟩,⟨Z1799,Z6590,Z1799,Z1799⟩,⟨(R (R (R Z2970 u42 42) u50 50) u57 57),Z7488,(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R (R Z2970 u42 42) u50 50) u57 57)⟩,Z3862⟩⟩,⟨⟨⟨Z185,Z4505,Z185,Z185⟩,⟨Z1147,(R Z5732 u42 42),Z1147,Z1147⟩,⟨Z2223,(R (R Z6879 u55 55) u119 119),Z2223,Z2223⟩,⟨(R Z3157 u117 117),Z7794,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z380,(R Z5014 u42 42),Z380,Z380⟩,⟨Z1404,Z5974,Z1404,Z1404⟩,⟨(R u112 Z2432 112),(R (R Z7064 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3397⟩,⟨⟨Z651,Z5191,Z651,Z651⟩,⟨(R u32 Z1578 32),Z6330,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2676,(R Z7352 u89 89),Z2676,Z2676⟩,Z3651⟩,⟨⟨(R Z933 u81 81),Z5391,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1853,Z6684,Z1853,Z1853⟩,⟨Z2997,Z7538,Z2997,Z2997⟩,Z3886⟩⟩,⟨⟨⟨Z256,Z4717,Z256,Z256⟩,⟨(R u32 Z1218 32),Z5775,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2261 48),(R (R Z6928 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3208,(R (R Z7851 u55 55) u119 119),Z3208,Z3208⟩⟩,⟨⟨Z519,Z5067,Z519,Z519⟩,⟨(R u32 Z1432 32),Z6048,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2476 112),Z7102,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3456⟩,⟨⟨(R Z718 u74 74),Z5247,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1633 32),(R (R Z6388 u55 55) u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2754,Z7405,Z2754,Z2754⟩,Z3763⟩,⟨⟨(R Z985 u81 81),(R Z5490 u42 42),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1948 u37 37),Z6728,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z3037,(R Z7585 u89 89),Z3037,Z3037⟩,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4237,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1028,Z5583,Z1028,Z1028⟩,⟨(R u48 Z2050 48),Z6792,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3086,(R Z7699 u89 89),Z3086,Z3086⟩⟩,⟨⟨Z300,(R Z4831 u42 42),Z300,Z300⟩,⟨(R u10 Z1315 10),(R Z5842 u42 42),(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R Z2344 u105 105),(R Z6983 u89 89),(R Z2344 u105 105),(R Z2344 u105 105)⟩,Z3317⟩,⟨⟨Z564,Z5122,Z564,Z564⟩,⟨(R u85 Z1507 85),Z6152,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u113 Z2553 113),(R (R Z7163 u55 55) u119 119),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3534⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5289,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R Z6516 u89 89),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨Z2879,Z7458,Z2879,Z2879⟩,Z3832⟩⟩,⟨⟨⟨Z161,Z4397,Z161,Z161⟩,⟨(R Z1119 u21 21),(R Z5687 u42 42),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),Z6851,(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,⟨Z3121,(R Z7731 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R Z348 u69 69),Z4924,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1373,Z5868,Z1373,Z1373⟩,⟨(R u112 Z2390 112),(R (R Z7027 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3341⟩,⟨⟨Z622,Z5156,Z622,Z622⟩,⟨(R u96 Z1549 96),(R (R Z6278 u55 55) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7314,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3617⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5359,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R Z1812 u97 97),Z6656,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2979,Z7498,Z2979,Z2979⟩,Z3868⟩⟩,⟨⟨⟨Z189,Z4613,Z189,Z189⟩,⟨(R u85 Z1177 85),Z5742,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2235,Z6885,Z2235,Z2235⟩,⟨Z3176,Z7834,Z3176,Z3176⟩⟩,⟨⟨Z403,(R Z5036 u42 42),Z403,Z403⟩,⟨(R Z1408 u89 89),Z6006,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2437 112),Z7077,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3417⟩,⟨⟨Z660,Z5203,Z660,Z660⟩,⟨(R u96 Z1599 96),Z6338,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2680,Z7369,Z2680,Z2680⟩,Z3699⟩,⟨⟨(R Z958 u51 51),(R Z5401 u42 42),(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1866 u98 98),(R (R Z6696 u55 55) u119 119),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z3006,(R (R Z7557 u55 55) u119 119),Z3006,Z3006⟩,Z3985⟩⟩,⟨⟨⟨Z263,(R Z4744 u42 42),Z263,Z263⟩,⟨(R u96 Z1232 96),Z5785,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2275 112),(R Z6935 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3235 u55 55)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5071,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z6066,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2480 112),(R Z7119 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3489⟩,⟨⟨Z735,Z5258,Z735,Z735⟩,⟨(R u96 Z1645 96),Z6414,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2775,Z7410,Z2775,Z2775⟩,Z3769⟩,⟨⟨Z992,Z5501,Z992,Z992⟩,⟨(R u101 Z1959 101),Z6733,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z3045,Z7600,Z3045,Z3045⟩,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4297,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1036,Z5603,Z1036,Z1036⟩,⟨(R u112 Z2065 112),Z6803,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3101,(R Z7703 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z309,Z4860,Z309,Z309⟩,⟨Z1329,(R Z5850 u42 42),Z1329,Z1329⟩,⟨(R u48 Z2352 48),(R Z6989 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3321⟩,⟨⟨Z590,Z5133,Z590,Z590⟩,⟨(R u32 Z1520 32),Z6162,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2603 113),(R (R Z7167 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3559⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5303,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,(R Z6524 u89 89),Z1770,Z1770⟩,⟨(R Z2891 u119 119),Z7476,(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3849⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4413,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1125 85),Z5695,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z6870 u55 55) u119 119),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3138,Z7785,Z3138,Z3138⟩⟩,⟨⟨Z353,Z4942,Z353,Z353⟩,⟨Z1377,Z5875,Z1377,Z1377⟩,⟨(R u48 Z2405 48),(R (R Z7031 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3359⟩,⟨⟨Z632,(R Z5173 u42 42),Z632,Z632⟩,⟨(R u96 Z1559 96),Z6290,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2661,Z7319,Z2661,Z2661⟩,Z3632⟩,⟨⟨Z923,Z5372,Z923,Z923⟩,⟨(R Z1817 u97 97),Z6668,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2988,(R Z7517 u89 89),Z2988,Z2988⟩,Z3875⟩⟩,⟨⟨⟨Z193,Z4641,Z193,Z193⟩,⟨Z1191,Z5746,Z1191,Z1191⟩,⟨(R Z2239 u105 105),Z6892,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3182,(R (R Z7839 u55 55) u119 119),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z5058,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R Z1412 u89 89),(R (R Z6016 u55 55) u119 119),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2462 48),Z7086,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3427⟩,⟨⟨(R Z668 u69 69),Z5229,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1603 96),Z6350,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2737,(R (R Z7388 u55 55) u119 119),Z2737,Z2737⟩,Z3706⟩,⟨⟨Z967,Z5410,Z967,Z967⟩,⟨(R Z1870 u98 98),Z6706,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7561 u55 55) u119 119),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4001⟩⟩,⟨⟨⟨Z285,Z4758,Z285,Z285⟩,⟨(R u96 Z1241 96),(R Z5800 u42 42),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2285 112),(R Z6948 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3260⟩,⟨⟨Z542,(R Z5081 u42 42),Z542,Z542⟩,⟨(R u96 Z1456 96),(R (R Z6088 u55 55) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2484 112),(R Z7125 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3498⟩,⟨⟨Z740,Z5263,Z740,Z740⟩,⟨(R u96 Z1649 96),Z6430,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2779,(R (R Z7419 u55 55) u119 119),Z2779,Z2779⟩,Z3793⟩,⟨⟨Z1010,Z5537,Z1010,Z1010⟩,⟨(R u101 Z2004 101),Z6743,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3049,Z7604,Z3049,Z3049⟩,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z4189,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1018,Z5558,Z1018,Z1018⟩,⟨(R Z2028 u119 119),(R (R Z6775 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3055,Z7625,Z3055,Z3055⟩⟩,⟨⟨Z293,Z4774,Z293,Z293⟩,⟨Z1255,Z5824,Z1255,Z1255⟩,⟨(R u41 Z2314 41),(R Z6960 u89 89),(R u41 Z2314 41),(R u41 Z2314 41)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z554,Z5100,Z554,Z554⟩,⟨Z1472,Z6110,Z1472,Z1472⟩,⟨(R u113 Z2506 113),(R (R Z7141 u55 55) u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3510⟩,⟨⟨Z761,Z5269,Z761,Z761⟩,⟨(R u96 Z1654 96),Z6442,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2784 u117 117),(R Z7439 u89 89),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4349,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z5635 u42 42),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2074 112),(R Z6833 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3108,(R Z7721 u89 89),Z3108,Z3108⟩⟩,⟨⟨(R Z326 u3 3),Z4879,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5859,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2376 112),(R (R Z7005 u55 55) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3327⟩,⟨⟨(R Z612 u74 74),Z5143,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1532 32),Z6244,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2617 113),Z7172,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3574⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5334,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1796,Z6582,Z1796,Z1796⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z7483 u55 55) u119 119),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,Z3859⟩⟩,⟨⟨⟨Z181,Z4461,Z181,Z181⟩,⟨(R u85 Z1130 85),Z5720,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u41 Z2204 41),Z6876,(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨(R Z3153 u117 117),(R (R Z7791 u55 55) u119 119),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z377,Z4992,Z377,Z377⟩,⟨Z1395,Z5958,Z1395,Z1395⟩,⟨(R u112 Z2429 112),Z7036,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3385⟩,⟨⟨(R Z643 u9 9),Z5184,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1575 32),(R Z6308 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2673,(R (R (R Z7349 u55 55) u89 89) u119 119),Z2673,Z2673⟩,Z3642⟩,⟨⟨(R Z930 u81 81),Z5380,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1828,Z6678,Z1828,Z1828⟩,⟨Z2994,(R (R Z7535 u55 55) u119 119),Z2994,Z2994⟩,Z3880⟩⟩,⟨⟨⟨Z249,Z4685,Z249,Z249⟩,⟨(R u32 Z1212 32),Z5760,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2249 48),Z6899,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3202,Z7846,Z3202,Z3202⟩⟩,⟨⟨(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42),Z5064,(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42)⟩,⟨(R u32 Z1426 32),Z6038,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2473 112),Z7093,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3441⟩,⟨⟨(R u10 Z677 10),(R Z5240 u42 42),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u32 Z1627 32),Z6378,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2748,Z7397,Z2748,Z2748⟩,Z3760⟩,⟨⟨Z981,Z5459,Z981,Z981⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6722,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z3032,(R Z7582 u89 89),Z3032,Z3032⟩,Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4213,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1024,Z5573,Z1024,Z1024⟩,⟨(R u48 Z2045 48),(R Z6782 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3080,Z7630,Z3080,Z3080⟩⟩,⟨⟨(R Z297 u69 69),(R Z4806 u42 42),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5832,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u101 Z2335 101),(R (R Z6967 u55 55) u119 119),(R u101 Z2335 101),(R u101 Z2335 101)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z561,Z5116,Z561,Z561⟩,⟨(R u85 Z1500 85),Z6134,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u113 Z2549 113),Z7158,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3528⟩,⟨⟨Z774,Z5284,Z774,Z774⟩,⟨(R u96 Z1658 96),(R Z6510 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2865 u55 55),(R Z7443 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3829⟩⟩,⟨⟨⟨Z158,Z4369,Z158,Z158⟩,⟨Z1095,Z5666,Z1095,Z1095⟩,⟨(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57),(R Z6837 u89 89),(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57),(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57)⟩,⟨Z3115,(R (R (R Z7728 u55 55) u89 89) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z336,Z4911,Z336,Z336⟩,⟨Z1360,Z5864,Z1360,Z1360⟩,⟨(R u112 Z2386 112),Z7022,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3335⟩,⟨⟨(R Z617 u74 74),Z5147,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1546 96),Z6260,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2646,Z7307,Z2646,Z2646⟩,Z3614⟩,⟨⟨(R Z905 u50 50),(R Z5345 u42 42),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1801,Z6594,Z1801,Z1801⟩,⟨(R (R (R Z2971 u42 42) u50 50) u57 57),Z7492,(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R Z2971 u42 42) u50 50) u57 57)⟩,Z3863⟩⟩,⟨⟨⟨Z186,Z4577,Z186,Z186⟩,⟨Z1148,(R Z5733 u42 42),Z1148,Z1148⟩,⟨Z2224,(R (R Z6880 u55 55) u119 119),Z2224,Z2224⟩,⟨Z3158,Z7795,Z3158,Z3158⟩⟩,⟨⟨Z385,Z5015,Z385,Z385⟩,⟨Z1405,Z5978,Z1405,Z1405⟩,⟨(R u112 Z2434 112),Z7066,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3399⟩,⟨⟨Z654,Z5192,Z654,Z654⟩,⟨(R u32 Z1579 32),Z6332,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2677,(R (R Z7366 u55 55) u119 119),Z2677,Z2677⟩,Z3672⟩,⟨⟨(R Z934 u81 81),Z5393,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1854,Z6686,Z1854,Z1854⟩,⟨Z2998,(R (R Z7553 u55 55) u119 119),Z2998,Z2998⟩,Z3973⟩⟩,⟨⟨⟨Z257,Z4729,Z257,Z257⟩,⟨(R u32 Z1219 32),Z5776,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2269 112),Z6929,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3210⟩,⟨⟨Z522,Z5068,Z522,Z522⟩,⟨(R u96 Z1440 96),Z6050,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2477 112),(R (R Z7103 u55 55) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3460⟩,⟨⟨(R Z720 u74 74),Z5248,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1642 32),Z6392,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2759 u50 50),(R (R Z7407 u55 55) u119 119),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3764⟩,⟨⟨(R Z986 u81 81),(R Z5491 u42 42),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u101 Z1953 101),Z6729,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨Z3041,(R Z7586 u89 89),Z3041,Z3041⟩,Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4241,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1029,Z5586,Z1029,Z1029⟩,⟨(R u112 Z2058 112),(R Z6795 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3092,(R Z7700 u89 89),Z3092,Z3092⟩⟩,⟨⟨Z302,Z4839,Z302,Z302⟩,⟨Z1316,(R Z5847 u42 42),Z1316,Z1316⟩,⟨Z2348,(R Z6986 u89 89),Z2348,Z2348⟩,Z3318⟩,⟨⟨Z565,Z5127,Z565,Z565⟩,⟨(R u85 Z1512 85),(R (R Z6154 u55 55) u119 119),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u113 Z2555 113),Z7164,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3536⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5292 u42 42),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u42 42) u50 50),(R (R (R Z6518 u55 55) u89 89) u119 119),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u42 42) u50 50),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u42 42) u50 50)⟩,⟨(R Z2887 u119 119),Z7460,(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z3842⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4401,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1121,(R Z5690 u42 42),Z1121,Z1121⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z6852 u55 55) u119 119),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3125,Z7782,Z3125,Z3125⟩⟩,⟨⟨(R Z349 u69 69),Z4926,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1374,Z5870,Z1374,Z1374⟩,⟨Z2401,Z7028,Z2401,Z2401⟩,Z3351⟩,⟨⟨Z626,Z5160,Z626,Z626⟩,⟨(R u96 Z1556 96),(R (R Z6280 u55 55) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7316 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3618⟩,⟨⟨Z920,Z5360,Z920,Z920⟩,⟨(R Z1813 u97 97),(R (R Z6660 u55 55) u119 119),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2982,Z7499,Z2982,Z2982⟩,Z3869⟩⟩,⟨⟨⟨Z190,Z4617,Z190,Z190⟩,⟨(R u85 Z1185 85),Z5743,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2236 u105 105),Z6887,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3179,Z7836,Z3179,Z3179⟩⟩,⟨⟨Z404,Z5053,Z404,Z404⟩,⟨(R Z1409 u89 89),Z6008,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2456 48),(R (R Z7078 u55 55) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3418⟩,⟨⟨Z663,Z5211,Z663,Z663⟩,⟨(R u96 Z1600 96),Z6344,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u49 Z2686 49),(R (R Z7384 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3701⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5404,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1867 u98 98),(R (R Z6698 u55 55) u119 119),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z3009,Z7558,Z3009,Z3009⟩,Z3989⟩⟩,⟨⟨⟨Z267,Z4745,Z267,Z267⟩,⟨(R u96 Z1235 96),Z5787,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2279 112),Z6937,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3236 u55 55)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5072,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z6078,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2481 112),(R Z7122 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3493⟩,⟨⟨Z736,Z5259,Z736,Z736⟩,⟨(R u96 Z1646 96),Z6416,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2776,(R Z7412 u89 89),Z2776,Z2776⟩,Z3771⟩,⟨⟨Z993,Z5505,Z993,Z993⟩,⟨(R u101 Z1960 101),(R Z6737 u89 89),(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨Z3046,(R (R Z7601 u55 55) u119 119),Z3046,Z3046⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4317,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,(R Z5610 u42 42),Z1037,Z1037⟩,⟨(R u112 Z2067 112),Z6804,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3103,(R Z7704 u89 89),Z3103,Z3103⟩⟩,⟨⟨Z310,(R Z4861 u42 42),Z310,Z310⟩,⟨Z1348,(R Z5852 u42 42),Z1348,Z1348⟩,⟨(R u48 Z2362 48),(R Z6990 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3323⟩,⟨⟨Z599,Z5138,Z599,Z599⟩,⟨(R u32 Z1521 32),Z6166,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2604 113),(R (R Z7168 u55 55) u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3560⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5304,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6526 u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2892,Z7478,Z2892,Z2892⟩,Z3852⟩⟩,⟨⟨⟨Z173,Z4417,Z173,Z173⟩,⟨(R u85 Z1126 85),Z5696,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2189,Z6871,Z2189,Z2189⟩,⟨Z3141,(R (R Z7787 u55 55) u119 119),Z3141,Z3141⟩⟩,⟨⟨Z354,(R Z4945 u42 42),Z354,Z354⟩,⟨Z1380,Z5879,Z1380,Z1380⟩,⟨(R u48 Z2407 48),(R (R Z7032 u55 55) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3375⟩,⟨⟨Z633,(R Z5174 u42 42),Z633,Z633⟩,⟨(R u96 Z1560 96),Z6294,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2664,(R (R Z7328 u55 55) u119 119),Z2664,Z2664⟩,Z3633⟩,⟨⟨Z924,Z5374,Z924,Z924⟩,⟨Z1818,Z6670,Z1818,Z1818⟩,⟨Z2989,(R (R (R Z7518 u55 55) u89 89) u119 119),Z2989,Z2989⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4649 u42 42),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u119 119),Z5748,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2240,Z6895,Z2240,Z2240⟩,⟨Z3184,Z7840,Z3184,Z3184⟩⟩,⟨⟨(R u10 Z471 10),Z5060,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1414 32),Z6018,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2466 48),Z7089,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3428⟩,⟨⟨(R Z669 u69 69),Z5230,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1606 96),Z6352,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2738,Z7390,Z2738,Z2738⟩,Z3739⟩,⟨⟨Z968,Z5411,Z968,Z968⟩,⟨(R u101 Z1899 101),Z6710,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z3026,(R (R Z7562 u55 55) u119 119),Z3026,Z3026⟩,Z4009⟩⟩,⟨⟨⟨Z286,Z4763,Z286,Z286⟩,⟨(R u96 Z1242 96),(R Z5801 u42 42),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2286 112),Z6950,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3261 u119 119)⟩,⟨⟨Z545,Z5083,Z545,Z545⟩,⟨(R u96 Z1457 96),Z6092,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2485 112),(R Z7126 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3500⟩,⟨⟨Z746,Z5264,Z746,Z746⟩,⟨(R u96 Z1650 96),Z6432,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2780,Z7421,Z2780,Z2780⟩,Z3794⟩,⟨⟨Z1014,Z5543,Z1014,Z1014⟩,⟨(R u101 Z2007 101),(R (R Z6744 u55 55) u119 119),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3050,Z7618,Z3050,Z3050⟩,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4197,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,Z5560,Z1019,Z1019⟩,⟨(R u48 Z2039 48),Z6776,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3075,(R (R Z7627 u55 55) u119 119),Z3075,Z3075⟩⟩,⟨⟨(R Z294 u69 69),Z4778,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1275 u9 9),Z5825,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R Z2319 u37 37),Z6962,(R Z2319 u37 37),(R Z2319 u37 37)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z558,Z5101,Z558,Z558⟩,⟨Z1482,Z6114,Z1482,Z1482⟩,⟨(R u113 Z2508 113),Z7142,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3512⟩,⟨⟨Z767,Z5271,Z767,Z767⟩,⟨(R u96 Z1655 96),Z6444,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2785 u117 117),(R (R (R Z7440 u55 55) u89 89) u119 119),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4353,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z5636 u42 42),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2076 112),(R Z6834 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3109,(R (R (R Z7723 u55 55) u89 89) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z332,Z4880,Z332,Z332⟩,⟨(R (R Z1357 u74 74) u89 89),Z5860,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2377 112),Z7006,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3328⟩,⟨⟨(R Z613 u74 74),Z5144,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1533 32),(R Z6250 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2626 u119 119),Z7294,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5336,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1797,(R (R Z6586 u55 55) u119 119),Z1797,Z1797⟩,⟨Z2946,(R (R Z7484 u55 55) u119 119),Z2946,Z2946⟩,Z3860⟩⟩,⟨⟨⟨Z183,Z4497,Z183,Z183⟩,⟨(R u85 Z1131 85),Z5724,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u41 Z2205 41),Z6877,(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨(R Z3155 u117 117),(R (R Z7792 u55 55) u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z378,Z4996,Z378,Z378⟩,⟨Z1396,Z5966,Z1396,Z1396⟩,⟨(R u112 Z2430 112),(R Z7057 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3394⟩,⟨⟨(R Z644 u9 9),Z5185,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1576 32),Z6314,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2674,(R Z7350 u89 89),Z2674,Z2674⟩,Z3644⟩,⟨⟨(R Z931 u81 81),Z5381,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u34 Z1834 34),Z6680,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2995,Z7536,Z2995,Z2995⟩,Z3881⟩⟩,⟨⟨⟨Z251,Z4709,Z251,Z251⟩,⟨(R u32 Z1215 32),Z5764,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2259 48),Z6900,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3206,(R (R Z7849 u55 55) u119 119),Z3206,Z3206⟩⟩,⟨⟨Z512,Z5065,Z512,Z512⟩,⟨(R u32 Z1430 32),Z6042,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2474 112),Z7094,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3445⟩,⟨⟨(R u10 Z678 10),Z5241,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1628 32),Z6384,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2749,Z7398,Z2749,Z2749⟩,Z3761⟩,⟨⟨(R Z983 u81 81),(R Z5474 u42 42),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1924,Z6725,Z1924,Z1924⟩,⟨Z3034,(R Z7583 u89 89),Z3034,Z3034⟩,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4221,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z5574,Z1025,Z1025⟩,⟨(R u48 Z2047 48),(R (R Z6789 u55 55) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3081,Z7631,Z3081,Z3081⟩⟩,⟨⟨(R Z298 u69 69),Z4816,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1307,(R Z5840 u42 42),Z1307,Z1307⟩,⟨(R u101 Z2336 101),Z6968,(R u101 Z2336 101),(R u101 Z2336 101)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z562,Z5117,Z562,Z562⟩,⟨(R u85 Z1501 85),Z6146,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u113 Z2550 113),(R (R Z7159 u55 55) u119 119),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3531⟩,⟨⟨Z775,Z5286,Z775,Z775⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u42 42) u50 50),(R Z6512 u89 89),(R (R (R u34 (R Z1733 u33 33) 34) u42 42) u50 50),(R (R (R u34 (R Z1733 u33 33) 34) u42 42) u50 50)⟩,⟨Z2866,Z7456,Z2866,Z2866⟩,Z3830⟩⟩,⟨⟨⟨Z159,Z4373,Z159,Z159⟩,⟨Z1114,Z5668,Z1114,Z1114⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R Z6838 u89 89),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3119,(R (R (R Z7729 u55 55) u89 89) u119 119),Z3119,Z3119⟩⟩,⟨⟨Z346,Z4916,Z346,Z346⟩,⟨Z1364,Z5866,Z1364,Z1364⟩,⟨(R u112 Z2388 112),(R (R Z7023 u55 55) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3337⟩,⟨⟨Z618,Z5148,Z618,Z618⟩,⟨(R u96 Z1547 96),Z6274,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2647,(R Z7309 u89 89),Z2647,Z2647⟩,Z3615⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5353,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1808,Z6596,Z1808,Z1808⟩,⟨Z2976,Z7495,Z2976,Z2976⟩,Z3864⟩⟩,⟨⟨⟨Z187,Z4589,Z187,Z187⟩,⟨(R (R Z1170 u21 21) u55 55),Z5738,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2225,Z6881,Z2225,Z2225⟩,⟨Z3163,Z7796,Z3163,Z3163⟩⟩,⟨⟨Z386,(R Z5022 u42 42),Z386,Z386⟩,⟨Z1406,(R Z5986 u89 89),Z1406,Z1406⟩,⟨(R u112 Z2435 112),Z7069,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3412⟩,⟨⟨Z656,Z5197,Z656,Z656⟩,⟨(R u32 Z1580 32),(R (R Z6334 u55 55) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2678,Z7367,Z2678,Z2678⟩,Z3677⟩,⟨⟨Z936,Z5394,Z936,Z936⟩,⟨Z1864,(R (R Z6690 u55 55) u119 119),Z1864,Z1864⟩,⟨Z2999,Z7554,Z2999,Z2999⟩,Z3977⟩⟩,⟨⟨⟨Z261,Z4733,Z261,Z261⟩,⟨(R u32 Z1221 32),Z5777,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2273 112),Z6930,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3233 u55 55)⟩,⟨⟨Z531,Z5069,Z531,Z531⟩,⟨(R u96 Z1444 96),Z6052,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2478 112),Z7104,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3465⟩,⟨⟨Z721,Z5252,Z721,Z721⟩,⟨(R u96 Z1643 96),(R Z6406 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2771,Z7408,Z2771,Z2771⟩,Z3765⟩,⟨⟨(R Z988 u81 81),(R Z5492 u42 42),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u101 Z1954 101),Z6730,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z3042,(R Z7587 u89 89),Z3042,Z3042⟩,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4245,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,(R Z5591 u42 42),Z1030,Z1030⟩,⟨(R u112 Z2061 112),Z6797,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3094,(R (R (R Z7701 u55 55) u89 89) u119 119),Z3094,Z3094⟩⟩,⟨⟨Z303,Z4854,Z303,Z303⟩,⟨(R u10 Z1317 10),(R Z5848 u42 42),(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u48 Z2350 48),(R Z6987 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3319⟩,⟨⟨(R u10 Z567 10),Z5128,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R Z1515 u89 89),(R (R Z6156 u55 55) u119 119),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u113 Z2557 113),Z7165,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3553⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z5293 u42 42),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u42 42) u50 50),(R (R (R Z6520 u55 55) u89 89) u119 119),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u42 42) u50 50),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u42 42) u50 50)⟩,⟨(R Z2888 u119 119),Z7474,(R Z2888 u119 119),(R Z2888 u119 119)⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4405,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1122 85),(R Z5692 u42 42),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u105 105),Z6853,(R (R (R Z2186 u74 74) u98 98) u105 105),(R (R (R Z2186 u74 74) u98 98) u105 105)⟩,⟨(R Z3131 u57 57),(R (R Z7783 u55 55) u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z350 u69 69),Z4927,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1375,Z5871,Z1375,Z1375⟩,⟨(R u48 Z2402 48),Z7029,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3352⟩,⟨⟨Z627,Z5164,Z627,Z627⟩,⟨(R u96 Z1557 96),Z6286,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7317,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3619⟩,⟨⟨Z921,Z5368,Z921,Z921⟩,⟨(R Z1814 u97 97),Z6664,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2984,(R Z7513 u89 89),Z2984,Z2984⟩,Z3873⟩⟩,⟨⟨⟨Z191,Z4625,Z191,Z191⟩,⟨(R u85 Z1186 85),Z5744,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2237 u105 105),Z6888,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3180,(R (R Z7837 u55 55) u119 119),Z3180,Z3180⟩⟩,⟨⟨Z405,Z5056,Z405,Z405⟩,⟨(R Z1410 u89 89),Z6012,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2457 48),Z7082,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3420⟩,⟨⟨(R Z665 u69 69),Z5217,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1601 96),Z6346,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2734,Z7386,Z2734,Z2734⟩,Z3703⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5405,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1868 u98 98),(R (R Z6700 u55 55) u119 119),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z3018,Z7559,Z3018,Z3018⟩,Z3993⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4751,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1236 96),Z5788,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2280 112),Z6941,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3250⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5077,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z6084,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2482 112),(R Z7123 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3495⟩,⟨⟨Z738,(R Z5261 u42 42),Z738,Z738⟩,⟨(R u96 Z1647 96),Z6426,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2777,Z7414,Z2777,Z2777⟩,Z3773⟩,⟨⟨Z999,Z5508,Z999,Z999⟩,⟨(R Z1976 u98 98),Z6739,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z3047,Z7602,Z3047,Z3047⟩,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4321,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1040,(R Z5618 u42 42),Z1040,Z1040⟩,⟨(R u112 Z2070 112),Z6812,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3104,(R Z7718 u89 89),Z3104,Z3104⟩⟩,⟨⟨Z314,Z4863,Z314,Z314⟩,⟨Z1351,Z5855,Z1351,Z1351⟩,⟨(R u48 Z2363 48),(R Z6991 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3324⟩,⟨⟨Z600,Z5139,Z600,Z600⟩,⟨(R u32 Z1522 32),Z6234,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2605 113),(R (R Z7169 u55 55) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3561⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5305,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6528 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2921 113),(R (R Z7479 u55 55) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3854⟩⟩,⟨⟨⟨Z178,Z4421,Z178,Z178⟩,⟨(R u85 Z1127 85),Z5702,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u41 Z2200 41),Z6872,(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3147,Z7788,Z3147,Z3147⟩⟩,⟨⟨Z365,Z4979,Z365,Z365⟩,⟨Z1381,Z5934,Z1381,Z1381⟩,⟨(R u48 Z2408 48),(R (R Z7033 u55 55) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3378⟩,⟨⟨Z634,(R Z5175 u42 42),Z634,Z634⟩,⟨Z1572,Z6298,Z1572,Z1572⟩,⟨Z2670,Z7331,Z2670,Z2670⟩,Z3637⟩,⟨⟨Z925,(R Z5375 u42 42),Z925,Z925⟩,⟨(R u34 Z1819 34),Z6672,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2990,(R Z7521 u89 89),Z2990,Z2990⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4657 u42 42),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1206 32),Z5750,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2241 u105 105),Z6896,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3189,Z7841,Z3189,Z3189⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5061,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1419 32),Z6022,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2467 48),Z7090,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3430⟩,⟨⟨(R Z670 u69 69),Z5235,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1607 96),(R Z6358 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2742,(R (R Z7392 u55 55) u119 119),Z2742,Z2742⟩,Z3756⟩,⟨⟨Z969,Z5414,Z969,Z969⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6713,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z3029,(R (R Z7563 u55 55) u119 119),Z3029,Z3029⟩,Z4017⟩⟩,⟨⟨⟨Z287,Z4767,Z287,Z287⟩,⟨(R u96 Z1244 96),Z5813,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2287 112),Z6953,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3262 u119 119)⟩,⟨⟨Z548,Z5087,Z548,Z548⟩,⟨(R u96 Z1458 96),Z6094,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2487 112),(R Z7127 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3503⟩,⟨⟨Z747,Z5265,Z747,Z747⟩,⟨(R u96 Z1651 96),(R (R Z6434 u55 55) u119 119),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2781 u117 117),Z7422,(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3799⟩,⟨⟨Z1015,Z5545,Z1015,Z1015⟩,⟨(R u101 Z2014 101),Z6746,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3051,Z7620,Z3051,Z3051⟩,Z4169⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4201,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1021,Z5562,Z1021,Z1021⟩,⟨(R u48 Z2041 48),Z6777,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3077,(R (R Z7628 u55 55) u119 119),Z3077,Z3077⟩⟩,⟨⟨(R Z295 u69 69),Z4779,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5826,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u101 Z2329 101),Z6965,(R u101 Z2329 101),(R u101 Z2329 101)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z559,Z5104,Z559,Z559⟩,⟨Z1485,Z6118,Z1485,Z1485⟩,⟨(R u113 Z2512 113),Z7143,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3515⟩,⟨⟨Z768,Z5272,Z768,Z768⟩,⟨(R u96 Z1656 96),Z6448,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2853,(R Z7441 u89 89),Z2853,Z2853⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4361,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z5637 u42 42),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42),(R (R (R Z6835 u55 55) u89 89) u119 119),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42)⟩,⟨Z3113,(R Z7724 u89 89),Z3113,Z3113⟩⟩,⟨⟨Z333,Z4904,Z333,Z333⟩,⟨(R (R Z1358 u74 74) u89 89),Z5861,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2378 112),Z7007,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3331⟩,⟨⟨(R Z614 u74 74),Z5145,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1534 32),(R Z6252 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2628,Z7304,Z2628,Z2628⟩,Z3595⟩,⟨⟨Z883,Z5337,Z883,Z883⟩,⟨Z1798,(R (R Z6588 u55 55) u119 119),Z1798,Z1798⟩,⟨Z2959,Z7486,Z2959,Z2959⟩,Z3861⟩⟩,⟨⟨⟨Z184,Z4501,Z184,Z184⟩,⟨Z1140,Z5727,Z1140,Z1140⟩,⟨Z2209,(R (R Z6878 u55 55) u119 119),Z2209,Z2209⟩,⟨(R Z3156 u117 117),(R (R Z7793 u55 55) u119 119),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z379,Z5007,Z379,Z379⟩,⟨Z1403,Z5970,Z1403,Z1403⟩,⟨(R u112 Z2431 112),Z7059,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3395⟩,⟨⟨Z650,Z5186,Z650,Z650⟩,⟨(R u32 Z1577 32),Z6328,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2675,(R Z7351 u89 89),Z2675,Z2675⟩,Z3649⟩,⟨⟨(R Z932 u81 81),Z5389,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1852,Z6682,Z1852,Z1852⟩,⟨Z2996,Z7537,Z2996,Z2996⟩,Z3885⟩⟩,⟨⟨⟨Z255,Z4713,Z255,Z255⟩,⟨(R u32 Z1216 32),Z5765,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2260 48),Z6918,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3207,(R (R Z7850 u55 55) u119 119),Z3207,Z3207⟩⟩,⟨⟨Z518,(R Z5066 u42 42),Z518,Z518⟩,⟨(R u32 Z1431 32),Z6046,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2475 112),Z7101,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3446⟩,⟨⟨Z695,Z5242,Z695,Z695⟩,⟨(R u32 Z1629 32),(R (R Z6386 u55 55) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2750,(R Z7400 u89 89),Z2750,Z2750⟩,Z3762⟩,⟨⟨(R Z984 u81 81),Z5480,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u34 Z1943 34),(R (R Z6727 u55 55) u119 119),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z3035,(R (R (R Z7584 u55 55) u89 89) u119 119),Z3035,Z3035⟩,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4229,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,Z5581,Z1027,Z1027⟩,⟨(R u48 Z2048 48),Z6790,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3082,Z7632,Z3082,Z3082⟩⟩,⟨⟨Z299,Z4820,Z299,Z299⟩,⟨(R u10 Z1313 10),(R Z5841 u42 42),(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u101 Z2341 101),Z6969,(R u101 Z2341 101),(R u101 Z2341 101)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z563,(R Z5120 u42 42),Z563,Z563⟩,⟨(R u85 Z1506 85),Z6150,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u113 Z2552 113),Z7161,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3533⟩,⟨⟨Z777,Z5288,Z777,Z777⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u42 42),(R Z6514 u89 89),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u42 42),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u42 42)⟩,⟨Z2878,(R (R Z7457 u55 55) u119 119),Z2878,Z2878⟩,Z3831⟩⟩,⟨⟨⟨Z160,Z4389,Z160,Z160⟩,⟨(R Z1116 u21 21),Z5669,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z2183 u98 98) u105 105),Z6850,(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,⟨Z3120,(R Z7730 u89 89),Z3120,Z3120⟩⟩,⟨⟨(R Z347 u69 69),Z4921,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1371,Z5867,Z1371,Z1371⟩,⟨(R u112 Z2389 112),Z7025,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3339⟩,⟨⟨Z621,Z5152,Z621,Z621⟩,⟨(R u96 Z1548 96),Z6276,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2648,Z7311,Z2648,Z2648⟩,Z3616⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5357,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1810,Z6598,Z1810,Z1810⟩,⟨Z2978,(R (R Z7497 u55 55) u119 119),Z2978,Z2978⟩,Z3866⟩⟩,⟨⟨⟨Z188,Z4605,Z188,Z188⟩,⟨(R u85 Z1175 85),Z5741,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2232,Z6883,Z2232,Z2232⟩,⟨Z3175,(R (R Z7833 u55 55) u119 119),Z3175,Z3175⟩⟩,⟨⟨Z400,Z5028,Z400,Z400⟩,⟨(R Z1407 u89 89),Z5994,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2436 112),(R Z7071 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3415⟩,⟨⟨Z657,Z5198,Z657,Z657⟩,⟨(R u32 Z1582 32),(R (R Z6336 u55 55) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2679,Z7368,Z2679,Z2679⟩,Z3697⟩,⟨⟨Z941,(R Z5400 u42 42),Z941,Z941⟩,⟨(R Z1865 u98 98),(R (R Z6692 u55 55) u119 119),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z3005,Z7555,Z3005,Z3005⟩,Z3981⟩⟩,⟨⟨⟨Z262,Z4741,Z262,Z262⟩,⟨(R u96 Z1229 96),Z5778,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2274 112),Z6933,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3234⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5070,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),(R Z6058 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2479 112),Z7105,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3488⟩,⟨⟨(R Z723 u74 74),Z5253,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1644 96),(R Z6408 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2774,Z7409,Z2774,Z2774⟩,Z3767⟩,⟨⟨Z989,(R Z5493 u42 42),Z989,Z989⟩,⟨(R u101 Z1958 101),Z6732,(R u101 Z1958 101),(R u101 Z1958 101)⟩,⟨Z3043,Z7599,Z3043,Z3043⟩,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4257,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,Z5592,Z1031,Z1031⟩,⟨(R u112 Z2064 112),(R (R Z6802 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3100,(R Z7702 u89 89),Z3100,Z3100⟩⟩,⟨⟨Z308,Z4859,Z308,Z308⟩,⟨(R u10 Z1327 10),(R Z5849 u42 42),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u48 Z2351 48),(R (R (R Z6988 u55 55) u89 89) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3320⟩,⟨⟨(R u10 Z568 10),Z5132,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨Z1519,Z6158,Z1519,Z1519⟩,⟨(R Z2574 u98 98),Z7166,(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3555⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5298,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,(R Z6522 u89 89),Z1765,Z1765⟩,⟨(R Z2890 u119 119),(R (R Z7475 u55 55) u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4409,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1124 85),Z5694,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u105 105),Z6854,(R (R (R Z2187 u74 74) u98 98) u105 105),(R (R (R Z2187 u74 74) u98 98) u105 105)⟩,⟨Z3132,Z7784,Z3132,Z3132⟩⟩,⟨⟨(R Z352 u69 69),Z4932,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1376,Z5872,Z1376,Z1376⟩,⟨(R u48 Z2404 48),Z7030,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3357⟩,⟨⟨Z628,(R Z5172 u42 42),Z628,Z628⟩,⟨(R u96 Z1558 96),Z6288,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2659,Z7318,Z2659,Z2659⟩,Z3620⟩,⟨⟨Z922,Z5371,Z922,Z922⟩,⟨(R Z1815 u97 97),Z6666,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2985,(R Z7516 u89 89),Z2985,Z2985⟩,Z3874⟩⟩,⟨⟨⟨Z192,Z4633,Z192,Z192⟩,⟨(R u85 Z1188 85),Z5745,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2238 u105 105),(R Z6890 u89 89),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3181,(R (R Z7838 u55 55) u119 119),Z3181,Z3181⟩⟩,⟨⟨(R u65 Z443 65),Z5057,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1411,(R (R Z6014 u55 55) u119 119),Z1411,Z1411⟩,⟨(R u48 Z2461 48),(R Z7084 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3424⟩,⟨⟨(R Z666 u69 69),Z5225,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1602 96),Z6348,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2736,Z7387,Z2736,Z2736⟩,Z3704⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5406,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1869,Z6704,Z1869,Z1869⟩,⟨(R (R Z3023 u51 51) u57 57),Z7560,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3997⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4757,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1238 96),(R Z5799 u42 42),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2281 112),(R (R Z6942 u55 55) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3259 u119 119)⟩,⟨⟨Z539,Z5078,Z539,Z539⟩,⟨(R u96 Z1452 96),(R (R Z6086 u55 55) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3496⟩,⟨⟨Z739,Z5262,Z739,Z739⟩,⟨(R u96 Z1648 96),Z6428,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2778,Z7417,Z2778,Z2778⟩,Z3774⟩,⟨⟨Z1005,Z5511,Z1005,Z1005⟩,⟨Z1977,Z6742,Z1977,Z1977⟩,⟨Z3048,Z7603,Z3048,Z3048⟩,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4333,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1041,Z5624,Z1041,Z1041⟩,⟨(R u112 Z2071 112),(R (R Z6814 u55 55) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3105,(R (R (R Z7719 u55 55) u89 89) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z320,Z4875,Z320,Z320⟩,⟨(R (R Z1354 u74 74) u89 89),Z5856,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2364 48),Z7003,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3325⟩,⟨⟨Z601,(R Z5141 u42 42),Z601,Z601⟩,⟨(R u32 Z1523 32),Z6238,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2615 113),Z7170,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3564⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5306,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6530 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2924 113),Z7480,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3856⟩⟩,⟨⟨⟨Z179,Z4453,Z179,Z179⟩,⟨(R u85 Z1128 85),Z5705,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u41 Z2202 41),(R (R Z6874 u55 55) u119 119),(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3150,Z7789,Z3150,Z3150⟩⟩,⟨⟨Z372,(R Z4984 u42 42),Z372,Z372⟩,⟨Z1382,Z5943,Z1382,Z1382⟩,⟨(R u48 Z2411 48),Z7034,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3380⟩,⟨⟨Z638,(R Z5177 u42 42),Z638,Z638⟩,⟨(R u32 Z1573 32),Z6300,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2671,(R Z7347 u89 89),Z2671,Z2671⟩,Z3639⟩,⟨⟨Z926,Z5376,Z926,Z926⟩,⟨(R u34 Z1821 34),(R (R Z6674 u55 55) u119 119),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2991,Z7533,Z2991,Z2991⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4669 u42 42),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1209 32),Z5751,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2247 48),(R (R Z6897 u55 55) u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3190,(R (R Z7843 u55 55) u119 119),Z3190,Z3190⟩⟩,⟨⟨(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42),Z5062,(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42)⟩,⟨(R u32 Z1420 32),Z6026,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2471 48),(R (R Z7091 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3434⟩,⟨⟨Z671,Z5236,Z671,Z671⟩,⟨(R u96 Z1608 96),(R Z6360 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2743,(R (R Z7393 u55 55) u119 119),Z2743,Z2743⟩,Z3758⟩,⟨⟨Z971,Z5417,Z971,Z971⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6717,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z3030,Z7565,Z3030,Z3030⟩,(R Z4021 u42 42)⟩⟩,⟨⟨⟨Z289,Z4768,Z289,Z289⟩,⟨(R u96 Z1245 96),Z5815,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2295,(R (R Z6955 u55 55) u119 119),Z2295,Z2295⟩,Z3264⟩,⟨⟨Z550,Z5091,Z550,Z550⟩,⟨Z1463,Z6098,Z1463,Z1463⟩,⟨(R u49 Z2501 49),Z7139,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3505⟩,⟨⟨Z748,Z5266,Z748,Z748⟩,⟨(R u96 Z1652 96),(R (R Z6436 u55 55) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2782 u117 117),(R Z7435 u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3800⟩,⟨⟨Z1016,Z5547,Z1016,Z1016⟩,⟨(R u101 Z2016 101),Z6747,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3052,(R (R Z7623 u55 55) u119 119),Z3052,Z3052⟩,Z4173⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28641 ok28641)
